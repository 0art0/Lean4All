(* Distributed under the terms of the MIT license. *)
(** * Lean imports: from a Lean export to a Template environment

    The port of the old OCaml importer [tools/lean-template-import]
    ([lean_export.ml], [direct_template.ml], with [LeanQuotient] for
    [template_util.ml] and [quotient_template.ml]).  Unverified: the
    environment checker alone decides acceptance; a translation that
    goes wrong produces an environment that the checker rejects, or a
    refusal.

    - [resolve]: what [Lean_export.read] does beyond the syntax and the
      references of [parse_lean]: names, levels and expressions are
      resolved by id into trees ([lean_name], [xlev], [xexpr]; [mdata] is
      looked through), and declarations are checked as upstream checks
      them: unsafe and partial declarations, duplicate declarations,
      duplicate universe parameters, quotient names and arities, the
      constructor and recursor metadata of an inductive are rejections;
      mutual inductive blocks remain refusals. Nested single-block recursor
      groups are resolved together.
    - [step]: the translation proper ([direct_template.ml]): the
      functions [whnf], [infer], [annotate], [project], [translate] and
      [ensure] of upstream are one call type [call], run by the Partial
      library's fixed point ([translator_pfix], the [computational_pfix]
      of [MetaRocq.Utils.PartialFixpoint], copied here because the
      export library comes before the safe checker).  There is no fuel
      and no step budget (upstream had a budget of 10^7 steps); a
      diverging translation does not terminate. Nested-recursion closure is
      bounded by the finite recursor group size, independently of reduction.
    - [import_lean]: [resolve], then the translation, as an
      [import_result].

    Exactness.  The port follows upstream function by function,
    including the order in which OCaml evaluates arguments (right to
    left for the arguments of a function or a constructor, left to right
    for [List.map], [List.iter], [let ... and ...]): it decides which
    failure comes first and the order of the declarations.  Upstream's
    exceptions are [ires]: [Lean_export.Rejected] is [IReject] (exit
    code 1), [Lean_export.Error], [Failure], [Invalid_argument],
    [Not_found] and [Assert_failure] are [IDecline] (exit code 2).
    Structural equality of OCaml on terms is replaced by the specific
    tests it performs (a variable [tRel j], an inductive, a universe
    instance compared with [Instance.eqb]), or, for the parameter types
    of a constructor, by equality of the printed terms ([same_term]).
    One test is not upstream's: [step_project] declines the projection of
    an inductive that is not the first of its block, which no translated
    environment has (a Lean block has one body).

    Extraction: [translator_pfix] extracts to a [let rec] over the call
    tree ([computational_image], a [Wf.Fix]) and [orec_inst] to a plain
    recursive interpreter; the proofs are erased. *)
From Stdlib Require Import List NArith Bool Init.Wf MSetPositive FMapPositive.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType Environment StringLit.
From MetaRocq.Template Require Import Ast DefinitionHeights.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm LeanAst LeanQuotient.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

(** ** The executable fixed point *)

(** Same as [MetaRocq.Utils.PartialFixpoint.computational_pfix]. *)
Definition translator_wf {A B} (f : forall x : A, orec A B (B x)) :
    well_founded (fun x y : { x | domain f x } => partial_lt f (proj1_sig x) (proj1_sig y)) :=
  Acc_intro_generator 1000 (wf_partial f).

Definition translator_image {A B} (f : forall x : A, orec A B (B x))
    (a : A) (h : domain f a) : oimage f (f a) :=
  @Fix ({ x | domain f x }) _ (translator_wf f)
    (fun x => oimage f (f (proj1_sig x)))
    (fun x recurse =>
      orec_inst f (f (proj1_sig x)) (proj2_sig x) (proj2_sig x)
        (fun _ edge => edge)
        (fun y hy edge => recurse (@exist _ _ y hy) edge))
    (@exist _ _ a h).

Definition translator_pfix {A B} (f : forall x : A, orec A B (B x)) (a : A) : partial (B a) :=
  guarded (mkprop (domain f a))
    (fun h => proj1_sig (translator_image f a h)).

(** ** Resolved Lean syntax *)

Inductive xlev : Set :=
| LvZero
| LvSucc (l : xlev)
| LvMax (a b : xlev)
| LvIMax (a b : xlev)
| LvParam (n : lean_name).

Inductive xexpr : Set :=
| XBVar (n : N)
| XSort (l : xlev)
| XConst (n : lean_name) (us : list xlev)
| XApp (f a : xexpr)
| XLam (n : lean_name) (ty body : xexpr)
| XPi (n : lean_name) (ty body : xexpr)
| XLet (n : lean_name) (ty val body : xexpr)
| XProj (tn : lean_name) (idx : N) (s : xexpr)
| XNat (s : string)
| XStr (s : string).

(** Irreducibility controls speculative delta priority, never body availability. *)
Record xconst : Set := {
  xc_name : lean_name; xc_univs : list lean_name; xc_type : xexpr; xc_body : option xexpr;
  xc_theorem : bool; xc_irreducible : bool;
  (** A Lean [opaque] declaration (an irreducible [def] is not). *)
  xc_opaque : bool; xc_hints : hints }.
Record xctor : Set := { xk_name : lean_name; xk_type : xexpr; xk_nfields : nat }.
Record xrule : Set := { xru_ctor : lean_name; xru_nfields : nat; xru_rhs : xexpr }.
Record xrec : Set := {
  xrec_name : lean_name; xrec_univs : list lean_name; xrec_type : xexpr; xrec_rules : list xrule;
  xrec_nparams : nat; xrec_nindices : nat; xrec_nmotives : nat; xrec_nminors : nat }.
Record xind : Set := {
  xi_name : lean_name; xi_univs : list lean_name; xi_type : xexpr; xi_nparams : nat;
  xi_nindices : nat; xi_recursive : bool; xi_ctors : list xctor; xi_recs : list xrec }.
Record xquot : Set := { xq_kind : quot_kind; xq_name : lean_name; xq_univs : list lean_name; xq_type : xexpr }.

Inductive xdecl : Set :=
| XDConst (c : xconst)
| XDInd (i : xind)
| XDQuot (q : xquot).

(** ** Resolution and the checks of [Lean_export.read] *)

(** Names as keys of sets and maps of kernel names. *)
Definition name_key_reference (n : lean_name) : kername := (MPfile [], render_name n).

(** Runtime sharing is allowed only for a computation of this exact, immutable
    name's reference key. The proof argument is erased during extraction. *)
Definition name_key_shared (n : lean_name) (compute : unit -> kername)
  (_ : forall u, compute u = name_key_reference n) : kername := compute tt.
Definition name_key (n : lean_name) : kername :=
  name_key_shared n (fun _ => name_key_reference n) (fun _ => eq_refl).
Lemma name_key_exact n : name_key n = (MPfile [], render_name n).
Proof. reflexivity. Qed.

(** The kernel names of a reference, read off the shared key of the name:
    [name_key n] already holds [render_name n], and its computation is shared
    by [name_key_shared], so a reference does not render its name again. Both
    are [kn] and [kn_rec] by computation; no extraction directive is added. *)
Definition kn_shared (n : lean_name) (mask : N) : kername :=
  (MPfile ["LeanDirect"], snd (name_key n) ^ "@" ^ string_of_N mask).
Definition kn_rec_shared (n : lean_name) (mask : N) : kername :=
  (MPdot (MPfile ["LeanDirect"]) "Rec", snd (name_key n) ^ "@" ^ string_of_N mask).

(** Runtime index of a finite map of kernel names. The reuse is allowed only
    for a computation of the reference lookup of this key in this map. The
    proof argument is erased during extraction. *)
Definition kername_find_shared {A : Type} (m : KernameMap.t A) (k : kername)
  (compute : unit -> option A) (_ : forall u, compute u = KernameMap.find k m) : option A :=
  compute tt.
Lemma kername_find_shared_exact {A : Type} (m : KernameMap.t A) k :
  kername_find_shared m k (fun _ => KernameMap.find k m) (fun _ => eq_refl) = KernameMap.find k m.
Proof. reflexivity. Qed.
Lemma kn_shared_exact n mask : kn_shared n mask = kn n mask.
Proof. reflexivity. Qed.
Lemma kn_rec_shared_exact n mask : kn_rec_shared n mask = kn_rec n mask.
Proof. reflexivity. Qed.

(** The parse tables.  Export ids are dense, so nearly every node of a
    positive trie holds an entry; [FMapPositive] boxes each one in an
    [option], two extra words per entry.  [ParseTable] is the same trie with
    the entry stored in the node itself, and has the three lookup laws the
    proofs use. *)
Module ParseTable.
  Inductive t (A : Type) : Type :=
  | Leaf : t A
  | Hole : t A -> t A -> t A
  | Entry : t A -> A -> t A -> t A.
  Arguments Leaf {A}.
  Arguments Hole {A} l r.
  Arguments Entry {A} l x r.

  Definition empty (A : Type) : t A := Leaf.

  Definition node {A} (l : t A) (o : option A) (r : t A) : t A :=
    match o with Some x => Entry l x r | None => Hole l r end.

  Fixpoint find {A} (i : positive) (m : t A) {struct m} : option A :=
    match m with
    | Leaf => None
    | Hole l r | Entry l _ r =>
        match i with
        | xH => match m with Entry _ x _ => Some x | _ => None end
        | xO i => find i l
        | xI i => find i r
        end
    end.

  Fixpoint add {A} (i : positive) (x : A) (m : t A) : t A :=
    match m with
    | Leaf =>
        match i with
        | xH => Entry Leaf x Leaf
        | xO i => Hole (add i x Leaf) Leaf
        | xI i => Hole Leaf (add i x Leaf)
        end
    | Hole l r =>
        match i with
        | xH => Entry l x r
        | xO i => Hole (add i x l) r
        | xI i => Hole l (add i x r)
        end
    | Entry l y r =>
        match i with
        | xH => Entry l x r
        | xO i => Entry (add i x l) y r
        | xI i => Entry l y (add i x r)
        end
    end.

  Lemma gempty {A} (i : positive) : find i (empty A) = None.
  Proof. reflexivity. Qed.

  Lemma gleaf {A} (i : positive) : find i (@Leaf A) = None.
  Proof. reflexivity. Qed.

  Lemma gss {A} (i : positive) (x : A) (m : t A) : find i (add i x m) = Some x.
  Proof.
    revert m; induction i as [i ih|i ih|]; intros [|l r|l y r]; cbn; try reflexivity; apply ih.
  Qed.

  Lemma gso {A} (i j : positive) (x : A) (m : t A) :
    i <> j -> find i (add j x m) = find i m.
  Proof.
    revert i m; induction j as [j ih|j ih|]; intros [i|i|] m ne;
      destruct m as [|l r|l y r]; cbn; try reflexivity;
      try (apply ih; congruence);
      try (rewrite ih; [apply gleaf|congruence]);
      congruence.
  Qed.
End ParseTable.

(** A compressed table for memos keyed by sparse large stamps.  Such a memo
    starts empty and stays small while its keys are large global stamps, so
    [ParseTable] would allocate a full-depth chain on every insertion.  Here
    a subtree holding a single binding is one [Leaf] carrying the whole
    remaining key.  The interface and the three lookup laws mirror
    [ParseTable]. *)
Module StampMemo.
  Inductive t (A : Type) : Type :=
  | Empty : t A
  | Leaf : positive -> A -> t A
  | Hole : t A -> t A -> t A
  | Entry : t A -> A -> t A -> t A.
  Arguments Empty {A}.
  Arguments Leaf {A} k x.
  Arguments Hole {A} l r.
  Arguments Entry {A} l x r.

  Definition empty (A : Type) : t A := Empty.

  Fixpoint find {A} (i : positive) (m : t A) {struct m} : option A :=
    match m with
    | Empty => None
    | Leaf k x => if Pos.eqb i k then Some x else None
    | Hole l r =>
        match i with
        | xH => None
        | xO i => find i l
        | xI i => find i r
        end
    | Entry l x r =>
        match i with
        | xH => Some x
        | xO i => find i l
        | xI i => find i r
        end
    end.

  (** [split i x k y] is the table holding [i -> x] and [k -> y], for
      [i <> k]: branch one bit at a time until the two keys diverge.  (On
      equal keys it returns a table holding [i -> x] only; [add] never calls
      it that way.) *)
  Fixpoint split {A} (i : positive) (x : A) (k : positive) (y : A) {struct i} : t A :=
    match i, k with
    | xH, xH => Leaf xH x
    | xH, xO k => Entry (Leaf k y) x Empty
    | xH, xI k => Entry Empty x (Leaf k y)
    | xO i, xH => Entry (Leaf i x) y Empty
    | xI i, xH => Entry Empty y (Leaf i x)
    | xO i, xI k => Hole (Leaf i x) (Leaf k y)
    | xI i, xO k => Hole (Leaf k y) (Leaf i x)
    | xO i, xO k => Hole (split i x k y) Empty
    | xI i, xI k => Hole Empty (split i x k y)
    end.

  Fixpoint add {A} (i : positive) (x : A) (m : t A) {struct m} : t A :=
    match m with
    | Empty => Leaf i x
    | Leaf k y => if Pos.eqb i k then Leaf i x else split i x k y
    | Hole l r =>
        match i with
        | xH => Entry l x r
        | xO i => Hole (add i x l) r
        | xI i => Hole l (add i x r)
        end
    | Entry l y r =>
        match i with
        | xH => Entry l x r
        | xO i => Entry (add i x l) y r
        | xI i => Entry l y (add i x r)
        end
    end.

  (** Insert only when the key is absent.  One pass, but the path to an
      already present key is rebuilt (the result is equal, not physically
      the same table), so on a hit [find] alone is cheaper. *)
  Fixpoint add_absent {A} (i : positive) (x : A) (m : t A) {struct m} : t A :=
    match m with
    | Empty => Leaf i x
    | Leaf k y => if Pos.eqb i k then m else split i x k y
    | Hole l r =>
        match i with
        | xH => Entry l x r
        | xO i => Hole (add_absent i x l) r
        | xI i => Hole l (add_absent i x r)
        end
    | Entry l y r =>
        match i with
        | xH => m
        | xO i => Entry (add_absent i x l) y r
        | xI i => Entry l y (add_absent i x r)
        end
    end.

  Lemma gempty {A} (i : positive) : find i (empty A) = None.
  Proof. reflexivity. Qed.

  Lemma split_same {A} (i : positive) (x : A) (k : positive) (y : A) :
    find i (split i x k y) = Some x.
  Proof.
    revert k; induction i as [i ih|i ih|]; intros [k|k|]; cbn;
      rewrite ?Pos.eqb_refl; try reflexivity; apply ih.
  Qed.

  Lemma split_other {A} (i j : positive) (x : A) (k : positive) (y : A) :
    i <> j -> j <> k -> find i (split j x k y) = find i (Leaf k y).
  Proof.
    revert i k; induction j as [j ih|j ih|]; intros [i|i|] [k|k|] ne ne'; cbn;
      try reflexivity; try congruence;
      try (rewrite ih by congruence; cbn);
      repeat match goal with
        | |- context [Pos.eqb ?a ?b] => destruct (Pos.eqb_spec a b)
        end;
      congruence.
  Qed.

  Lemma gss {A} (i : positive) (x : A) (m : t A) : find i (add i x m) = Some x.
  Proof.
    revert i; induction m as [|k y|l ihl r ihr|l ihl y r ihr]; intros i; cbn.
    - now rewrite Pos.eqb_refl.
    - destruct (Pos.eqb i k); cbn.
      + now rewrite Pos.eqb_refl.
      + apply split_same.
    - destruct i; cbn; auto.
    - destruct i; cbn; auto.
  Qed.

  Lemma gso {A} (i j : positive) (x : A) (m : t A) :
    i <> j -> find i (add j x m) = find i m.
  Proof.
    revert i j; induction m as [|k y|l ihl r ihr|l ihl y r ihr]; intros i j ne; cbn.
    - destruct (Pos.eqb_spec i j); congruence.
    - destruct (Pos.eqb_spec j k) as [->|ne'].
      + cbn. destruct (Pos.eqb_spec i k); congruence.
      + now apply split_other.
    - destruct j, i; cbn; try reflexivity; try congruence;
        (apply ihl || apply ihr); congruence.
    - destruct j, i; cbn; try reflexivity; try congruence;
        (apply ihl || apply ihr); congruence.
  Qed.

  Lemma add_absent_spec {A} (k : positive) (v : A) (m : t A) :
    add_absent k v m = match find k m with Some _ => m | None => add k v m end.
  Proof.
    revert k; induction m as [|j y|l ihl r ihr|l ihl y r ihr]; intros k; cbn.
    - reflexivity.
    - destruct (Pos.eqb k j); reflexivity.
    - destruct k as [k|k|]; cbn; try reflexivity.
      + rewrite ihr. destruct (find k r); reflexivity.
      + rewrite ihl. destruct (find k l); reflexivity.
    - destruct k as [k|k|]; cbn; try reflexivity.
      + rewrite ihr. destruct (find k r); reflexivity.
      + rewrite ihl. destruct (find k l); reflexivity.
  Qed.
End StampMemo.

Record rstate := {
  rs_names : ParseTable.t lean_name; rs_levels : ParseTable.t xlev; rs_exprs : ParseTable.t xexpr;
  rs_reserved : KernameSet.t; rs_decls : list xdecl (* newest first *) }.

(** Name id 0 is the anonymous name, level id 0 is zero. *)
Definition rs_init : rstate := {|
  rs_names := ParseTable.add (N.succ_pos 0) [] (ParseTable.empty _);
  rs_levels := ParseTable.add (N.succ_pos 0) LvZero (ParseTable.empty _);
  rs_exprs := ParseTable.empty _; rs_reserved := KernameSet.empty; rs_decls := [] |}.

(** The Sort-0 specialization of Quot in leanexport 3.2 lives in Type.
    Supply a private one-field carrier and its projection in Rocq4All.
    These are ordinary checked declarations with no axioms. The field
    holds the proof, and record eta justifies dependent induction. *)
Definition proof_box_ind : xind :=
  let prop := XSort LvZero in
  let box := XConst proof_box_name [] in
  {| xi_name := proof_box_name; xi_univs := [];
     xi_type := XPi [NStr "p"] prop (XSort (LvSucc LvZero));
     xi_nparams := 1; xi_nindices := 0; xi_recursive := false;
     xi_ctors := [{| xk_name := proof_box_mk_name; xk_nfields := 1;
                     xk_type := XPi [NStr "p"] prop (XPi [NStr "down"] (XBVar 0) (XApp box (XBVar 1))) |}];
     xi_recs := [] |}.

Definition proof_box_down : xconst :=
  let prop := XSort LvZero in
  let box := XApp (XConst proof_box_name []) (XBVar 0) in
  {| xc_name := proof_box_down_name; xc_univs := [];
     xc_type := XPi [NStr "p"] prop (XPi [] box (XBVar 1));
     xc_body := Some (XLam [NStr "p"] prop (XLam [] box (XProj proof_box_name 0 (XBVar 0))));
     xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HAbbrev |}.

Definition rs_quot_init : rstate :=
  {| rs_names := rs_names rs_init; rs_levels := rs_levels rs_init;
     rs_exprs := rs_exprs rs_init;
     rs_reserved := KernameSet.add (name_key proof_box_name)
       (KernameSet.add (name_key proof_box_mk_name)
         (KernameSet.add (name_key proof_box_down_name) KernameSet.empty));
     rs_decls := [XDConst proof_box_down; XDInd proof_box_ind] |}.

Definition rs_start m :=
  match ExportMeta.meta_format m with
  | Some fmt =>
    match ExportMeta.format_version fmt with
    | Some v => if String.eqb v "3.2.0" then rs_quot_init else rs_init
    | _ => rs_init end
  | _ => rs_init end.

Definition r_name (st : rstate) (i : N) : ires lean_name :=
  match ParseTable.find (N.succ_pos i) (rs_names st) with
  | Some n => IOk n | None => IDecline ("unknown name id " ^ string_of_N i) end.
Definition r_level (st : rstate) (i : N) : ires xlev :=
  match ParseTable.find (N.succ_pos i) (rs_levels st) with
  | Some l => IOk l | None => IDecline ("unknown level id " ^ string_of_N i) end.
Definition r_expr (st : rstate) (i : N) : ires xexpr :=
  match ParseTable.find (N.succ_pos i) (rs_exprs st) with
  | Some e => IOk e | None => IDecline ("unknown expression id " ^ string_of_N i) end.

Fixpoint has_dup (ns : list lean_name) : bool :=
  match ns with
  | [] => false
  | n :: ns => existsb (name_eqb n) ns || has_dup ns
  end.

(** [ns]: universe parameters, without duplicates. *)
Definition r_params (st : rstate) (ids : list N) : ires (list lean_name) :=
  ilet ns := imap (r_name st) ids in
  if has_dup ns then IReject "duplicate universe parameters" else IOk ns.

(** Every declaration name goes through [reserve], which refuses a name
    declared twice.  [Quot.sound] is an ordinary axiom: quotients are
    the kernel's quotient primitives ([build_quotient]), which have no
    representative projection, and the set model admits [Quot.sound]
    ([setmodel/theories/ConsistencySpec.v], [quot_sound_type]). *)
Definition reserve (st : rstate) (n : lean_name) : ires rstate :=
  if KernameSet.mem (name_key n) (rs_reserved st) then IReject ("duplicate declaration " ^ show_name n)
  else IOk {| rs_names := rs_names st; rs_levels := rs_levels st; rs_exprs := rs_exprs st;
              rs_reserved := KernameSet.add (name_key n) (rs_reserved st); rs_decls := rs_decls st |}.

Definition push_decl (st : rstate) (d : xdecl) : rstate :=
  {| rs_names := rs_names st; rs_levels := rs_levels st; rs_exprs := rs_exprs st;
     rs_reserved := rs_reserved st; rs_decls := d :: rs_decls st |}.

Definition unsafe_msg : string := "unsafe and partial declarations are not kernel proofs".

Definition r_unsafe (b : bool) : ires unit := if b then IReject unsafe_msg else IOk tt.

Definition r_name_rec (st : rstate) (r : lname_rec) : ires lean_name :=
  match r with
  | LNStr pre s => ilet p := r_name st pre in IOk (p ++ [NStr s])%list
  | LNNum pre i => ilet p := r_name st pre in IOk (p ++ [NNum i])%list
  end.

Definition r_level_rec (st : rstate) (r : llevel_rec) : ires xlev :=
  match r with
  | LLSucc l => ilet l := r_level st l in IOk (LvSucc l)
  | LLMax a b => ilet a := r_level st a in ilet b := r_level st b in IOk (LvMax a b)
  | LLIMax a b => ilet a := r_level st a in ilet b := r_level st b in IOk (LvIMax a b)
  | LLParam n => ilet n := r_name st n in IOk (LvParam n)
  end.

Definition r_expr_rec (st : rstate) (r : lexpr_rec) : ires xexpr :=
  match r with
  | LEBVar n => IOk (XBVar n)
  | LESort l => ilet l := r_level st l in IOk (XSort l)
  | LEConst n us => ilet n := r_name st n in ilet us := imap (r_level st) us in IOk (XConst n us)
  | LEApp f a => ilet f := r_expr st f in ilet a := r_expr st a in IOk (XApp f a)
  | LELam n ty body _ =>
    ilet n := r_name st n in ilet ty := r_expr st ty in ilet body := r_expr st body in IOk (XLam n ty body)
  | LEPi n ty body _ =>
    ilet n := r_name st n in ilet ty := r_expr st ty in ilet body := r_expr st body in IOk (XPi n ty body)
  | LELet n ty val body _ =>
    ilet n := r_name st n in ilet ty := r_expr st ty in ilet val := r_expr st val in
    ilet body := r_expr st body in IOk (XLet n ty val body)
  | LEProj tn idx s => ilet tn := r_name st tn in ilet s := r_expr st s in IOk (XProj tn idx s)
  | LENat s => IOk (XNat s)
  | LEStr s => IOk (XStr s)
  | LEMData _ e => r_expr st e
  end.

(** A constant ([axiom], [def], [thm], [opaque]). *)
Definition r_constant (st : rstate) (unsafe : bool) (name : N) (params : list N) (ty : N)
    (value : option N) (theorem irreducible opaque : bool) (hints : hints) : ires rstate :=
  ilet _ := r_unsafe unsafe in
  ilet n := r_name st name in
  ilet st := reserve st n in
  ilet body := (match value with Some v => ilet v := r_expr st v in IOk (Some v) | None => IOk None end) in
  ilet t := r_expr st ty in
  ilet univs := r_params st params in
  IOk (push_decl st (XDConst {| xc_name := n; xc_univs := univs; xc_type := t; xc_body := body;
                                xc_theorem := theorem; xc_irreducible := irreducible; xc_opaque := opaque; xc_hints := hints  |})).

Definition quot_shape (k : quot_kind) : list lean_comp * nat :=
  match k with
  | QType => ([], 1)
  | QCtor => ([NStr "mk"], 1)
  | QLift => ([NStr "lift"], 2)
  | QInd => ([NStr "ind"], 1)
  end.

Definition r_quot (st : rstate) (q : lquot) : ires rstate :=
  let '(suffix, arity) := quot_shape (q_kind q) in
  ilet n := r_name st (q_name q) in
  ilet univs := r_params st (q_levelParams q) in
  if negb (name_eqb n (NStr "Quot" :: suffix)) then IReject "misnamed quotient primitive" else
  if negb (Nat.eqb (List.length univs) arity) then IReject "quotient universe arity mismatch" else
  ilet st := reserve st n in
  ilet t := r_expr st (q_type q) in
  IOk (push_decl st (XDQuot {| xq_kind := q_kind q; xq_name := n; xq_univs := univs; xq_type := t |})).

Definition r_ctor (iname : lean_name) (i : linductive_val) (p : rstate * list xctor) (c : lctor_val) (idx : nat) :
    ires (rstate * list xctor) :=
  let '(st, acc) := p in
  ilet _ := r_unsafe (cv_isUnsafe c) in
  ilet induct := r_name st (cv_induct c) in
  if negb (N.eqb (cv_cidx c) (N.of_nat idx)) || negb (name_eqb induct iname)
     || negb (N.eqb (cv_numParams c) (iv_numParams i))
  then IReject "inconsistent constructor metadata" else
  ilet cname := r_name st (cv_name c) in
  ilet st := reserve st cname in
  ilet t := r_expr st (cv_type c) in
  IOk (st, (acc ++ [{| xk_name := cname; xk_type := t; xk_nfields := N.to_nat (cv_numFields c) |}])%list).

Fixpoint r_ctors (iname : lean_name) (i : linductive_val) (p : rstate * list xctor) (cs : list lctor_val) (idx : nat) :
    ires (rstate * list xctor) :=
  match cs with
  | [] => IOk p
  | c :: cs => ilet p := r_ctor iname i p c idx in r_ctors iname i p cs (S idx)
  end.

Definition r_rule (st : rstate) (r : lrec_rule) : ires xrule :=
  ilet c := r_name st (rr_ctor r) in ilet rhs := r_expr st (rr_rhs r) in
  IOk {| xru_ctor := c; xru_nfields := N.to_nat (rr_nfields r); xru_rhs := rhs |}.

Definition r_rec (iname : lean_name) (p : rstate * list xrec) (r : lrec_val) : ires (rstate * list xrec) :=
  let '(st, acc) := p in
  ilet _ := r_unsafe (rv_isUnsafe r) in
  ilet rname := r_name st (rv_name r) in
  if negb (name_eqb rname (iname ++ [NStr "rec"])%list) then IReject ("misnamed recursor for " ^ show_name iname) else
  ilet st := reserve st rname in
  ilet rules := imap (r_rule st) (rv_rules r) in
  ilet t := r_expr st (rv_type r) in
  ilet univs := r_params st (rv_levelParams r) in
  IOk (st, (acc ++ [{| xrec_name := rname; xrec_univs := univs; xrec_type := t; xrec_rules := rules;
    xrec_nparams := N.to_nat (rv_numParams r); xrec_nindices := N.to_nat (rv_numIndices r);
    xrec_nmotives := N.to_nat (rv_numMotives r); xrec_nminors := N.to_nat (rv_numMinors r) |}])%list).

Fixpoint r_recs (iname : lean_name) (p : rstate * list xrec) (rs : list lrec_val) : ires (rstate * list xrec) :=
  match rs with
  | [] => IOk p
  | r :: rs => ilet p := r_rec iname p r in r_recs iname p rs
  end.

(** Nested exports contain one recursor per motive, with auxiliary names
    [rec_1], ..., [rec_n]. Keep the exported rules, including calls between
    those recursors; translation will close them into nested fixpoints. *)
Definition nested_rec_name (iname : lean_name) (j : nat) : lean_name :=
  (iname ++ [NStr (match j with 0 => "rec" | _ => "rec_" ^ string_of_nat j end)])%list.

Definition r_nested_rec (p : rstate * list xrec) (r : lrec_val) : ires (rstate * list xrec) :=
  let '(st, acc) := p in
  ilet _ := r_unsafe (rv_isUnsafe r) in
  ilet rname := r_name st (rv_name r) in
  ilet st := reserve st rname in
  ilet rules := imap (r_rule st) (rv_rules r) in
  ilet t := r_expr st (rv_type r) in
  ilet univs := r_params st (rv_levelParams r) in
  IOk (st, (acc ++ [{| xrec_name := rname; xrec_univs := univs; xrec_type := t; xrec_rules := rules;
    xrec_nparams := N.to_nat (rv_numParams r); xrec_nindices := N.to_nat (rv_numIndices r);
    xrec_nmotives := N.to_nat (rv_numMotives r); xrec_nminors := N.to_nat (rv_numMinors r) |}])%list).

Fixpoint r_nested_recs (p : rstate * list xrec) (rs : list lrec_val) : ires (rstate * list xrec) :=
  match rs with
  | [] => IOk p
  | r :: rs => ilet p := r_nested_rec p r in r_nested_recs p rs
  end.

Definition r_nested_inductive (st : rstate) (i : linductive_val) (ctors : list lctor_val)
    (recs : list lrec_val) : ires rstate :=
  if negb (N.eqb (N.of_nat (List.length recs)) (N.succ (iv_numNested i)))
    || negb (iv_isRec i) then IReject "incomplete nested recursor group" else
  ilet iname := r_name st (iv_name i) in
  ilet st := reserve st iname in
  ilet (st, xctors) := r_ctors iname i (st, []) ctors 0 in
  ilet (st, xrecs) := r_nested_recs (st, []) recs in
  let expected := map (nested_rec_name iname) (seq 0 (List.length recs)) in
  if negb (forallb (fun n => existsb (fun r => name_eqb (xrec_name r) n) xrecs) expected)
  then IReject "misnamed nested recursor" else
  let minors := fold_left (fun n r => n + List.length (xrec_rules r)) xrecs 0 in
  if negb (forallb (fun r => Nat.eqb (xrec_nmotives r) (List.length recs) &&
      Nat.eqb (xrec_nparams r) (N.to_nat (iv_numParams i)) && Nat.eqb (xrec_nminors r) minors) xrecs)
  then IReject "inconsistent nested recursor metadata" else
  ilet t := r_expr st (iv_type i) in
  ilet univs := r_params st (iv_levelParams i) in
  IOk (push_decl st (XDInd {| xi_name := iname; xi_univs := univs; xi_type := t;
    xi_nparams := N.to_nat (iv_numParams i); xi_nindices := N.to_nat (iv_numIndices i);
    xi_recursive := iv_isRec i; xi_ctors := xctors; xi_recs := xrecs |})).

(** leanexport 3.2 omits the equations of Prop-only recursors. Reconstruct
    proof terms from the minor premises before running the ordinary recursor
    builder. No change to the wire records or to conversion is needed. The
    resulting cases and recursive calls go through annotation, type checking
    and the same structural recursion guard as explicit rules. *)
Module ProofRecursor.

Fixpoint lift_by (delta cutoff : N) (t : xexpr) : xexpr :=
  match t with
  | XBVar j => if N.ltb j cutoff then t else XBVar (N.add j delta)
  | XApp f a => XApp (lift_by delta cutoff f) (lift_by delta cutoff a)
  | XLam n a b => XLam n (lift_by delta cutoff a) (lift_by delta (N.succ cutoff) b)
  | XPi n a b => XPi n (lift_by delta cutoff a) (lift_by delta (N.succ cutoff) b)
  | XLet n a v b => XLet n (lift_by delta cutoff a) (lift_by delta cutoff v)
                         (lift_by delta (N.succ cutoff) b)
  | XProj n j s => XProj n j (lift_by delta cutoff s)
  | _ => t
  end.

Fixpoint telescope (t : xexpr) : list (lean_name * xexpr) * xexpr :=
  match t with
  | XPi n a b => let '(ds, result) := telescope b in ((n,a) :: ds, result)
  | _ => ([], t)
  end.

Definition abstract (ds : list (lean_name * xexpr)) (b : xexpr) :=
  fold_right (fun d body => XLam (fst d) (snd d) body) b ds.

Fixpoint spine (t : xexpr) (args : list xexpr) :=
  match t with
  | XApp f a => spine f (a :: args)
  | _ => (t, args)
  end.

Definition variables (count offset : nat) :=
  map (fun j => XBVar (N.of_nat j)) (List.rev (seq offset count)).

(** For a field [f : forall xs, I params indices], supply
    [fun xs => rec params motive minors indices (f xs)]. Its original
    type is under the earlier fields, so lift across this field and all
    later ones before traversing the field telescope. *)
Definition hypothesis (iname : lean_name) (r : xrec) (prefix nf j : nat)
    (field : lean_name * xexpr) : list xexpr :=
  let '(args, result) := telescope (lift_by (N.of_nat (nf - j)) 0%N (snd field)) in
  let '(h, actuals) := spine result [] in
  match h with
  | XConst name _ =>
      if name_eqb name iname then
        let arity := List.length args in
        let major := fold_left XApp (variables arity 0) (XBVar (N.of_nat (arity + nf - S j))) in
        let indices := skipn (xrec_nparams r) actuals in
        let self := XConst (xrec_name r) (map LvParam (xrec_univs r)) in
        [abstract args (fold_left XApp
          (variables prefix (arity + nf) ++ indices ++ [major])%list self)]
      else []
  | _ => []
  end.

Definition rule (iname : lean_name) (r : xrec) (prefix : list (lean_name * xexpr))
    (j : nat) (c : xctor) : xrule :=
  let remaining := xrec_nminors r - j in
  let nf := xk_nfields c in
  let minor := snd (nth (S (xrec_nparams r) + j) prefix ([], XSort LvZero)) in
  let fields := firstn nf (fst (telescope (lift_by (N.of_nat remaining) 0%N minor))) in
  let ihs := List.concat (mapi (hypothesis iname r (List.length prefix) nf) fields) in
  let body := fold_left XApp (variables nf 0 ++ ihs)%list (XBVar (N.of_nat (nf + remaining - 1))) in
  {| xru_ctor := xk_name c; xru_nfields := nf;
     xru_rhs := abstract prefix (abstract fields body) |}.

Definition complete (iname : lean_name) (ctors : list xctor) (r : xrec) : xrec :=
  match xrec_rules r with
  | [] =>
      let np := xrec_nparams r in
      let binders := fst (telescope (xrec_type r)) in
      let prefix := firstn (np + 1 + xrec_nminors r) binders in
      match nth_error prefix np with
      | Some (_, motive) =>
          match snd (telescope motive) with
          | XSort LvZero =>
              {| xrec_name := xrec_name r; xrec_univs := xrec_univs r;
                 xrec_type := xrec_type r; xrec_rules := mapi (rule iname r prefix) ctors;
                 xrec_nparams := np; xrec_nindices := xrec_nindices r;
                 xrec_nmotives := xrec_nmotives r; xrec_nminors := xrec_nminors r |}
          | _ => r
          end
      | None => r
      end
  | _ => r
  end.
End ProofRecursor.

Definition r_inductive (st : rstate) (types : list linductive_val) (ctors : list lctor_val)
    (recs : list lrec_val) : ires rstate :=
  ilet i := (match types with [i] => IOk i
    | _ => IDecline "mutual inductives are not implemented by the direct importer" end) in
  ilet _ := r_unsafe (iv_isUnsafe i) in
  if negb (N.eqb (iv_numNested i) 0) then r_nested_inductive st i ctors recs else
  ilet iname := r_name st (iv_name i) in
  ilet st := reserve st iname in
  ilet (st, xctors) := r_ctors iname i (st, []) ctors 0 in
  (* The ordinary recursor's name is reserved even when its record is
     omitted by an export. *)
  ilet (st, xrecs) := r_recs iname (st, []) recs in
  ilet st := (match recs with [] => reserve st (iname ++ [NStr "rec"])%list | _ => IOk st end) in
  ilet t := r_expr st (iv_type i) in
  ilet univs := r_params st (iv_levelParams i) in
  IOk (push_decl st (XDInd {| xi_name := iname; xi_univs := univs; xi_type := t;
    xi_nparams := N.to_nat (iv_numParams i); xi_nindices := N.to_nat (iv_numIndices i);
    xi_recursive := iv_isRec i; xi_ctors := xctors; xi_recs :=
      match iv_flags i with
      | Flags32 _ false _ _ _ => map (ProofRecursor.complete iname xctors) xrecs
      | _ => xrecs
      end |})).

Definition r_decl (st : rstate) (d : ldecl) : ires rstate :=
  match d with
  | LAxiom a => r_constant st (ax_isUnsafe a) (ax_name a) (ax_levelParams a) (ax_type a) None false false false HOpaque
  | LDef d =>
    r_constant st (match def_safety d with SSafe => false | _ => true end)
      (def_name d) (def_levelParams d) (def_type d) (Some (def_value d)) false (def_irreducible d) false (def_hints d)
  | LThm t => r_constant st false (thm_name t) (thm_levelParams t) (thm_type t) (Some (thm_value t)) true false false HOpaque
  | LOpaque o => r_constant st (op_isUnsafe o) (op_name o) (op_levelParams o) (op_type o) (Some (op_value o)) false true true HOpaque
  | LQuot q => r_quot st q
  | LInductive types ctors recs => r_inductive st types ctors recs
  end.

Definition r_line (st : rstate) (l : lline) : ires rstate :=
  match l with
  | LName id r =>
    ilet n := r_name_rec st r in
    IOk {| rs_names := ParseTable.add (N.succ_pos id) n (rs_names st); rs_levels := rs_levels st;
           rs_exprs := rs_exprs st; rs_reserved := rs_reserved st; rs_decls := rs_decls st |}
  | LLevel id r =>
    ilet v := r_level_rec st r in
    IOk {| rs_names := rs_names st; rs_levels := ParseTable.add (N.succ_pos id) v (rs_levels st);
           rs_exprs := rs_exprs st; rs_reserved := rs_reserved st; rs_decls := rs_decls st |}
  | LExpr id r =>
    ilet e := r_expr_rec st r in
    IOk {| rs_names := rs_names st; rs_levels := rs_levels st;
           rs_exprs := ParseTable.add (N.succ_pos id) e (rs_exprs st);
           rs_reserved := rs_reserved st; rs_decls := rs_decls st |}
  | LDecl d => r_decl st d
  end.

Fixpoint r_lines (st : rstate) (ls : list lline) : ires rstate :=
  match ls with
  | [] => IOk st
  | l :: ls => ilet st := r_line st l in r_lines st ls
  end.

(** The declarations of a file, oldest first. *)
Definition resolve (f : lfile) : ires (list xdecl) :=
  ilet st := r_lines (rs_start (lf_meta f)) (lf_lines f) in IOk (List.rev (rs_decls st)).

(** ** Sharing skeletons

    Export expressions are DAGs; [resolve] turns them into [xexpr] trees and
    the translator walks those trees, so a subterm shared [n] times is
    translated and annotated [n] times.  A skeleton is a parallel tree that
    names each resolved expression line by a fresh stamp: two positions of a
    tree carry the same stamp when they come from the same line, hence are
    the same [xexpr].  Skeletons are performance data only.  The translator
    falls back to the plain walk where a skeleton is [SkNone]; the batch
    import paths pass no skeletons at all. *)
Inductive xsk : Type :=
| SkNone
| SkLeaf (s : positive)
| SkApp (s : positive) (f a : xsk)
| SkBind (s : positive) (a b : xsk)
| SkLet (s : positive) (a v b : xsk)
| SkProj (s : positive) (c : xsk).

Definition sk_stamp (k : xsk) : option positive :=
  match k with
  | SkNone => None
  | SkLeaf s | SkApp s _ _ | SkBind s _ _ | SkLet s _ _ _ | SkProj s _ => Some s
  end.

(** The skeletons of a constant's type and body. *)
Record csk := { csk_type : xsk; csk_body : xsk }.
Definition csk_none : csk := {| csk_type := SkNone; csk_body := SkNone |}.

(** Constant skeletons, keyed by [name_key] of the constant's name. *)
Definition sktable := KernameMap.t csk.

(** The skeletons of the expression lines read so far, beside [rstate]. *)
Record skstate := { sk_next : positive; sk_exprs : ParseTable.t xsk }.
Definition sk_init : skstate := {| sk_next := 1; sk_exprs := ParseTable.empty _ |}.

Definition sk_find (st : skstate) (i : N) : xsk :=
  match ParseTable.find (N.succ_pos i) (sk_exprs st) with Some k => k | None => SkNone end.

(** Mirrors [r_expr_rec]: metadata is transparent. *)
Definition sk_expr_rec (st : skstate) (r : lexpr_rec) : xsk :=
  let s := sk_next st in
  match r with
  | LEBVar _ | LESort _ | LEConst _ _ | LENat _ | LEStr _ => SkLeaf s
  | LEApp f a => SkApp s (sk_find st f) (sk_find st a)
  | LELam _ ty body _ | LEPi _ ty body _ => SkBind s (sk_find st ty) (sk_find st body)
  | LELet _ ty val body _ => SkLet s (sk_find st ty) (sk_find st val) (sk_find st body)
  | LEProj _ _ c => SkProj s (sk_find st c)
  | LEMData _ e => sk_find st e
  end.

Definition sk_line (l : lline) (st : skstate) : skstate :=
  match l with
  | LExpr id r =>
    {| sk_next := Pos.succ (sk_next st);
       sk_exprs := ParseTable.add (N.succ_pos id) (sk_expr_rec st r) (sk_exprs st) |}
  | _ => st
  end.

(** The skeletons of a constant declaration line ([r_constant]'s ids). *)
Definition sk_decl (st : skstate) (d : ldecl) : option csk :=
  match d with
  | LAxiom a => Some {| csk_type := sk_find st (ax_type a); csk_body := SkNone |}
  | LDef d => Some {| csk_type := sk_find st (def_type d); csk_body := sk_find st (def_value d) |}
  | LThm t => Some {| csk_type := sk_find st (thm_type t); csk_body := sk_find st (thm_value t) |}
  | LOpaque o => Some {| csk_type := sk_find st (op_type o); csk_body := sk_find st (op_value o) |}
  | _ => None
  end.

(** ** The translation ([direct_template.ml]) *)

Inductive symbol : Set :=
| SymC (c : xconst)
| SymI (i : xind)
| SymK (i : xind) (k : nat)
| SymR (i : xind) (r : xrec)
| SymQ (q : xquot).

Definition symbol_univs (s : symbol) : list lean_name :=
  match s with
  | SymC c => xc_univs c
  | SymI i | SymK i _ => xi_univs i
  | SymR _ r => xrec_univs r
  | SymQ q => xq_univs q
  end.

Definition symbols := KernameMap.t symbol.

Definition symbol_table (ds : list xdecl) : symbols :=
  fold_left (fun m d =>
    match d with
    | XDConst c => KernameMap.add (name_key (xc_name c)) (SymC c) m
    | XDQuot q => KernameMap.add (name_key (xq_name q)) (SymQ q) m
    | XDInd i =>
      let m := KernameMap.add (name_key (xi_name i)) (SymI i) m in
      let m := fold_left (fun m '(j, c) => KernameMap.add (name_key (xk_name c)) (SymK i j) m)
        (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i)) m in
      fold_left (fun m r => KernameMap.add (name_key (xrec_name r)) (SymR i r) m) (xi_recs i) m
    end) ds (KernameMap.empty _).

(** The translated declarations, by kernel name. *)
Definition genv := KernameMap.t Env.global_decl.

Record istate := {
  st_globals : genv;
  st_busy : KernameSet.t;
  st_done : KernameSet.t;
  st_decls : Env.global_declarations (* newest first *) }.

Definition st_init : istate := {| st_globals := KernameMap.empty _; st_busy := KernameSet.empty;
  st_done := KernameSet.empty; st_decls := [] |}.

(** [Hashtbl.add st.globals]: visible to lookups, not a declaration. *)
Definition add_global (st : istate) (k : kername) (d : Env.global_decl) : istate :=
  {| st_globals := KernameMap.add k d (st_globals st); st_busy := st_busy st; st_done := st_done st;
     st_decls := st_decls st |}.

(** [push]: a declaration of the result. *)
Definition definition_height (st : istate) (body : option Ast.term) : nat :=
  constant_definition_height (fun kn =>
    match KernameMap.find kn (st_globals st) with
    | Some (Env.ConstantDecl cb) => cb.(Env.cst_height)
    | _ => 0
    end) body.

Definition push (st : istate) (k : kername) (d : Env.global_decl) : istate :=
  {| st_globals := KernameMap.add k d (st_globals st); st_busy := st_busy st; st_done := st_done st;
     st_decls := (k, d) :: st_decls st |}.

Definition set_busy (st : istate) (busy : KernameSet.t) : istate :=
  {| st_globals := st_globals st; st_busy := busy; st_done := st_done st; st_decls := st_decls st |}.
(** Hooks for the extracted mirror of the current immutable completed-name
    set. The persistent set remains the reference state. *)
Definition completed_name_mem (k : kername) (names : KernameSet.t) : bool :=
  KernameSet.mem k names.

Definition completed_name_add (k : kername) (names : KernameSet.t) : KernameSet.t :=
  KernameSet.add k names.

Definition set_done (st : istate) (done_ : KernameSet.t) : istate :=
  {| st_globals := st_globals st; st_busy := st_busy st; st_done := done_; st_decls := st_decls st |}.

(** Universe parameters and their sorts. *)
Definition uenv := list (lean_name * Sort.t).

Fixpoint uassoc (n : lean_name) (env : uenv) : option Sort.t :=
  match env with
  | [] => None
  | (m, u) :: env => if name_eqb n m then Some u else uassoc n env
  end.

Fixpoint level (env : uenv) (l : xlev) : ires Sort.t :=
  match l with
  | LvZero => IOk Sort.sSProp
  | LvParam n => match uassoc n env with Some u => IOk u | None => IReject ("unbound universe " ^ show_name n) end
  | LvSucc l => ilet s := level env l in IOk (Sort.super s)
  | LvMax a b => ilet sb := level env b in ilet sa := level env a in IOk (Sort.sup sa sb)
  | LvIMax a b =>
    ilet v := level env b in
    if Sort.is_sprop v then IOk v else ilet sa := level env a in IOk (Sort.sup sa v)
  end.

Definition sort_mask (us : list Sort.t) : N :=
  fold_left N.lor (mapi (fun i u => if Sort.is_sprop u then N.shiftl 1 (N.of_nat i) else 0%N) us) 0%N.

Fixpoint instance_of (us : list Sort.t) : ires Instance.t :=
  match us with
  | [] => IOk []
  | Sort.sType u :: us => ilet r := instance_of us in IOk (u :: r)
  | Sort.sSProp :: us => instance_of us
  | Sort.sProp :: _ => IDecline "unexpected Prop universe"
  end.

(** [None] retains the ordinary translator's specialization and bounds.
    With a policy, an insensitive slot carries the numeric Lean level,
    including zero, in a Template universe variable. *)
Definition universe_policy := lean_name -> option N.
Definition specialize_all : universe_policy := fun _ => None.

Fixpoint specialize_instance (bits : N) (us : list Sort.t) : list Sort.t :=
  match us with
  | [] => []
  | u :: rest =>
    let u := if Sort.is_sprop u && negb (N.odd bits) then Sort.sType zero_universe else u in
    u :: specialize_instance (N.div2 bits) rest
  end.

Definition universe_context_with (bits : option N) (ns : list lean_name) (mask : N)
    : ires (uenv * universes_decl) :=
  let '(env, _, names, cs) :=
    fold_left (fun '(env, index, names, cs) '(i, n) =>
      if N.testbit mask (N.of_nat i) then ((env ++ [(n, Sort.sSProp)])%list, index, names, cs)
      else
        let u := Universe.of_level (Level.lvar index) in
        ((env ++ [(n, Sort.sType u)])%list, S index, (names ++ [nNamed (show_name n)])%list,
         if match bits with None => true | Some b => N.testbit b (N.of_nat i) end
         then UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le u) cs
         else cs))
      (combine (seq 0 (List.length ns)) ns) ([], 0, [], UnivConstraintSet.empty) in
  IOk (env, Polymorphic_ctx (AUContext.make names cs)).

Definition universe_context := universe_context_with None.

(** One call type for the mutually recursive functions of upstream.  The
    weak-head evaluator and the type inference only read the translated
    declarations ([genv]); translation and [ensure] add declarations. *)
Inductive call : Type :=
| CWhnf (g : genv) (t : term)
| CInfer (g : genv) (ctx : Env.context) (t : term)
| CAnnotate (g : genv) (ctx : Env.context) (t : term)
| CProject (g : genv) (ctx : Env.context) (k : nat) (c : term)
| CTranslate (st : istate) (env : uenv) (e : xexpr)
| CEnsure (st : istate) (n : lean_name) (mask : N)
| CImport (st : istate) (ds : list xdecl).

Definition answer (c : call) : Type :=
  match c with
  | CTranslate _ _ _ => term * istate
  | CEnsure _ _ _ | CImport _ _ => istate
  | _ => term
  end.

Definition cret (c : call) : Type := ires (answer c).

Abbreviation M A := (orec call cret (ires A)).

Definition mret {A} (a : A) : M A := o_ret (IOk a).
Definition mreject {A} (msg : string) : M A := o_ret (IReject msg).
Definition mdecline {A} (msg : string) : M A := o_ret (IDecline msg).
Definition mlift {A} (r : ires A) : M A := o_ret r.

Definition mbind {A B} (m : M A) (k : A -> M B) : M B :=
  orec_bind m (fun r => match r with
    | IOk a => k a
    | IReject msg => o_ret (IReject msg)
    | IDecline msg => o_ret (IDecline msg)
    end).

Notation "'mlet' x ':=' m 'in' k" := (mbind m (fun x => k))
  (at level 100, x pattern, m at level 200, k at level 200, right associativity).

Fixpoint mmap {A B} (f : A -> M B) (l : list A) : M (list B) :=
  match l with
  | [] => mret []
  | x :: l => mlet y := f x in mlet ys := mmap f l in mret (y :: ys)
  end.

(** [List.map2]: [Invalid_argument] after the common prefix. *)
Fixpoint mmap2 {A B C} (f : A -> B -> M C) (l1 : list A) (l2 : list B) : M (list C) :=
  match l1, l2 with
  | [], [] => mret []
  | a :: l1, b :: l2 => mlet c := f a b in mlet cs := mmap2 f l1 l2 in mret (c :: cs)
  | _, _ => mdecline "List.map2"
  end.

(** The same, threading the state. *)
Fixpoint smap {A B} (f : istate -> A -> M (B * istate)) (st : istate) (l : list A) : M (list B * istate) :=
  match l with
  | [] => mret ([], st)
  | x :: l => mlet (y, st) := f st x in mlet (ys, st) := smap f st l in mret (y :: ys, st)
  end.

Fixpoint smap2 {A B C} (f : istate -> A -> B -> M (C * istate)) (st : istate) (l1 : list A) (l2 : list B) :
    M (list C * istate) :=
  match l1, l2 with
  | [], [] => mret ([], st)
  | a :: l1, b :: l2 => mlet (c, st) := f st a b in mlet (cs, st) := smap2 f st l1 l2 in mret (c :: cs, st)
  | _, _ => mdecline "List.map2"
  end.

Fixpoint mlist_init_aux {A} (f : nat -> M A) (j n : nat) : M (list A) :=
  match n with
  | 0 => mret []
  | S n => mlet x := f j in mlet xs := mlist_init_aux f (S j) n in mret (x :: xs)
  end.
Definition mlist_init {A} (n : nat) (f : nat -> M A) : M (list A) := mlist_init_aux f 0 n.

(** The recursive calls. *)
Definition whnf (g : genv) (t : term) : M term := o_rec (CWhnf g t) (fun r : ires term => o_ret r).
(* Unfold local definitions while keeping the original de Bruijn slots.
   Shift the older references before substitution, which removes one slot.
   The inserted body is lifted past the definition and the younger binders. *)
Fixpoint unfold_local_definitions (ctx : Env.context) (k : nat) (t : term) : term :=
  match ctx with
  | [] => t
  | d :: rest =>
    let t := match decl_body d with
             | Some body => subst [lift0 1 body] k (lift 1 (S k) t)
             | None => t
             end in
    unfold_local_definitions rest (S k) t
  end.

Definition infer (g : genv) (ctx : Env.context) (t : term) : M term :=
  o_rec (CInfer g ctx t) (fun r : ires term => o_ret r).
Definition annotate (g : genv) (ctx : Env.context) (t : term) : M term :=
  o_rec (CAnnotate g ctx t) (fun r : ires term => o_ret r).
Definition project (g : genv) (ctx : Env.context) (k : nat) (c : term) : M term :=
  o_rec (CProject g ctx k c) (fun r : ires term => o_ret r).
Definition translate (st : istate) (env : uenv) (e : xexpr) : M (term * istate) :=
  o_rec (CTranslate st env e) (fun r : ires (term * istate) => o_ret r).
Definition ensure (st : istate) (n : lean_name) (mask : N) : M istate :=
  o_rec (CEnsure st n mask) (fun r : ires istate => o_ret r).

Definition lookup (g : genv) (k : kername) : ires Env.global_decl :=
  match KernameMap.find k g with
  | Some d => IOk d
  | None => IDecline ("missing translated declaration " ^ snd k)
  end.

Definition idecl (g : genv) (i : inductive) : ires (Env.mutual_inductive_body * Env.one_inductive_body) :=
  ilet d := lookup g (inductive_mind i) in
  match d with
  | Env.InductiveDecl m =>
    ilet b := match inductive_ind i with
      | 0 => hd_i (Env.ind_bodies m)
      | j => nth_i (Env.ind_bodies m) j
      end in IOk (m, b)
  | _ => IDecline "expected inductive declaration"
  end.

Definition is_rel (j : nat) (t : term) : bool := match t with tRel n => Nat.eqb n j | _ => false end.

(** *** Weak-head evaluation

    Used only to discover binder relevances and projection metadata. *)

(** A natural literal in weak-head position exposes one constructor to
    iota: [Nat.rec] and [Nat.casesOn] on [n + 1] (the literal [1]) must
    reach [Nat.succ], as Lean's kernel converts a literal major premise. *)
Definition expose_nat (t : term) : term :=
  match t with
  | tNat i v => native_nat_constructor i v
  | _ => t
  end.

(** Lean's kernel computes [Nat.add], [Nat.sub], ... on two literals in
    binary ([NatLit.nat_op_checked]).  Without it, the weak-head evaluation
    runs their recursive definitions one successor at a time, and [2 ^ 32]
    in the statement of [Char.toUpper._proof_1] does not finish. *)
Definition nat_op_names : list (string * NatLit.nat_op) :=
  [("add", NatLit.NatAdd); ("sub", NatLit.NatSub); ("mul", NatLit.NatMul);
   ("pow", NatLit.NatPow); ("gcd", NatLit.NatGcd); ("mod", NatLit.NatMod);
   ("div", NatLit.NatDiv); ("beq", NatLit.NatBeq); ("ble", NatLit.NatBle);
   ("land", NatLit.NatLand); ("lor", NatLit.NatLor); ("xor", NatLit.NatXor);
   ("shiftLeft", NatLit.NatShiftLeft); ("shiftRight", NatLit.NatShiftRight)]%bs.

Definition nat_kn : kername := kn [NStr "Nat"] 0.
Definition bool_kn : kername := kn [NStr "Bool"] 0.

(** The operation and its two operands, for [Nat.op a b]. *)
Definition nat_op_app (f : term) (args : list term) : option (kername * NatLit.nat_op * term * term) :=
  match f, args with
  | tConst k [], [a; b] =>
    match find (fun '(s, _) => Kername.eqb k (kn [NStr "Nat"; NStr s] 0)) nat_op_names with
    | Some (_, op) => Some (k, op, a, b)
    | None => None
    end
  | _, _ => None
  end.

(** A weak-head normal natural number as a literal: a literal, [Nat.zero],
    or [Nat.succ] of a literal. *)
Definition nat_lit_view (t : term) : option (inductive * NatLit.natlit) :=
  match t with
  | tNat i v => Some (i, v)
  | tConstruct i 0 [] => if Kername.eqb (inductive_mind i) nat_kn then Some (i, NatLit.of_N 0) else None
  | tApp (tConstruct i 1 []) [tNat _ v] =>
    if Kername.eqb (inductive_mind i) nat_kn then Some (i, NatLit.succ v) else None
  | _ => None
  end.

Definition nat_op_result (op : NatLit.nat_op) (a b : term) : option term :=
  match nat_lit_view a, nat_lit_view b with
  | Some (i, x), Some (_, y) =>
    match NatLit.nat_op_checked op x y with
    | Some (NatLit.RNat r) => Some (tNat i r)
    | Some (NatLit.RBool v) => Some (tConstruct (ind bool_kn) (if v then 1 else 0) [])
    | None => None
    end
  | _, _ => None
  end.

(** Recognize the translated [Eq] singleton case from its declaration and
    its explicit inversion index. [ci_relevance] describes the result of the
    case, so the inductive declaration supplies the scrutinee's sort. *)
Definition equality_case_endpoints (g : genv) (ci : case_info)
    (p : predicate term) (bs : list (branch term)) : option (term * term * term) :=
  if eq_inductive (ci_ind ci) (ind (kn eq_name 0)) && Nat.eqb (ci_npar ci) 2 then
    match idecl g (ci_ind ci), pparams p, pinvert p, bs with
    | IOk (md, id), [_; lhs], Some [rhs], [br] =>
      match Env.ind_kelim id, Env.ind_ctors id, bcontext br with
      | IntoAny, [cd], [] =>
        match Env.cstr_args cd with
        | [] =>
          if Sort.is_sprop (Env.ind_sort id) && Nat.eqb (Env.ind_npars md) 2
          then Some (lhs, rhs, bbody br) else None
        | _ => None
        end
      | _, _, _ => None
      end
    | _, _, _, _ => None
    end
  else None.

(** The checked printer is injective on its successful outputs. *)
Definition equality_endpoint_eqb (x y : term) : bool :=
  match print_term_file_checked x, print_term_file_checked y with
  | Some sx, Some sy => String.eqb sx sy
  | _, _ => false
  end.

Lemma equality_endpoint_eqb_sound x y :
  equality_endpoint_eqb x y = true -> x = y.
Proof.
  unfold equality_endpoint_eqb.
  destruct (print_term_file_checked x) as [sx|] eqn:Hx; try discriminate.
  destruct (print_term_file_checked y) as [sy|] eqn:Hy; try discriminate.
  intro same. apply string_eqb_spec in same. subst sy.
  apply parse_print_term_file_checked in Hx, Hy. congruence.
Qed.

Definition whnf_equality_case (g : genv) (lhs rhs body : term)
    (ordinary : M term) : M term :=
  if equality_endpoint_eqb lhs rhs then whnf g body else
  orec_bind (whnf g lhs) (fun left =>
    match left with
    | IOk l =>
      orec_bind (whnf g rhs) (fun right =>
        match right with
        | IOk r => if equality_endpoint_eqb l r then whnf g body else ordinary
        | _ => ordinary
        end)
    | _ => ordinary
    end).

Definition step_whnf (g : genv) (t : term) : M term :=
  match t with
  | tCast c _ _ => whnf g c
  | tLetIn _ v _ b => whnf g (subst0 [v] b)
  | tStr _ _ x => whnf g x
  | tConst k u =>
    mlet d := mlift (lookup g k) in
    match d with
    | Env.ConstantDecl cb => match Env.cst_body cb with Some b => whnf g (inst u b) | None => mret t end
    | _ => mret t
    end
  | tApp f args =>
    match nat_op_app f args with
    | Some (k, op, a, b) =>
      (* on two literals, compute; otherwise unfold [k], as below *)
      mlet a := whnf g a in
      mlet b := whnf g b in
      match nat_op_result op a b with
      | Some r => mret r
      | None =>
        mlet d := mlift (lookup g k) in
        match d with
        | Env.ConstantDecl cb =>
          match Env.cst_body cb with Some body => whnf g (app body args) | None => mret t end
        | _ => mret t
        end
      end
    | None =>
    match f with
    | tProj p c =>
      (* project first and keep the arguments, so that a projected [Nat.add]
         reaches the literal case above instead of being unfolded as a head *)
      mlet c := whnf g c in
      let '(h, cargs) := deapp c in
      match h with
      | tConstruct _ _ _ =>
        mlet a := mlift (nth_i cargs (proj_npars p + proj_arg p)) in whnf g (app a args)
      | _ => mret (app (tProj p c) args)
      end
    | _ =>
    mlet f := whnf g f in
    match f, args with
    | tLambda _ _ b, x :: xs => whnf g (app (subst0 [x] b) xs)
    | tApp h xs, ys => whnf g (app h (xs ++ ys)%list)
    | tConst k _, _ =>
      (* [Quot.lift f h (Quot.mk r a) ⇝ f a], [Quot.ind h (Quot.mk r a) ⇝ h a] *)
      let eliminator := if Kername.eqb k (kn quot_lift_name 0) then Some (3, 5)
        else if Kername.eqb k (kn quot_ind_name 0) then Some (3, 4) else None in
      match eliminator with
      | Some (fi, qi) =>
        if Nat.leb (List.length args) qi then mret (app f args) else
        mlet q := mlift (nth_i args qi) in
        mlet q := whnf g q in
        let '(h, qargs) := deapp q in
        match h with
        | tConst m _ =>
          if Kername.eqb m (kn quot_mk_name 0) && Nat.eqb (List.length qargs) 3 then
            mlet fn := mlift (nth_i args fi) in
            mlet a := mlift (nth_i qargs 2) in
            mlet rest := mlift (drop (S qi) args) in
            whnf g (app fn (a :: rest))
          else mret (app f args)
        | _ => mret (app f args)
        end
      | None => mret (app f args)
      end
    | tFix ds i, _ =>
      mlet d := mlift (nth_i ds i) in
      let k := rarg d in
      if Nat.leb (List.length args) k then mret (app f args) else
      let '(domains, _) := products (dtype d) in
      mlet dom := mlift (nth_i domains k) in
      if relevance_eqb (binder_relevance (decl_name dom)) Irrelevant then mret (app f args) else
      mlet a := mlift (nth_i args k) in
      mlet a := whnf g a in
      match fst (deapp (expose_nat a)) with
      | tConstruct _ _ _ =>
        let fs := List.rev (mapi (fun i _ => tFix ds i) ds) in
        whnf g (app (subst0 fs (dbody d)) args)
      | _ => mret (app f args)
      end
    | _, _ => mret (app f args)
    end
    end
    end
  | tProj p c =>
    mlet c := whnf g c in
    let '(h, args) := deapp c in
    match h with
    | tConstruct _ _ _ => mlet a := mlift (nth_i args (proj_npars p + proj_arg p)) in whnf g a
    | _ => mret (tProj p c)
    end
  | tCase ci p c bs =>
    let ordinary :=
      mlet c := whnf g c in
      let '(h, args) := deapp (expose_nat c) in
      match h with
      | tConstruct i k _ =>
        if eq_inductive i (ci_ind ci) then
          mlet b := mlift (nth_i bs k) in
          mlet xs := mlift (drop (ci_npar ci) args) in
          whnf g (subst0 (List.rev xs) (bbody b))
        else mret (tCase ci p c bs)
      | _ => mret (tCase ci p c bs)
      end in
    match equality_case_endpoints g ci p bs with
    | Some (lhs, rhs, body) => whnf_equality_case g lhs rhs body ordinary
    | None => ordinary
    end
  | _ => mret t
  end.

Fixpoint apply_type (g : genv) (ty : term) (args : list term) : M term :=
  match args with
  | [] => mret ty
  | arg :: args =>
    mlet ty := whnf g ty in
    match ty with
    | tProd _ _ b => apply_type g (subst0 [arg] b) args
    | _ => mreject "application has a non-function type"
    end
  end.

Definition sort_of (g : genv) (ctx : Env.context) (a : term) : M Sort.t :=
  mlet ty := infer g ctx a in
  mlet ty := whnf g ty in
  match ty with
  | tSort s => mret s
  | _ => mreject "cannot discover the sort of a binder type"
  end.

(** *** Type inference *)
Definition step_infer (g : genv) (ctx : Env.context) (t : term) : M term :=
  match t with
  | tRel n => mlet d := mlift (nth_i ctx n) in mret (lift0 (n + 1) (decl_type d))
  | tSort s => mret (tSort (Sort.super s))
  | tConst k u =>
    mlet d := mlift (lookup g k) in
    match d with
    | Env.ConstantDecl d => mret (inst u (Env.cst_type d))
    | _ => mdecline "constant reference names an inductive"
    end
  | tInd i u => mlet (_, d) := mlift (idecl g i) in mret (inst u (Env.ind_type d))
  | tNat i _ => mret (tInd i [])
  | tStr n _ _ => mret (tInd n.(sn_string) [])
  | tConstruct i k u =>
    mlet (_, d) := mlift (idecl g i) in
    mlet c := mlift (nth_i (Env.ind_ctors d) k) in
    mret (inst u (Env.cstr_type c))
  | tApp f args => mlet ty := infer g ctx f in apply_type g ty args
  | tLambda n a b => mlet tb := infer g (Env.vass n a :: ctx) b in mret (tProd n a tb)
  | tProd n a b =>
    mlet sa := sort_of g ctx a in
    mlet sb := sort_of g (Env.vass n a :: ctx) b in
    mret (tSort (Sort.sort_of_product sa sb))
  | tLetIn n v a b => mlet tb := infer g (Env.vdef n v a :: ctx) b in mret (subst0 [v] tb)
  | tCast _ _ ty => mret ty
  | tFix ds i | tCoFix ds i => mlet d := mlift (nth_i ds i) in mret (dtype d)
  | tProj p c =>
    mlet ty := infer g ctx c in
    mlet ty := whnf g (unfold_local_definitions ctx 0 ty) in
    let '(h, args) := deapp ty in
    match h with
    | tInd i u =>
      if negb (eq_inductive i (proj_ind p)) then mdecline "projection type mismatch" else
      mlet (m, d) := mlift (idecl g i) in
      mlet c0 := mlift (hd_i (Env.ind_ctors d)) in
      let fields := List.rev (Env.cstr_args c0) in
      let k := proj_arg p in
      let prev := list_init k (fun j =>
        tProj {| proj_ind := proj_ind p; proj_npars := proj_npars p; proj_arg := j |} c) in
      (* right to left: the field, then the parameters *)
      mlet field := mlift (nth_i fields k) in
      mlet pars := mlift (take (Env.ind_npars m) args) in
      mret (subst0 (List.rev prev ++ List.rev pars)%list (inst u (decl_type field)))
    | _ => mdecline "cannot infer projection scrutinee"
    end
  | tCase ci p c _ =>
    mlet ty := infer g ctx c in
    mlet ty := whnf g ty in
    let '(_, args) := deapp ty in
    mlet xs := mlift (drop (ci_npar ci) args) in
    mret (subst0 (c :: List.rev xs) (preturn p))
  | _ => mdecline "cannot infer unsupported Template syntax"
  end.

(** *** Relevance annotation and projections *)

(** A syntactic product spine ending in a sort has the same sort family
    after lifting, substituting its arguments, or instantiating universes. *)
Fixpoint signature_sprop (arity : nat) (ty : term) : option bool :=
  match arity, ty with
  | 0, tSort s => Some (Sort.is_sprop s)
  | S arity, tProd _ _ body => signature_sprop arity body
  | _, _ => None
  end.

(** Relevance only needs the [SProp] test. Try to answer from the syntax
    and reference signatures before materializing an inferred type. Check
    product domains as well, so they can still report inference errors. *)
Fixpoint infer_sprop (g : genv) (ctx : Env.context) (arity : nat) (t : term) : option bool :=
  match t with
  | tApp f args => infer_sprop g ctx (List.length args + arity) f
  | tProd n a b =>
    match arity with
    | 0 =>
      match infer_sprop g ctx 0 a with
      | Some _ => infer_sprop g (Env.vass n a :: ctx) 0 b
      | None => None
      end
    | S _ => None
    end
  | tSort _ => match arity with 0 => Some false | S _ => None end
  | tRel n =>
    match nth_error ctx n with
    | Some d => signature_sprop arity (decl_type d)
    | None => None
    end
  | tConst k _ =>
    match KernameMap.find k g with
    | Some (Env.ConstantDecl d) => signature_sprop arity (Env.cst_type d)
    | _ => None
    end
  | tInd i _ =>
    match idecl g i with
    | IOk (_, d) => signature_sprop arity (Env.ind_type d)
    | _ => None
    end
  | tConstruct i k _ =>
    match idecl g i with
    | IOk (_, d) =>
      match nth_error (Env.ind_ctors d) k with
      | Some c => signature_sprop arity (Env.cstr_type c)
      | None => None
      end
    | _ => None
    end
  | tCast _ _ ty => signature_sprop arity ty
  | _ => None
  end.

Definition is_sprop_of (g : genv) (ctx : Env.context) (a : term) : M bool :=
  match infer_sprop g ctx 0 a with
  | Some b => mret b
  | None => mlet s := sort_of g ctx a in mret (Sort.is_sprop s)
  end.

Definition relevance_of_sprop (b : bool) : relevance :=
  if b then Irrelevant else Relevant.

Definition annotate_name (g : genv) (ctx : Env.context) (n : aname) (a : term) : M aname :=
  mlet b := is_sprop_of g ctx a in mret (with_relevance n (relevance_of_sprop b)).

(** The context of [ds] (outermost first) under [ctx], with the
    parameters [pars] substituted, and the substituted declarations. *)
Definition telescope (ctx : Env.context) (pars : list term) (ds : Env.context) : Env.context * Env.context :=
  fold_left (fun '(ctx, acc) d =>
    let a := subst (List.rev pars) (List.length acc) (decl_type d) in
    let d := {| decl_name := decl_name d; decl_body := decl_body d; decl_type := a |} in
    (d :: ctx, (acc ++ [d])%list)) ds (ctx, []).

Definition inst_decl (u : Instance.t) (d : Env.context_decl) : Env.context_decl :=
  {| decl_name := decl_name d; decl_body := decl_body d; decl_type := inst u (decl_type d) |}.

Definition projection_prefix : string := "projection:".

Fixpoint last_colon (s : string) (i : nat) (best : option nat) : option nat :=
  match s with
  | String.EmptyString => best
  | String.String b s => last_colon s (S i) (if Byte.eqb b ":"%byte then Some i else best)
  end.

Definition digit_value (b : Byte.byte) : option N :=
  let n := Byte.to_N b in if (48 <=? n)%N && (n <=? 57)%N then Some (n - 48)%N else None.

Fixpoint parse_digits (s : string) (acc : N) : option N :=
  match s with
  | String.EmptyString => Some acc
  | String.String b s => match digit_value b with Some d => parse_digits s (acc * 10 + d)%N | None => None end
  end.

(** A nonempty sequence of decimal digits ([int_of_string] on the
    strings the translation produces). *)
Definition parse_decimal (s : string) : option N :=
  match s with String.EmptyString => None | _ => parse_digits s 0%N end.

(** [noccur_between]'s negation, as upstream's [occurs]. *)
Definition occurs (j l : nat) (a : term) : bool := negb (noccur_between (l - 1 - j) 1 a).

(** Terms on which annotation is the identity: applications of atoms to
    such terms.  They contain no binder, projection, case or free variable,
    so there is no relevance to compute and nothing to rewrite, and
    [step_annotate] and [amemo] return them without a traversal. *)
Fixpoint annotation_fixed (t : term) : bool :=
  match t with
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _ => true
  | tApp f xs =>
    match f with
    | tApp _ _ => false
    | _ =>
      match xs with
      | [] => false
      | _ => annotation_fixed f && forallb annotation_fixed xs
      end
    end
  | _ => false
  end.

Definition step_annotate (g : genv) (ctx : Env.context) (t : term) : M term :=
  if annotation_fixed t then mret t else
  match t with
  | tProd n a b =>
    mlet a := annotate g ctx a in
    mlet n := annotate_name g ctx n a in
    mlet b := annotate g (Env.vass n a :: ctx) b in
    mret (tProd n a b)
  | tLambda n a b =>
    mlet a := annotate g ctx a in
    mlet n := annotate_name g ctx n a in
    mlet b := annotate g (Env.vass n a :: ctx) b in
    mret (tLambda n a b)
  | tLetIn n v a b =>
    mlet a := annotate g ctx a in
    mlet n := annotate_name g ctx n a in
    mlet v := annotate g ctx v in
    mlet b := annotate g (Env.vdef n v a :: ctx) b in
    mret (tLetIn n v a b)
  | tApp (tVar encoded) (c :: rest) =>
    (* a projection, applied to [rest] when Lean applies it further *)
    if negb (String.prefix projection_prefix encoded) then mdecline "unsupported free variable" else
    match last_colon encoded 0 None with
    | None => mdecline "String.rindex"
    | Some split =>
      if Nat.ltb split 11 then mdecline "String.sub" else
      let name := String.substring 11 (split - 11) encoded in
      match parse_decimal (String.substring (S split) (String.length encoded - split - 1) encoded) with
      | None => mdecline "int_of_string"
      | Some k =>
        mlet c := annotate g ctx c in
        mlet ty := infer g ctx c in
        mlet ty := whnf g (unfold_local_definitions ctx 0 ty) in
        match fst (deapp ty) with
        | tInd i _ =>
          let actual := snd (inductive_mind i) in
          if negb (String.prefix (name ^ "@") actual) then mreject "projection structure name mismatch"
          else
            (* right to left: the further arguments, then the projection *)
            mlet rest := mmap (annotate g ctx) rest in
            mlet p := project g ctx (N.to_nat k) c in
            mret (app p rest)
        | _ => mreject "projection scrutinee is not an inductive"
        end
      end
    end
  | tApp f xs =>
    (* right to left: the arguments, then the head *)
    mlet xs := mmap (annotate g ctx) xs in
    mlet f := annotate g ctx f in
    mret (app f xs)
  | tProj p c => mlet c := annotate g ctx c in mret (tProj p c)
  | tCase ci p c bs =>
    mlet c := annotate g ctx c in
    mlet ty := infer g ctx c in
    mlet ty := whnf g ty in
    let '(h, args) := deapp ty in
    match h with
    | tInd i u =>
      if negb (eq_inductive i (ci_ind ci)) then mdecline "case inductive mismatch" else
      mlet (m, d) := mlift (idecl g i) in
      mlet pars := mlift (take (Env.ind_npars m) args) in
      let idx := map (inst_decl u) (List.rev (Env.ind_indices d)) in
      let '(pctx, ids) := telescope ctx pars idx in
      let ni := List.length ids in
      let selfty := app (tInd i u) (map (lift0 ni) pars ++ vars ni ni)%list in
      let self := Env.vass (with_relevance (binder []) (Env.ind_relevance d)) selfty in
      mlet preturn := annotate g (self :: pctx) (preturn p) in
      let p := {| puinst := puinst p; pparams := pars; pcontext := pcontext p; preturn := preturn;
                  pinvert := pinvert p |} in
      mlet bs := mmap2 (fun cd b =>
        let ds := map (inst_decl u) (List.rev (Env.cstr_args cd)) in
        let '(bctx, _) := telescope ctx pars ds in
        mlet body := annotate g bctx (bbody b) in
        mret {| bcontext := bcontext b; bbody := body |}) (Env.ind_ctors d) bs in
      mlet result := infer g ctx (tCase ci p c bs) in
      mlet s := sort_of g ctx result in
      mret (tCase {| ci_ind := ci_ind ci; ci_npar := ci_npar ci; ci_relevance := relevance_of_sort s |} p c bs)
    | _ => mdecline "case scrutinee is not inductive"
    end
  | tFix ds i =>
    mlet ds := mmap (fun d =>
      mlet ty := annotate g ctx (dtype d) in
      mlet n := annotate_name g ctx (dname d) ty in
      mret {| dname := n; dtype := ty; dbody := dbody d; rarg := rarg d |}) ds in
    let n := List.length ds in
    let fctx := (List.rev (map (fun d => Env.vass (dname d) (lift0 (n - 1) (dtype d))) ds) ++ ctx)%list in
    mlet ds := mmap (fun d =>
      mlet body := annotate g fctx (dbody d) in
      mret {| dname := dname d; dtype := dtype d; dbody := body; rarg := rarg d |}) ds in
    mret (tFix ds i)
  | _ => mret t
  end.

Definition is_quot_kn (k : kername) : bool :=
  Kername.eqb k (kn quot_name 0) || Kername.eqb k (kn quot_name 1).

Definition step_project (g : genv) (ctx : Env.context) (k : nat) (c : term) : M term :=
  mlet ty := infer g ctx c in
  mlet ty := whnf g (unfold_local_definitions ctx 0 ty) in
  let '(h, args) := deapp ty in
  match h with
  | tConst k _ => if is_quot_kn k then mreject "Quot has no source projection interface" else mreject "projection of a non-inductive"
  | tInd i u =>
    (* a Lean block has one body: an internal invariant check, which
       LeanTranslateRun.step_project_ok needs (do not remove) *)
    if negb (Nat.eqb (inductive_ind i) 0) then mdecline "assert false" else
    mlet (m, d) := mlift (idecl g i) in
    match Env.ind_indices d with
    | _ :: _ => mreject "projection of an indexed inductive"
    | [] =>
      match Env.ind_ctors d with
      | [cd] =>
        let fields := List.rev (Env.cstr_args cd) in
        let nf := List.length fields in
        if Nat.leb nf k then mreject "projection index out of range" else
        mlet field := mlift (nth_i fields k) in
        mlet _ := (if Sort.is_sprop (Env.ind_sort d) then
          if relevance_eqb (binder_relevance (decl_name field)) Relevant then
            mreject "data projection from a proposition"
          else if existsb (fun '(j, fj) =>
              Nat.ltb j k && relevance_eqb (binder_relevance (decl_name fj)) Relevant &&
              existsb (fun '(l, dl) => Nat.ltb j l && occurs j l (decl_type dl))
                (combine (seq 0 nf) fields))
            (combine (seq 0 nf) fields)
          then mreject "proof projection follows a dependent data field"
          else mret tt
          else mret tt) in
        if Nat.ltb k (List.length (Env.ind_projs d)) then
          mret (tProj {| proj_ind := i; proj_npars := Env.ind_npars m; proj_arg := k |} c)
        else
          (* Structures without primitive projections (proof structures
             with a data field) use elimination instead. Only
             earlier fields actually occurring in the result type need to be
             projected. *)
          mlet pars := mlift (take (Env.ind_npars m) args) in
          let selfty := app (tInd i u) pars in
          let selfname := with_relevance (binder []) (Env.ind_relevance d) in
          let selfctx := Env.vass selfname selfty :: ctx in
          let fieldtype := inst u (decl_type field) in
          mlet earlier := mlist_init k (fun j =>
            if occurs j k fieldtype then project g selfctx j (rel 0) else mret (tSort Sort.sSProp)) in
          let preturn := subst0 (List.rev earlier ++ List.rev (map (lift0 1) pars))%list fieldtype in
          let p := {| puinst := u; pparams := pars; pcontext := [selfname]; preturn := preturn;
                      pinvert := Some [] |} in
          let b := {| bcontext := map decl_name (Env.cstr_args cd); bbody := rel (nf - 1 - k) |} in
          let ci := {| ci_ind := i; ci_npar := Env.ind_npars m;
                       ci_relevance := binder_relevance (decl_name field) |} in
          annotate g ctx (tCase ci p c [b])
      | _ => mreject "projection of a non-structure"
      end
    end
  | _ => mdecline "cannot expose projection type"
  end.

(** *** Translation and declarations *)

(** ** Translation once per stamp

    A term skeleton names the subterms of a translated term by the stamps of
    the expressions they translate.  Its children follow [tsub]. *)
Inductive tsk : Type := TkL | TkN (s : positive) (ks : list tsk).

Definition tsub (t : term) : list term :=
  match t with
  | tProd _ a b | tLambda _ a b => [a; b]
  | tLetIn _ v a b => [v; a; b]
  | tApp f xs => f :: xs
  | _ => []
  end.

Definition tk_flat (s : positive) (t : term) : tsk := TkN s (map (fun _ => TkL) (tsub t)).

(** The children of [app f [x]]. *)
Definition tk_app_kids (f : term) (kf kx : tsk) : list tsk :=
  match f with
  | tApp _ ys =>
    match kf with
    | TkN _ (kg :: kys) => kg :: kys ++ [kx]
    | _ => TkL :: map (fun _ => TkL) ys ++ [kx]
    end
  | _ => [kf; kx]
  end.

(** Translations of one root, by stamp. *)
Definition tmemo_table := StampMemo.t (term * tsk).

(** Insert unless present; the stored entry is the result. *)
Definition tm_store (s : positive) (p : term * tsk) (m : tmemo_table) : (term * tsk) * tmemo_table :=
  match StampMemo.find s m with Some q => (q, m) | None => (p, StampMemo.add s p m) end.

Section Translate.
Variable syms : symbols.
(** Sharing skeletons of the constants ([sktable]); empty disables the memo. *)
Variable sks : sktable.

Definition symbol_of (n : lean_name) : ires symbol :=
  match kername_find_shared syms (name_key n)
      (fun _ => KernameMap.find (name_key n) syms) (fun _ => eq_refl) with
  | Some s => IOk s
  | None => IDecline ("unexported dependency " ^ show_name n)
  end.

Definition nat_name : lean_name := [NStr "Nat"].

(** The source Nat reference determines the family. The value remains binary. *)
Definition native_nat_value (ty : term) (value : N) : ires term :=
 match ty with
 | tInd ({| inductive_ind := 0 |} as ind) [] => IOk (tNat ind (NatLit.of_N value))
 | _ => IReject "natural literal does not name a parameter-free Nat family"
 end.


Definition reference_with (policy : universe_policy) (st : istate) (n : lean_name) (us : list Sort.t) : M (term * istate) :=
  mlet s := mlift (symbol_of n) in
  if negb (Nat.eqb (List.length us) (List.length (symbol_univs s))) then
    mreject ("universe arity mismatch for " ^ show_name n) else
  let us := match policy n with None => us | Some bits => specialize_instance bits us end in
  let mask := sort_mask us in
  mlet u := mlift (instance_of us) in
  mlet st := ensure st n mask in
  let t := match s with
    | SymC _ => tConst (kn_shared n mask) u
    | SymR _ _ => tConst (kn_rec_shared n mask) u
    | SymI _ => tInd (ind (kn_shared n mask)) u
    | SymK i k => tConstruct (ind (kn_shared (xi_name i) mask)) k u
    | SymQ _ => tConst (kn_shared n mask) u
    end in
  mret (t, st).

Definition reference := reference_with specialize_all.

Definition step_translate (st : istate) (env : uenv) (e : xexpr) : M (term * istate) :=
  match e with
  | XBVar n => mret (rel (N.to_nat n), st)
  | XSort l => mlet s := mlift (level env l) in mret (tSort s, st)
  | XConst n us => mlet us := mlift (imap (level env) us) in reference st n us
  (* right to left: the argument, then the function *)
  | XApp f x =>
    mlet (x, st) := translate st env x in
    mlet (f, st) := translate st env f in
    mret (app f [x], st)
  | XLam n a b =>
    mlet (b, st) := translate st env b in
    mlet (a, st) := translate st env a in
    mret (tLambda (binder n) a b, st)
  | XPi n a b =>
    mlet (b, st) := translate st env b in
    mlet (a, st) := translate st env a in
    mret (tProd (binder n) a b, st)
  | XLet n a v b =>
    mlet (b, st) := translate st env b in
    mlet (a, st) := translate st env a in
    mlet (v, st) := translate st env v in
    mret (tLetIn (binder n) v a b, st)
  | XProj n k c =>
    mlet (c, st) := translate st env c in
    (* The instance is recovered when annotating projections; source [Proj]
       carries the structure name but no universe instance. *)
    mret (tApp (tVar (projection_prefix ^ render_name n ^ ":" ^ string_of_N k)) [c], st)
  | XNat s =>
    match parse_decimal s with
    | Some k =>
      mlet (ty, st) := reference st nat_name [] in
      mlet value := mlift (native_nat_value ty k) in
      mret (value, st)
    | None => mdecline "natural literal is not decimal"
    end
  | XStr _ => mdecline "string literals are not implemented by the direct importer"
  end.

(** Store the translation [t] of stamp [s], with children skeletons [kids]. *)
Definition tm_ret (s : positive) (t : term) (kids : list tsk) (st : istate) (m : tmemo_table) :
    M (term * tsk * istate * tmemo_table) :=
  let '((t, kt), m) := tm_store s (t, TkN s kids) m in mret (t, kt, st, m).

(** [translate] with a memo on the stamps of [k] (see [tsk]).  The order of
    the recursive calls is [step_translate]'s; a node without stamp, or whose
    skeleton does not match, goes through [translate]. *)
Fixpoint tmemo (st : istate) (env : uenv) (m : tmemo_table) (e : xexpr) (k : xsk) {struct e} :
    M (term * tsk * istate * tmemo_table) :=
  match sk_stamp k with
  | None => mlet (t, st) := translate st env e in mret (t, TkL, st, m)
  | Some s =>
    match StampMemo.find s m with
    | Some (t, kt) => mret (t, kt, st, m)
    | None =>
      let store := tm_ret s in
      match e, k with
      | XApp f x, SkApp _ kf kx =>
        mlet (x, kx, st, m) := tmemo st env m x kx in
        mlet (f, kf, st, m) := tmemo st env m f kf in
        store (app f [x]) (tk_app_kids f kf kx) st m
      | XLam n a b, SkBind _ ka kb =>
        mlet (b, kb, st, m) := tmemo st env m b kb in
        mlet (a, ka, st, m) := tmemo st env m a ka in
        store (tLambda (binder n) a b) [ka; kb] st m
      | XPi n a b, SkBind _ ka kb =>
        mlet (b, kb, st, m) := tmemo st env m b kb in
        mlet (a, ka, st, m) := tmemo st env m a ka in
        store (tProd (binder n) a b) [ka; kb] st m
      | XLet n a v b, SkLet _ ka kv kb =>
        mlet (b, kb, st, m) := tmemo st env m b kb in
        mlet (a, ka, st, m) := tmemo st env m a ka in
        mlet (v, kv, st, m) := tmemo st env m v kv in
        store (tLetIn (binder n) v a b) [kv; ka; kb] st m
      | XProj n i c, SkProj _ kc =>
        mlet (c, kc, st, m) := tmemo st env m c kc in
        store (tApp (tVar (projection_prefix ^ render_name n ^ ":" ^ string_of_N i)) [c]) [TkL; kc] st m
      | _, _ =>
        mlet (t, st) := translate st env e in
        store t (map (fun _ => TkL) (tsub t)) st m
      end
    end
  end.

(** [translate_annotated] through [tmemo]. *)
(** [annotate] once per stamp and context stamp ([amemo]).  A context
    stamp names a context of [am_ctxs]; [amemo] is only called at a stamp
    naming its context ([rwp_amemo]), so the key [(cs, s)] determines both
    the term (the translation of [s]) and the context.  A binder's context
    is interned on the parent context, the stamp of the binder type and the
    annotated name ([am_bind]); a stamp already in use stops the memo. *)
Record amstate := {
  am_next : positive;
  am_ctxs : ParseTable.t Env.context;
  am_memo : ParseTable.t (StampMemo.t term);
  am_intern : ParseTable.t (ParseTable.t (list (aname * positive)))
}.

Definition pt_find2 {A} (i j : positive) (m : ParseTable.t (ParseTable.t A)) : option A :=
  match ParseTable.find i m with Some m' => ParseTable.find j m' | None => None end.

Definition pt_add2 {A} (i j : positive) (x : A) (m : ParseTable.t (ParseTable.t A)) :=
  ParseTable.add i (ParseTable.add j x (match ParseTable.find i m with Some m' => m' | None => ParseTable.empty _ end)) m.

(** The same with a [StampMemo] at the second level: the outer keys are
    small dense context stamps, the inner keys are sparse large stamps. *)
Definition ps_find2 {A} (i j : positive) (m : ParseTable.t (StampMemo.t A)) : option A :=
  match ParseTable.find i m with Some m' => StampMemo.find j m' | None => None end.

Definition ps_add2 {A} (i j : positive) (x : A) (m : ParseTable.t (StampMemo.t A)) :=
  ParseTable.add i (StampMemo.add j x (match ParseTable.find i m with Some m' => m' | None => StampMemo.empty _ end)) m.

Definition am_init (ctx : Env.context) : amstate :=
  {| am_next := 2; am_ctxs := ParseTable.add 1 ctx (ParseTable.empty _);
     am_memo := ParseTable.empty _; am_intern := ParseTable.empty _ |}.

Definition am_find (cs s : positive) (a : amstate) : option term := ps_find2 cs s (am_memo a).

Definition am_ret (cs s : positive) (t : term) (a : amstate) : M (term * amstate) :=
  match am_find cs s a with
  | Some t0 => mret (t0, a)
  | None => mret (t, {| am_next := am_next a; am_ctxs := am_ctxs a;
      am_memo := ps_add2 cs s t (am_memo a); am_intern := am_intern a |})
  end.

(** A fresh context stamp for [ctx]. *)
Definition am_fresh (ctx : Env.context) (a : amstate) : option (positive * amstate) :=
  let c := am_next a in
  match ParseTable.find c (am_ctxs a) with
  | Some _ => None
  | None => Some (c, {| am_next := Pos.succ c; am_ctxs := ParseTable.add c ctx (am_ctxs a);
      am_memo := am_memo a; am_intern := am_intern a |})
  end.

Fixpoint am_lookup (n : aname) (l : list (aname * positive)) : option positive :=
  match l with
  | [] => None
  | (n', c) :: l => if Classes.eq_dec n n' then Some c else am_lookup n l
  end.

(** The context stamp of [vass n a' :: ctx], where [cs] names [ctx] and [a']
    is the annotation of the binder type of skeleton [ka] at [cs]. *)
Definition am_bind (cs : positive) (ka : tsk) (n : aname) (a' : term) (ctx : Env.context) (a : amstate) :
    option (positive * amstate) :=
  let ctx' := Env.vass n a' :: ctx in
  match ka with
  | TkN sa _ =>
    let l := match pt_find2 cs sa (am_intern a) with Some l => l | None => [] end in
    match am_lookup n l with
    | Some c => Some (c, a)
    | None =>
      match am_fresh ctx' a with
      | Some (c, a1) => Some (c, {| am_next := am_next a1; am_ctxs := am_ctxs a1; am_memo := am_memo a1;
          am_intern := pt_add2 cs sa ((n, c) :: l) (am_intern a1) |})
      | None => None
      end
    end
  | TkL => am_fresh ctx' a
  end.

Definition am_list (g : genv) (f : tsk -> positive -> Env.context -> term -> amstate -> M (term * amstate))
    (cs : positive) (ctx : Env.context) :=
  fix go (ks : list tsk) (ts : list term) (a : amstate) {struct ks} : M (list term * amstate) :=
    match ks, ts with
    | k :: ks, t :: ts =>
      mlet (t', a) := f k cs ctx t a in mlet (ts', a) := go ks ts a in mret (t' :: ts', a)
    | _, _ => mlet ts' := mmap (annotate g ctx) ts in mret (ts', a)
    end.

(** Annotate [b] in [ctx'] at the context stamp [o] when there is one. *)
Definition am_body (g : genv) (f : positive -> Env.context -> term -> amstate -> M (term * amstate))
    (o : option (positive * amstate)) (ctx' : Env.context) (b : term) (a : amstate) : M (term * amstate) :=
  match o with
  | Some (c, a) => f c ctx' b a
  | None => mlet b' := annotate g ctx' b in mret (b', a)
  end.

(** [step_annotate], case by case, with the memo. *)
Fixpoint amemo (g : genv) (k : tsk) (cs : positive) (ctx : Env.context) (t : term) (a : amstate) {struct k} :
    M (term * amstate) :=
  match k with
  | TkL => if annotation_fixed t then mret (t, a) else mlet t' := annotate g ctx t in mret (t', a)
  | TkN s ks =>
    match am_find cs s a with
    | Some t' => mret (t', a)
    | None =>
      (* annotation is the identity on an [annotation_fixed] term: no
         traversal, only the memo entry that binder interning relies on *)
      mlet (t', a) := if annotation_fixed t then mret (t, a) else match t, ks with
        | tProd n ta tb, [ka; kb] =>
          mlet (a', a) := amemo g ka cs ctx ta a in
          mlet n := annotate_name g ctx n a' in
          mlet (b', a) := am_body g (amemo g kb) (am_bind cs ka n a' ctx a) (Env.vass n a' :: ctx) tb a in
          mret (tProd n a' b', a)
        | tLambda n ta tb, [ka; kb] =>
          mlet (a', a) := amemo g ka cs ctx ta a in
          mlet n := annotate_name g ctx n a' in
          mlet (b', a) := am_body g (amemo g kb) (am_bind cs ka n a' ctx a) (Env.vass n a' :: ctx) tb a in
          mret (tLambda n a' b', a)
        | tLetIn n v ta tb, [kv; ka; kb] =>
          mlet (a', a) := amemo g ka cs ctx ta a in
          mlet n := annotate_name g ctx n a' in
          mlet (v', a) := amemo g kv cs ctx v a in
          mlet (b', a) := am_body g (amemo g kb) (am_fresh (Env.vdef n v' a' :: ctx) a)
            (Env.vdef n v' a' :: ctx) tb a in
          mret (tLetIn n v' a' b', a)
        (* The active translator may override projection annotation, notably
           for structures that are later members of a mutual block. Memoize
           the result of that step instead of repeating its name check here. *)
        | tApp (tVar _) _, _ => mlet t' := annotate g ctx t in mret (t', a)
        | tApp f xs, kf :: kxs =>
          mlet (xs, a) := am_list g (amemo g) cs ctx kxs xs a in
          mlet (f, a) := amemo g kf cs ctx f a in
          mret (app f xs, a)
        | _, _ => mlet t' := annotate g ctx t in mret (t', a)
        end in
      am_ret cs s t' a
    end
  end.


Definition translate_annotated_sk (st : istate) (env : uenv) (e : xexpr) (k : xsk) : M (term * istate) :=
  mlet (t, kt, st, _) := tmemo st env (StampMemo.empty _) e k in
  mlet (t, _) := amemo (st_globals st) kt 1 [] t (am_init []) in
  mret (t, st).

Definition translate_annotated (st : istate) (env : uenv) (e : xexpr) : M (term * istate) :=
  mlet (t, st) := translate st env e in
  mlet t := annotate (st_globals st) [] t in
  mret (t, st).

Definition build_constant (st : istate) (env : uenv) (uctx : universes_decl) (mask : N) (n : lean_name)
    (c : xconst) : M istate :=
  let k := match kername_find_shared sks (name_key (xc_name c))
      (fun _ => KernameMap.find (name_key (xc_name c)) sks) (fun _ => eq_refl) with
    | Some k => k | None => csk_none end in
  mlet (ty, st) := translate_annotated_sk st env (xc_type c) (csk_type k) in
  mlet _ := (if xc_theorem c then
    mlet is_prop := is_sprop_of (st_globals st) [] ty in
    if is_prop then mret tt
    else mreject ("theorem " ^ show_name (xc_name c) ^ " does not prove a proposition")
    else mret tt) in
  mlet (body, st) := (match xc_body c with
    | Some e => mlet (b, st) := translate_annotated_sk st env e (csk_body k) in mret (Some b, st)
    | None => mret (None, st)
    end) in
  mlet is_prop := is_sprop_of (st_globals st) [] ty in
  mret (push st (kn n mask) (Env.ConstantDecl {| Env.cst_type := ty; Env.cst_body := body;
    Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sprop is_prop; Env.cst_quot := None;
    Env.cst_height := if xc_irreducible c then 0 else
      match xc_hints c with HOpaque => 0 | HAbbrev => 1 | HRegular h => S (N.to_nat h) end;
    Env.cst_abbrev := match xc_hints c with HAbbrev => true | _ => false end;
    Env.cst_opaque := xc_theorem c || xc_opaque c  |})).

(** Lean may give a constructor's parameters different binder names, and
    types only definitionally equal to the inductive arity's (an [id Type]
    for a [Type]). Template readback uses one shared parameter context, so
    the constructor takes the arity's binders; [build_ctor] declares a
    certificate when the types differ. *)
Fixpoint rename (ps : Env.context) (t : term) : ires term :=
  match ps, t with
  | [], t => IOk t
  | p :: ps, tProd _ _ b => ilet b := rename ps b in IOk (tProd (decl_name p) (decl_type p) b)
  | _, _ => IDecline "constructor parameter telescope mismatch"
  end.

(** Syntactic equality of two terms, through the printer, which is
    injective on the terms of the format ([parse_print_term_file]); a term
    outside the format is unequal to everything, which only adds a
    certificate. *)
Definition same_term (a b : term) : bool :=
  match print_term_file_checked a, print_term_file_checked b with
  | Some s, Some s' => String.eqb s s'
  | _, _ => false
  end.

(** The certificate for the parameters [cparams] of a constructor, whose
    types differ from the arity's [params]: [fun (ps : cparams) => p_n] at
    [forall (ps : params), P_n], which the checker accepts only when the
    binder domains are convertible. *)
Definition ctor_params_name (n : lean_name) (mask : N) : kername :=
  (MPfile ["LeanDirectCtorParams"], snd (kn n mask)).

Definition is_irrelevant (d : Env.context_decl) : bool := relevance_eqb (binder_relevance (decl_name d)) Irrelevant.
Definition is_relevant (d : Env.context_decl) : bool := relevance_eqb (binder_relevance (decl_name d)) Relevant.

Definition build_ctor (env : uenv) (uctx : universes_decl) (mask : N) (k : kername) (nparams : nat)
    (params : Env.context) (st : istate) (c : xctor) : M (Env.constructor_body * istate) :=
  mlet (cty, st) := translate_annotated st env (xk_type c) in
  let cparams := firstn nparams (fst (products cty)) in
  if negb (Nat.eqb (List.length cparams) nparams) then mreject "constructor parameter telescope mismatch" else
  mlet st := (if existsb (fun '(p, c) => negb (same_term (decl_type p) (decl_type c))) (combine params cparams)
    then
      mlet last := mlift (nth_i params (nparams - 1)) in
      mlet claimed := annotate (st_globals st) [] (prods params (lift0 1 (decl_type last))) in
      mlet body := annotate (st_globals st) []
        (lambdas (map (fun '(p, c) => Env.vass (decl_name p) (decl_type c)) (combine params cparams)) (rel 0)) in
      mlet s := sort_of (st_globals st) [] claimed in
      mret (push st (ctor_params_name (xk_name c) mask) (Env.ConstantDecl {| Env.cst_type := claimed;
        Env.cst_body := Some body; Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false; Env.cst_opaque := false  |}))
    else mret st) in
  mlet cty := mlift (rename params cty) in
  let '(cds, result) := products cty in
  mlet fields := mlift (drop nparams cds) in
  if negb (Nat.eqb (List.length fields) (xk_nfields c)) then mreject "constructor field count mismatch" else
  let '(h, args) := deapp result in
  mlet _ := (match h with
    | tInd j _ => if eq_inductive j (ind k) then mret tt else mreject "constructor result is not its inductive"
    | _ => mreject "constructor result is not its inductive"
    end) in
  mlet indices := mlift (drop nparams args) in
  mret ({| Env.cstr_name := show_name (xk_name c); Env.cstr_args := List.rev fields;
           Env.cstr_indices := indices; Env.cstr_type := cty; Env.cstr_arity := xk_nfields c |}, st).

(** A Lean inductive can end in an abbreviation for an indexed
    predicate. Expose only the heads on the arity spine, bounded by the
    declared binder count. The caller still checks the count and sort. *)
Fixpoint expose_inductive_arity (g : genv) (remaining : nat) (ty : term) : M term :=
  mlet head := (match ty with
                | tProd _ _ _ | tSort _ => mret ty
                | _ => whnf g ty
                end) in
  match remaining, head with
  | S k, tProd n a b =>
      mlet body := expose_inductive_arity g k b in
      mret (tProd n a body)
  | _, _ => mret head
  end.

(** Keep the original arity in a checked identity. The kernel checks the
    original domain, the exposed domain, and their convertibility even
    when head reduction discarded an argument. *)
Definition arity_certificate (st : istate) (uctx : universes_decl) (mask : N)
    (i : xind) (original exposed : term) : M istate :=
  let key := (MPfile ["LeanDirectInductiveArity"], snd (kn (xi_name i) mask)) in
  let g := st_globals st in
  mlet claimed := annotate g [] (tProd (binder []) exposed (lift0 1 exposed)) in
  mlet body := annotate g [] (tLambda (binder []) original (rel 0)) in
  mlet s := sort_of g [] claimed in
  mret (push st key (Env.ConstantDecl {| Env.cst_type := claimed;
    Env.cst_body := Some body; Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s;
    Env.cst_quot := None; Env.cst_height := definition_height st (Some body);
    Env.cst_abbrev := false; Env.cst_opaque := false |})).

Definition build_inductive_with (expand : bool) (st : istate) (env : uenv)
    (uctx : universes_decl) (mask : N) (i : xind) : M istate :=
  mlet (original, st) := translate_annotated st env (xi_type i) in
  let expected := xi_nparams i + xi_nindices i in
  let short := if expand then Nat.ltb (List.length (fst (products original))) expected else false in
  mlet ty := (if short then expose_inductive_arity (st_globals st) expected original
              else mret original) in
  let '(ds, result) := products ty in
  if negb (Nat.eqb (List.length ds) (xi_nparams i + xi_nindices i)) then
    mreject "inductive telescope length mismatch" else
  mlet s := (match result with tSort s => mret s | _ => mreject "inductive arity does not end in a sort" end) in
  mlet st := (if short then arity_certificate st uctx mask i original ty else mret st) in
  mlet params := mlift (take (xi_nparams i) ds) in
  mlet indices := mlift (drop (xi_nparams i) ds) in
  let body := {| Env.ind_name := show_name (xi_name i); Env.ind_indices := List.rev indices;
    Env.ind_sort := s; Env.ind_type := ty; Env.ind_kelim := IntoSProp; Env.ind_ctors := [];
    Env.ind_projs := []; Env.ind_relevance := relevance_of_sort s |} in
  let m := {| Env.ind_finite := if xi_recursive i then Finite else BiFinite;
    Env.ind_npars := xi_nparams i; Env.ind_npars_rec := xi_nparams i; Env.ind_params := List.rev params; Env.ind_bodies := [body];
    Env.ind_universes := uctx; Env.ind_variance := None |} in
  let k := kn (xi_name i) mask in
  let st := add_global st k (Env.InductiveDecl m) in
  mlet (ctors, st) := smap (build_ctor env uctx mask k (xi_nparams i) params) st (xi_ctors i) in
  let covered cd :=
    forallb (fun '(j, d) => is_irrelevant d || existsb (is_rel j) (Env.cstr_indices cd))
      (combine (seq 0 (List.length (Env.cstr_args cd))) (Env.cstr_args cd)) in
  let kelim := if negb (Sort.is_sprop s) || (Nat.leb (List.length ctors) 1 && forallb covered ctors)
    then IntoAny else IntoSProp in
  let projs := match ctors with
    | [c] =>
      if (match indices with [] => true | _ => false end) && negb (xi_recursive i) &&
         (negb (Sort.is_sprop s) || forallb is_irrelevant (Env.cstr_args c)) then
        mapi (fun j d => {| Env.proj_name := match binder_name (decl_name d) with
            | nNamed n => n | _ => "field" ^ string_of_nat j end;
            Env.proj_relevance := binder_relevance (decl_name d);
            (* under the parameters and the record, earlier fields as its projections *)
            Env.proj_type := subst0 (List.rev (list_init j (fun l =>
              tProj {| proj_ind := ind k; proj_npars := xi_nparams i; proj_arg := l |} (rel 0))))
              (lift 1 j (decl_type d)) |})
          (List.rev (Env.cstr_args c))
      else []
    | _ => []
    end in
  let body := {| Env.ind_name := Env.ind_name body; Env.ind_indices := Env.ind_indices body;
    Env.ind_sort := Env.ind_sort body; Env.ind_type := Env.ind_type body; Env.ind_kelim := kelim;
    Env.ind_ctors := ctors; Env.ind_projs := projs; Env.ind_relevance := Env.ind_relevance body |} in
  let st := push st k (Env.InductiveDecl {| Env.ind_finite := Env.ind_finite m; Env.ind_npars := Env.ind_npars m; Env.ind_npars_rec := Env.ind_npars_rec m;
    Env.ind_params := Env.ind_params m; Env.ind_bodies := [body]; Env.ind_universes := Env.ind_universes m;
    Env.ind_variance := Env.ind_variance m |}) in
  mret (fold_left (fun st c => set_done st (completed_name_add (kn (xk_name c) mask) (st_done st))) (xi_ctors i) st).

(** The ordinary read-back path requires the syntactic telescope. *)
Definition build_inductive := build_inductive_with false.

(** [abstract]: the recursive references to the recursor [k] at its own
    instance [own] become variables; a reference at another instance is
    a refusal ([bad_self_reference] finds one, in the subterms
    [abstract] visits). *)
Fixpoint bad_self_reference (k : kername) (own : Instance.t) (t : term) : bool :=
  match t with
  | tConst k' u => Kername.eqb k' k && negb (Instance.eqb u own)
  | tProd _ a b | tLambda _ a b => bad_self_reference k own a || bad_self_reference k own b
  | tLetIn _ v a b => bad_self_reference k own v || bad_self_reference k own a || bad_self_reference k own b
  | tApp f xs => bad_self_reference k own f || existsb (bad_self_reference k own) xs
  | tCase _ p c bs =>
    existsb (bad_self_reference k own) (pparams p) || bad_self_reference k own (preturn p)
    || bad_self_reference k own c || existsb (fun b => bad_self_reference k own (bbody b)) bs
  | tProj _ c => bad_self_reference k own c
  | _ => false
  end.

Fixpoint abstract_self (k : kername) (depth : nat) (t : term) : term :=
  match t with
  | tConst k' u => if Kername.eqb k' k then rel depth else t
  | tProd n a b => tProd n (abstract_self k depth a) (abstract_self k (S depth) b)
  | tLambda n a b => tLambda n (abstract_self k depth a) (abstract_self k (S depth) b)
  | tLetIn n v a b => tLetIn n (abstract_self k depth v) (abstract_self k depth a) (abstract_self k (S depth) b)
  | tApp f xs => app (abstract_self k depth f) (map (abstract_self k depth) xs)
  | tCase ci p c bs =>
    tCase ci {| puinst := puinst p; pparams := map (abstract_self k depth) (pparams p);
                pcontext := pcontext p; preturn := abstract_self k (depth + List.length (pcontext p)) (preturn p);
                pinvert := pinvert p |}
      (abstract_self k depth c)
      (map (fun b => {| bcontext := bcontext b; bbody := abstract_self k (depth + List.length (bcontext b)) (bbody b) |}) bs)
  | tProj p c => tProj p (abstract_self k depth c)
  | t => t
  end.

(** Are the indices [idx] a permutation of the [nf] fields? *)
Definition indices_permute_fields (idx : list term) (nf : nat) : bool :=
  Nat.eqb (List.length idx) nf &&
  forallb (fun j => existsb (is_rel j) idx) (seq 0 nf).

Fixpoint find_rel (target : nat) (indices : list term) (ts : list term) (k : nat) : ires (option term) :=
  match ts with
  | [] => IOk None
  | t :: ts =>
    if is_rel target t then ilet x := nth_i indices k in IOk (Some x) else find_rel target indices ts (S k)
  end.

Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: l => option_map (cons x) (all_some l)
  | None :: _ => None
  end.

(** The body of a recursor before its relevances are annotated
    ([build_recursor]): one of three forms (the eta-record, the indexed
    singleton, the elimination of the major premise) under the
    abstractions over the products [ds] of its type [ty], under a fixpoint
    for a recursive inductive. *)
Definition recursor_eta_record (d : Env.one_inductive_body) : bool :=
  match Env.ind_ctors d, Env.ind_indices d with
  | [cd], [] => Nat.eqb (List.length (Env.ind_projs d)) (List.length (Env.cstr_args cd))
  | _, _ => false
  end.

Definition rec_body (env : uenv) (i : xind) (r : xrec) (k : kername) (ii : inductive)
    (m : Env.mutual_inductive_body) (d : Env.one_inductive_body) (ty : term) (ds : Env.context)
    (total prefix ni : nat) (p : predicate term) (branches : list (branch term)) : ires term :=
  let eta := recursor_eta_record d in
  ilet indexed_fields := (match Env.ind_ctors d, branches with
    | [cd], [_] =>
      let nf := List.length (Env.cstr_args cd) in
      if Sort.is_sprop (Env.ind_sort d) && forallb is_relevant (Env.cstr_args cd) &&
         indices_permute_fields (Env.cstr_indices cd) nf then
        let indices := list_init ni (fun j => rel (total - 1 - prefix - j)) in
        ilet fields := imap (fun j => find_rel (nf - 1 - j) indices (Env.cstr_indices cd) 0) (seq 0 nf) in
        IOk (all_some fields)
      else IOk None
    | _, _ => IOk None
    end) in
  ilet body := (if eta then
      ilet cd := hd_i (Env.ind_ctors d) in
      let nf := List.length (Env.cstr_args cd) in
      let projections := list_init nf (fun j =>
        tProj {| proj_ind := ii; proj_npars := Env.ind_npars m; proj_arg := j |} (rel 0)) in
      ilet b := hd_i branches in
      IOk (lambdas ds (subst0 (List.rev projections) (bbody b)))
    else match indexed_fields with
    | Some fields =>
      (* When all fields of an indexed proposition are already supplied by
         its indices, the branch can be instantiated from those indices. The
         checker verifies its type, including equality of the constructor's
         computed indices and the actual indices and proof irrelevance. *)
      ilet b := hd_i branches in
      IOk (lambdas ds (subst0 (List.rev fields) (bbody b)))
    | None =>
      IOk (lambdas ds (tCase {| ci_ind := ii; ci_npar := Env.ind_npars m; ci_relevance := Relevant |}
        p (rel 0) branches))
    end) in
  (* Abstract only recursive references at the recursor's own instance. *)
  ilet own := instance_of (map snd env) in
  if xi_recursive i then
    let body := lift0 1 body in
    if bad_self_reference k own body then IDecline "universe-changing recursive recursor call" else
    IOk (tFix [{| dname := binder (xrec_name r); dtype := ty; dbody := abstract_self k 0 body;
                  rarg := total - 1 |}] 0)
  else IOk body.

Definition build_recursor_with (policy : universe_policy)
    (apply_rule : term -> list term -> term) (st : istate) (env : uenv) (uctx : universes_decl) (mask : N) (i : xind) (r : xrec) :
    M istate :=
  if negb (Nat.eqb (xrec_nmotives r) 1) || negb (Nat.eqb (xrec_nparams r) (xi_nparams i))
     || negb (Nat.eqb (xrec_nindices r) (xi_nindices i))
     || negb (Nat.eqb (xrec_nminors r) (List.length (xi_ctors i)))
     || negb (Nat.eqb (List.length (xrec_rules r)) (List.length (xi_ctors i)))
  then mreject ("inconsistent recursor metadata for " ^ show_name (xrec_name r)) else
  mlet ius := mlift (imap (fun n => match uassoc n env with Some u => IOk u
    | None => IDecline "missing recursor inductive universe" end) (xi_univs i)) in
  mlet (it, st) := reference_with policy st (xi_name i) ius in
  mlet (ii, iu) := (match it with tInd j u => mret (j, u) | _ => mdecline "assert false" end) in
  mlet (m, d) := mlift (idecl (st_globals st) ii) in
  mlet (ty, st) := translate_annotated st env (xrec_type r) in
  let '(ds, _) := products ty in
  let total := List.length ds in
  let prefix := xrec_nparams r + 1 + xrec_nminors r in
  if negb (Nat.eqb total (prefix + xrec_nindices r + 1)) then mdecline "recursor telescope length mismatch" else
  let k := kn_rec (xrec_name r) mask in
  mlet s := sort_of (st_globals st) [] ty in
  let st := add_global st k (Env.ConstantDecl {| Env.cst_type := ty; Env.cst_body := None;
    Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := 0; Env.cst_abbrev := false; Env.cst_opaque := false  |}) in
  let pars := vars (xrec_nparams r) total in
  let motive := rel (total - 1 - xrec_nparams r) in
  let ni := xrec_nindices r in
  let p := {| puinst := iu; pparams := pars;
    pcontext := with_relevance (binder []) (Env.ind_relevance d) :: map decl_name (Env.ind_indices d);
    preturn := app (lift0 (ni + 1) motive) (vars ni (ni + 1) ++ [rel 0])%list;
    pinvert := Some (vars ni (ni + 1)) |} in
  mlet (branches, st) := smap2 (fun st c cd =>
    mlet q := (match filter (fun q => name_eqb (xru_ctor q) (xk_name c)) (xrec_rules r) with
      | [q] => mret q
      | _ => mdecline ("missing/duplicate recursor rule for " ^ show_name (xk_name c))
      end) in
    if negb (Nat.eqb (xru_nfields q) (xk_nfields c)) then mdecline "recursor rule field count mismatch" else
    let nf := xk_nfields c in
    mlet (rhs, st) := translate st env (xru_rhs q) in
    mret ({| bcontext := map decl_name (Env.cstr_args cd);
             bbody := apply_rule rhs (map (lift0 nf) (vars prefix total) ++ vars nf nf)%list |}, st))
    st (xi_ctors i) (Env.ind_ctors d) in
  mlet body := mlift (rec_body env i r k ii m d ty ds total prefix ni p branches) in
  mlet body := annotate (st_globals st) [] body in
  mlet s := sort_of (st_globals st) [] ty in
  mret (push st k (Env.ConstantDecl {| Env.cst_type := ty; Env.cst_body := Some body;
    Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false; Env.cst_opaque := false  |})).

(** The relevance of a primitive: the result of [Quot.ind] is a proposition. *)
Definition build_recursor := build_recursor_with specialize_all app.

Definition quot_prim_relevance (k : quot_kind) : relevance :=
  match k with QInd => Irrelevant | _ => Relevant end.

(** The declarations a quotient at mask [m] refers to, as [reference]
    arguments: the kernel asks for [Quot], [Quot.mk] and [Eq] before the
    primitives that mention them ([quot_names_kinds]), the definitions at
    the other masks mention [Quot], [Quot.mk], [Quot.ind] and [Eq] at the
    universes of their bodies ([quot_sprop_def]). *)
Definition quot_references (k : quot_kind) (mask : N) : list (lean_name * list Sort.t) :=
  let ty := Sort.sType lv0 in
  let pr := Sort.sSProp in
  match k, mask with
  | QType, 0%N => []
  | QCtor, 0%N => [(quot_name, [ty])]
  | QLift, 0%N => [(quot_name, [ty]); (quot_mk_name, [ty]); (eq_name, [ty])]
  | QInd, 0%N => [(quot_name, [ty]); (quot_mk_name, [ty])]
  | QType, _ => []
  | QCtor, _ => [(quot_name, [pr])]
  | QLift, 1%N => [(quot_name, [pr]); (eq_name, [ty])]
  | QLift, 2%N => [(quot_name, [ty]); (quot_ind_name, [ty]); (eq_name, [pr])]
  | QLift, _ => [(quot_name, [pr]); (eq_name, [pr])]
  | QInd, _ => [(quot_name, [pr]); (quot_mk_name, [pr])]
  end.

Fixpoint reference_all (st : istate) (rs : list (lean_name * list Sort.t)) : M istate :=
  match rs with
  | [] => mret st
  | (n, us) :: rs => mlet (_, st) := reference st n us in reference_all st rs
  end.

(** A quotient primitive ([LeanQuotient]).  At mask 0 the kernel's
    primitive: no body, [cst_quot], the schema type [quot_prim_type],
    universes without constraints.  At the other masks a definition
    ([quot_sprop_def]).  Either way a certificate constant in the namespace
    [LeanDirectQuotSignatures], whose body is the declared constant and
    whose type is the exported type, makes the checker compare the fixed
    type with the exported one. *)
(** Detect the result universe in the exported type of Quot itself.
    Its signature certificate still checks the exact claimed type. *)
Definition quotient_in_type :=
  match symbol_of quot_name with
  | IOk (SymQ q) =>
      match xq_type q with
      | XPi _ _ (XPi _ _ (XSort (LvMax _ _))) => true
      | _ => false
      end
  | _ => false
  end.

Definition quotient_dependencies kind mask :=
  let refs := quot_references kind mask in
  if quotient_in_type && N.testbit mask 0 then
    match kind with
    | QType => (proof_box_name, []) :: refs
    | QLift | QInd => (proof_box_down_name, []) :: refs
    | _ => refs
    end
  else refs.

Definition build_quotient (st : istate) (env : uenv) (uctx : universes_decl) (mask : N) (q : xquot) :
    M istate :=
  let k := kn (xq_name q) mask in
  let kind := xq_kind q in
  mlet st := reference_all st (quotient_dependencies kind mask) in
  mlet own := mlift (instance_of (map snd env)) in
  let canonical := tConst k own in
  mlet (uctx, st) := (if N.eqb mask 0 then
    let uctx := plain_universes uctx in
    mret (uctx, push st k (Env.ConstantDecl {| Env.cst_type := quot_prim_type kind; Env.cst_body := None;
      Env.cst_universes := uctx; Env.cst_relevance := quot_prim_relevance kind;
      Env.cst_quot := Some (env_quot_kind kind) ; Env.cst_height := 0; Env.cst_abbrev := false; Env.cst_opaque := false  |}))
  else
    mlet (ty, body) := mlift (match quot_masked_def quotient_in_type kind mask with
      | Some d => IOk d | None => IDecline "quotient at an unexpected mask" end) in
    mlet ty := annotate (st_globals st) [] ty in
    mlet body := annotate (st_globals st) [] body in
    mlet s := sort_of (st_globals st) [] ty in
    mret (uctx, push st k (Env.ConstantDecl {| Env.cst_type := ty; Env.cst_body := Some body;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false; Env.cst_opaque := false  |}))) in
  (* The input cannot replace a fixed primitive's signature by an arbitrary
     well-formed type. The checker checks the canonical primitive at the
     exported type, in a namespace inaccessible to source constants. *)
  mlet (claimed, st) := translate_annotated st env (xq_type q) in
  let certificate := (MPfile ["LeanDirectQuotSignatures"], snd k) in
  mlet s := sort_of (st_globals st) [] claimed in
  mret (push st certificate (Env.ConstantDecl {| Env.cst_type := claimed; Env.cst_body := Some canonical;
    Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := definition_height st (Some canonical); Env.cst_abbrev := false; Env.cst_opaque := false  |})).

Definition step_ensure_using (expand : bool) (policy : universe_policy)
    (apply_rule : term -> list term -> term) (st : istate) (n : lean_name) (mask : N) : M istate :=
  let key := kn_shared n mask in
  if completed_name_mem key (st_done st) then mret st else
  mlet s := mlift (symbol_of n) in
  match s with
  | SymK i _ => ensure st (xi_name i) mask
  | _ =>
    if KernameSet.mem key (st_busy st) then
      (* The arity of an inductive and the type of a recursor are installed
         before their constructor/rule bodies are translated.  [key] keys
         the bookkeeping of [n] at [mask]; the declaration of a recursor is
         named [kn_rec n mask]. *)
      let declared := match s with SymR _ _ => kn_rec_shared n mask | _ => key end in
      if KernameMap.mem declared (st_globals st) then mret st else mreject ("cyclic dependency " ^ show_name n)
    else
      let st := set_busy st (KernameSet.add key (st_busy st)) in
      mlet (env, uctx) := mlift (universe_context_with (policy n) (symbol_univs s) mask) in
      (* [Eq] at mask 0 is the kernel's [Eq] of the quotient schema
         ([quot_eq_shape]): no constraints. *)
      let uctx := if name_eqb n eq_name && N.eqb mask 0 then plain_universes uctx else uctx in
      mlet st := (match s with
        | SymC c => build_constant st env uctx mask n c
        | SymI i => build_inductive_with expand st env uctx mask i
        | SymR i r => build_recursor_with policy apply_rule st env uctx mask i r
        | SymQ q => build_quotient st env uctx mask q
        | SymK _ _ => mdecline "assert false"
        end) in
      let st := set_busy st (KernameSet.remove key (st_busy st)) in
      mret (set_done st (completed_name_add key (st_done st)))
  end.

Definition step_ensure_with := step_ensure_using false.
Definition step_ensure := step_ensure_with specialize_all app.

Definition initial (st : istate) (n : lean_name) (ns : list lean_name) : M istate :=
  ensure st n 0.

Fixpoint step_import (st : istate) (ds : list xdecl) : M istate :=
  match ds with
  | [] => mret st
  | XDConst c :: ds => mlet st := initial st (xc_name c) (xc_univs c) in step_import st ds
  | XDQuot q :: ds => mlet st := initial st (xq_name q) (xq_univs q) in step_import st ds
  | XDInd i :: ds =>
    mlet st := initial st (xi_name i) (xi_univs i) in
    mlet st := fold_left (fun m r => mlet st := m in initial st (xrec_name r) (xrec_univs r))
      (xi_recs i) (mret st) in
    step_import st ds
  end.

Definition step (c : call) : orec call cret (cret c) :=
  match c as c return orec call cret (cret c) with
  | CWhnf g t => step_whnf g t
  | CInfer g ctx t => step_infer g ctx t
  | CAnnotate g ctx t => step_annotate g ctx t
  | CProject g ctx k t => step_project g ctx k t
  | CTranslate st env e => step_translate st env e
  | CEnsure st n mask => step_ensure st n mask
  | CImport st ds => step_import st ds
  end.

(** Close a nested recursor group into nested single-block fixpoints.
    Signatures live only in [st_globals] during construction: they are never
    emitted as axioms. Every emitted recursor has a checked computational body. *)
Definition nested_rec_signature (env : uenv) (uctx : universes_decl) (mask : N)
    (st : istate) (r : xrec) : M (term * istate) :=
  if negb (forallb2 name_eqb (xrec_univs r) (map fst env))
  then mdecline "nested recursors with different universe telescopes" else
  mlet (ty, st) := translate_annotated st env (xrec_type r) in
  mlet s := sort_of (st_globals st) [] ty in
  mret (ty, add_global st (kn_rec (xrec_name r) mask)
    (Env.ConstantDecl {| Env.cst_type := ty; Env.cst_body := None;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := 0; Env.cst_abbrev := false; Env.cst_opaque := false  |})).

(** Capture-avoiding replacement also traverses nested fixpoint bodies. *)
Fixpoint nested_replace (k : kername) (v : term) (depth : nat) (t : term) : term :=
  match t with
  | tConst k' _ => if Kername.eqb k k' then lift0 depth v else t
  | tProd n a b => tProd n (nested_replace k v depth a) (nested_replace k v (S depth) b)
  | tLambda n a b => tLambda n (nested_replace k v depth a) (nested_replace k v (S depth) b)
  | tLetIn n a ty b => tLetIn n (nested_replace k v depth a) (nested_replace k v depth ty) (nested_replace k v (S depth) b)
  | tCast a ck ty => tCast (nested_replace k v depth a) ck (nested_replace k v depth ty)
  | tApp f xs => app (nested_replace k v depth f) (map (nested_replace k v depth) xs)
  | tCase ci p c bs => tCase ci
      {| puinst := puinst p; pparams := map (nested_replace k v depth) (pparams p);
         pcontext := pcontext p; preturn := nested_replace k v (depth + List.length (pcontext p)) (preturn p);
         pinvert := option_map (map (nested_replace k v depth)) (pinvert p) |}
      (nested_replace k v depth c)
      (map (fun b => {| bcontext := bcontext b;
         bbody := nested_replace k v (depth + List.length (bcontext b)) (bbody b) |}) bs)
  | tProj p c => tProj p (nested_replace k v depth c)
  | tFix ds j => tFix (map (fun d => {| dname := dname d; dtype := nested_replace k v depth (dtype d);
      dbody := nested_replace k v (depth + List.length ds) (dbody d); rarg := rarg d |}) ds) j
  | tCoFix ds j => tCoFix (map (fun d => {| dname := dname d; dtype := nested_replace k v depth (dtype d);
      dbody := nested_replace k v (depth + List.length ds) (dbody d); rarg := rarg d |}) ds) j
  | t => t
  end.

Fixpoint nested_occurs (k : kername) (t : term) : bool :=
  match t with
  | tConst k' _ => Kername.eqb k k'
  | tProd _ a b | tLambda _ a b | tCast a _ b => nested_occurs k a || nested_occurs k b
  | tLetIn _ a ty b => nested_occurs k a || nested_occurs k ty || nested_occurs k b
  | tApp f xs => nested_occurs k f || existsb (nested_occurs k) xs
  | tCase _ p c bs => existsb (nested_occurs k) (pparams p) || nested_occurs k (preturn p) ||
      match pinvert p with Some xs => existsb (nested_occurs k) xs | None => false end ||
      nested_occurs k c || existsb (fun b => nested_occurs k (bbody b)) bs
  | tProj _ c => nested_occurs k c
  | tFix ds _ | tCoFix ds _ => existsb (fun d => nested_occurs k (dtype d) || nested_occurs k (dbody d)) ds
  | _ => false
  end.

(** Ordered Bekic closure. The members of a nested recursor group are put in
    one order ([nested_closure_order]) and every member is emitted in that
    order as the closed term [close_ordered]: references to EARLIER members
    stay constants, a self reference ties a fixpoint, and every LATER member
    it reaches is inlined as its own ordered closure, computed in the same
    order with the earlier inlined members substituted.

    The inlined copy of a later member [l] thus has the same shape wherever it
    appears: it is the constant [l] with its earlier members replaced by
    convertible closed terms. This is what makes the recursor's computation
    rule hold up to conversion with the auxiliary recursors as constants:
    [rec_k (c fields)] unfolds to the minor applied to calls convertible with
    [rec_l field] for the constant [rec_l], as [brecOn] and [below] require
    (e.g. [Lean.Widget.MsgEmbed.brecOn.go]). A closure that depends on the
    path (the previous one, which removed every closed member from the ones
    available below it) nested [rec_1] inside [rec_4] on one path and [rec_4]
    inside [rec_1] on another, and such open fixpoints are not convertible.

    The members of [inline] recurse on a major the kernel forbids as a
    fixpoint argument (an eta record such as [Array], or an inductive that is
    not [Finite] such as [StrictOrLazy]). They never tie a fixpoint, so the
    order puts each of them after every member that refers to it; a cycle
    through one of them is then tied at a later recursive member. [fuel]
    bounds the nesting depth by the group size; it is not reduction fuel. *)
Definition nested_closure_fuel (n : nat) : nat := S n * S n.

Definition nested_subst_all (reps : list (kername * term)) (t : term) : term :=
  fold_left (fun t kv => nested_replace (fst kv) (snd kv) 0 t) reps t.

(** The members of [later] reachable from [t] through the bodies of members of
    [later]. *)
Definition nested_needed (later : list (kername * def term)) (t : term) : list kername :=
  let step := fun (needed : list kername) =>
    map fst (filter (fun kd => existsb (Kername.eqb (fst kd)) needed ||
      nested_occurs (fst kd) t ||
      existsb (fun kd' => existsb (Kername.eqb (fst kd')) needed && nested_occurs (fst kd) (dbody (snd kd'))) later)
      later) in
  fold_left (fun needed _ => step needed) later (step []).

Definition nested_tie (inline : list kername) (kd : kername * def term) (body : term) : ires term :=
  let '(k, d) := kd in
  if nested_occurs k body then
    if existsb (Kername.eqb k) inline
    then IReject "nested recursor cycle through a helper that cannot be a fixpoint"
    else IOk (tFix [{| dname := dname d; dtype := dtype d;
      dbody := nested_replace k (rel 0) 0 (lift0 1 body); rarg := rarg d |}] 0)
  else IOk body.

(** [t] with every member of [later] it reaches replaced by its ordered
    closure. *)
Fixpoint nested_ordered_body (fuel : nat) (inline : list kername)
    (later : list (kername * def term)) (t : term) {struct fuel} : ires term :=
  match fuel with
  | 0 => IReject "nested recursor closure exhausted its group"
  | S fuel =>
    let needed := nested_needed later t in
    let fix reps (todo : list (kername * def term)) (acc : list (kername * term)) :=
      match todo with
      | [] => IOk acc
      | kd :: rest =>
        if existsb (Kername.eqb (fst kd)) needed then
          ilet body := nested_ordered_body fuel inline rest (dbody (snd kd)) in
          ilet rep := nested_tie inline kd body in
          reps rest (acc ++ [(fst kd, nested_subst_all acc rep)])%list
        else reps rest acc
      end in
    ilet rs := reps later [] in
    IOk (nested_subst_all rs t)
  end.

Definition close_ordered (fuel : nat) (inline : list kername) (later : list (kername * def term))
    (kd : kername * def term) : ires term :=
  ilet body := nested_ordered_body fuel inline later (dbody (snd kd)) in
  nested_tie inline kd body.

(** The members of [group] in their given order, except that a member of
    [inline] waits until every member of [group] that refers to it is placed.
    [before] are the members already placed (they precede the whole group). *)
Fixpoint nested_order_go (fuel : nat) (inline : list kername)
    (group placed : list (kername * def term)) : ires (list (kername * def term)) :=
  match group with
  | [] => IOk placed
  | _ =>
    match fuel with
    | 0 => IReject "nested recursor helpers have no closure order"
    | S fuel =>
      let ready := fun kd => negb (existsb (Kername.eqb (fst kd)) inline) ||
        negb (existsb (fun kd' => negb (Kername.eqb (fst kd) (fst kd')) &&
                                  nested_occurs (fst kd) (dbody (snd kd'))) group) in
      match filter ready group with
      | [] => IReject "nested recursor helpers have no closure order"
      | kd :: _ =>
        nested_order_go fuel inline
          (filter (fun kd' => negb (Kername.eqb (fst kd) (fst kd'))) group) (placed ++ [kd])%list
      end
    end
  end.

Definition nested_closure_order (inline : list kername) (group : list (kername * def term))
    : ires (list (kername * def term)) :=
  nested_order_go (S (List.length group)) inline group [].

(** The members of [order] after [k]. *)
Fixpoint nested_after (k : kername) (order : list (kername * def term)) : list (kername * def term) :=
  match order with
  | [] => []
  | kd :: rest => if Kername.eqb k (fst kd) then rest else nested_after k rest
  end.

Definition nonrecursive_inductive (i : xind) : xind :=
  {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i;
     xi_nparams := xi_nparams i; xi_nindices := xi_nindices i; xi_recursive := false;
     xi_ctors := xi_ctors i; xi_recs := xi_recs i |}.

(** Nested list recognition needs to see the minor applied to the
    constructor fields. Contract only the supplied rule lambdas. The
    ordinary recursor builder retains the application for read-back. *)
Fixpoint apply_rec_rule (rhs : term) (args : list term) : term :=
  match args with
  | [] => rhs
  | a :: rest =>
    match rhs with
    | tLambda _ _ body => apply_rec_rule (subst [a] 0 body) rest
    | _ => app rhs args
    end
  end.

Definition nested_rec_body (i : xind) (env : uenv) (st : istate) (r : xrec) (ty : term) : M (def term * istate) :=
  let '(ds, result) := products ty in
  let total := List.length ds in
  let prefix := xrec_nparams r + xrec_nmotives r + xrec_nminors r in
  if negb (Nat.eqb total (prefix + xrec_nindices r + 1))
  then mreject "nested recursor telescope length mismatch" else
  mlet major := mlift (nth_i ds (total - 1)) in
  mlet major_type := whnf (st_globals st) (decl_type major) in
  let '(head, args) := deapp major_type in
  mlet (ii, iu) := (match head with tInd ii iu => mret (ii, iu)
    | _ => mdecline "nested recursor major premise is not inductive" end) in
  mlet (mb, ib) := mlift (idecl (st_globals st) ii) in
  let npars := Env.ind_npars mb in
  let ni := List.length (Env.ind_indices ib) in
  if negb (Nat.eqb ni (xrec_nindices r)) ||
     negb (Nat.eqb (List.length args) (npars + ni)) ||
     negb (Nat.eqb (List.length (xrec_rules r)) (List.length (Env.ind_ctors ib)))
  then mreject "nested recursor major premise metadata mismatch" else
  let '(motive, _) := deapp result in
  let p := {| puinst := iu; pparams := map (lift0 1) (firstn npars args);
    pcontext := with_relevance (binder []) (Env.ind_relevance ib) :: map decl_name (Env.ind_indices ib);
    preturn := app (lift0 (ni + 1) motive) (vars ni (ni + 1) ++ [rel 0])%list;
    pinvert := Some (vars ni (ni + 1)) |} in
  mlet (branches, st) := smap (fun st cd =>
    mlet q := (match filter (fun q => String.eqb (show_name (xru_ctor q)) (Env.cstr_name cd)) (xrec_rules r) with
      | [q] => mret q | _ => mreject "missing/duplicate nested recursor rule" end) in
    let nf := List.length (Env.cstr_args cd) in
    if negb (Nat.eqb (xru_nfields q) nf) then mreject "nested recursor rule field count mismatch" else
    mlet (rhs, st) := translate st env (xru_rhs q) in
    mret ({| bcontext := map decl_name (Env.cstr_args cd);
      bbody := apply_rec_rule rhs (map (lift0 nf) (vars prefix total) ++ vars nf nf)%list |}, st))
    st (Env.ind_ctors ib) in
  mlet body := mlift (rec_body env (nonrecursive_inductive i) r (kn_rec (xrec_name r) 0)
    ii mb ib ty ds total prefix ni p branches) in
  mret ({| dname := binder (xrec_name r); dtype := ty; dbody := body; rarg := total - 1 |}, st).

(** Lowering for auxiliary eliminators over Lean lists. The
    preceding rule contraction has put the cons minor in the form
    [minor head tail ... (self fixed tail)]. Only abstract that exact
    final argument. Any other use of self keeps the original closure. *)
Definition list_tail_call (self : kername) (own : Instance.t) (prefix : nat)
    (call : term) : bool :=
  match deapp call with
  | (tConst k u, args) =>
    Kername.eqb k self && Instance.eqb u own &&
    Nat.eqb (List.length args) (S prefix) &&
    forallb2 is_rel (map (fun j => prefix + 2 - j) (seq 0 prefix) ++ [0])%list args
  | _ => false
  end.

Definition list_rec_name : lean_name := [NStr "List"; NStr "rec"].

(** Under [ds], the last variable is the list. The cons rule is under
    two more binders, head then tail. Lift once to insert the tail IH.
    The motive is a fixed parameter of the exported recursor. *)
Definition list_rec_plan (self : kername) (own : Instance.t) (ds : Env.context)
    (result : term) (branches : list (branch term)) (element list_ty : term)
    : option (Sort.t * list term) :=
  let prefix := List.length ds - 1 in
  match deapp result, branches with
  | (tRel (S q), [tRel 0]), [nil_rule; cons_rule] =>
    match nth_error (rev ds) (S q), deapp (bbody cons_rule) with
    | Some md, (tRel minor, args) =>
      match decl_type md, rev args with
      | tProd _ _ (tSort s), tail_call :: rest =>
        if Nat.eqb (List.length (bcontext nil_rule)) 0 &&
           Nat.eqb (List.length (bcontext cons_rule)) 2 &&
           list_tail_call self own prefix tail_call then
          let motive := rel (S q) in
          let step := tLambda (binder []) element
            (tLambda (binder []) (lift0 1 list_ty)
              (tLambda (binder []) (app (lift0 2 motive) [rel 0])
                (app (rel (S minor)) (map (lift0 1) (rev rest) ++ [rel 0])%list))) in
          let actuals := [element; motive; bbody nil_rule; step; rel 0] in
          if existsb (nested_occurs self) actuals then None else Some (s, actuals)
        else None
      | _, _ => None
      end
    | _, _ => None
    end
  | _, _ => None
  end.

Fixpoint strip_rec_lambdas (n : nat) (t : term) : option term :=
  match n, t with
  | 0, _ => Some t
  | S k, tLambda _ _ b => strip_rec_lambdas k b
  | _, _ => None
  end.

(** Lean [List.{0}] has its universe erased from the Template instance.
    Recover it from the declaration mask, just as [reference] specializes
    [List.rec] at its motive and element levels. *)
Definition list_element_level (li : inductive) (us : Instance.t) : option Sort.t :=
  let u := match us with
           | [] => Some Sort.sSProp
           | [u] => Some (Sort.sType u)
           | _ => None
           end in
  match u with
  | Some s =>
    if Nat.eqb (inductive_ind li) 0 &&
       Kername.eqb (inductive_mind li) (kn [NStr "List"] (sort_mask [s]))
    then Some s else None
  | None => None
  end.

Definition nested_list_rec_body (mask : N) (i : xind) (env : uenv)
    (st : istate) (r : xrec) (ty : term) : M (def term * istate) :=
  mlet (d, st) := nested_rec_body i env st r ty in
  let original := mret (d, st) in
  let '(ds, result) := products ty in
  let self := kn_rec (xrec_name r) mask in
  match strip_rec_lambdas (List.length ds) (dbody d), rev ds with
  | Some (tCase ci _ (tRel 0) branches), major :: _ =>
    let list_ty := lift0 1 (decl_type major) in
    match deapp list_ty with
    | (tInd li us, [element]) =>
      match list_element_level li us with
      | None => original
      | Some level =>
        if Nat.eqb (ci_npar ci) 1 &&
           negb (name_eqb (xrec_name r) (nested_rec_name (xi_name i) 0)) then
          mlet own := mlift (instance_of (map snd env)) in
          match list_rec_plan self own ds result branches element list_ty,
                symbol_of list_rec_name with
          | Some (s, actuals), IOk (SymR _ _) =>
            mlet (rect, st) := reference st list_rec_name [s; level] in
            mret ({| dname := dname d; dtype := ty;
                     dbody := lambdas ds (app rect actuals); rarg := rarg d |}, st)
          | _, _ => original
          end
        else original
      end
    | _ => original
    end
  | _, _ => original
  end.

(** Emit recursive container helpers before eta-record wrappers. Closing an
    Array wrapper as the outermost Bekic fixpoint would recurse on an eta
    record, which the kernel correctly forbids. Completed helpers are ordinary
    earlier definitions; temporary signatures must still be closed locally. *)
Definition nested_rec_is_record (g : genv) (d : def term) : M bool :=
  let '(ds, _) := products (dtype d) in
  mlet major := mlift (nth_i ds (rarg d)) in
  mlet major_type := whnf g (decl_type major) in
  let '(head, _) := deapp major_type in
  match head with
  | tInd ii _ => mlet (_, ib) := mlift (idecl g ii) in mret (recursor_eta_record ib)
  | _ => mdecline "nested recursor major premise is not inductive"
  end.

(** A helper whose major the kernel does not accept as a fixpoint argument:
    an eta record, or an inductive that is not [Finite]. *)
Definition nested_rec_inline (g : genv) (d : def term) : M bool :=
  let '(ds, _) := products (dtype d) in
  mlet major := mlift (nth_i ds (rarg d)) in
  mlet major_type := whnf g (decl_type major) in
  let '(head, _) := deapp major_type in
  match head with
  | tInd ii _ => mlet (mb, ib) := mlift (idecl g ii) in
    mret (recursor_eta_record ib ||
          match Env.ind_finite mb with Finite => false | _ => true end)
  | _ => mdecline "nested recursor major premise is not inductive"
  end.

Definition nested_inline_keys (g : genv) (group : list (kername * def term)) : M (list kername) :=
  mlet tagged := mmap (fun kd =>
    mlet b := nested_rec_inline g (snd kd) in mret (b, fst kd)) group in
  mret (map snd (filter fst tagged)).

Definition order_nested_helpers (g : genv) (group : list (kername * def term))
    : M (list (kername * def term)) :=
  mlet tagged := mmap (fun kd =>
    mlet record := nested_rec_is_record g (snd kd) in mret (record, kd)) group in
  mret (map snd (filter (fun kd => negb (fst kd)) tagged) ++
        map snd (filter fst tagged))%list.

Definition build_nested_recursors (st : istate) (env : uenv) (uctx : universes_decl)
    (mask : N) (i : xind) : M istate :=
  let main := kn_rec (nested_rec_name (xi_name i) 0) mask in
  let is_main := fun r => Kername.eqb (kn_rec (xrec_name r) mask) main in
  let rs := (filter is_main (xi_recs i) ++ filter (fun r => negb (is_main r)) (xi_recs i))%list in
  let keys := map (fun r => kn (xrec_name r) mask) rs in
  let rec_keys := map (fun r => kn_rec (xrec_name r) mask) rs in
  let st := set_busy st (fold_left (fun b k => KernameSet.add k b) keys (st_busy st)) in
  mlet (types, st) := smap (nested_rec_signature env uctx mask) st rs in
  mlet (bodies, st) := smap2 (nested_list_rec_body mask i env) st rs types in
  mlet own := mlift (instance_of (map snd env)) in
  if existsb (fun d => existsb (fun k => bad_self_reference k own (dbody d)) rec_keys) bodies
  then mdecline "universe-changing nested recursor call" else
  let group := combine rec_keys bodies in
  mlet auxiliaries := order_nested_helpers (st_globals st)
    (filter (fun kd => negb (Kername.eqb (fst kd) main)) group) in
  mlet inline := nested_inline_keys (st_globals st) auxiliaries in
  mlet auxiliaries := mlift (nested_closure_order inline auxiliaries) in
  let group := (filter (fun kd => Kername.eqb (fst kd) main) group ++ auxiliaries)%list in
  mlet (_, st) := smap (fun st kd =>
    mlet body := mlift (close_ordered (nested_closure_fuel (List.length rs)) inline
      (nested_after (fst kd) group) kd) in
    let '(k, d) := kd in
    mlet body := annotate (st_globals st) [] body in
    mlet s := sort_of (st_globals st) [] (dtype d) in
    mret (tt, push st k (Env.ConstantDecl {| Env.cst_type := dtype d; Env.cst_body := Some body;
      Env.cst_universes := uctx; Env.cst_relevance := relevance_of_sort s; Env.cst_quot := None ; Env.cst_height := definition_height st (Some body); Env.cst_abbrev := false; Env.cst_opaque := false  |}))) st group in
  let st := set_busy st (fold_left (fun b k => KernameSet.remove k b) keys (st_busy st)) in
  mret (set_done st (fold_left (fun b k => completed_name_add k b) keys (st_done st))).

Definition ordinary_inductive_recursors (i : xind) : bool :=
  forallb (fun r => name_eqb (xrec_name r) (xi_name i ++ [NStr "rec"])%list) (xi_recs i).

Definition step_nested_ensure_with (policy : universe_policy) (st : istate) (n : lean_name) (mask : N) : M istate :=
  match symbol_of n with
  | IOk (SymR i r) =>
    if ordinary_inductive_recursors i then
      (* The nested guard authenticates the equations of the completed
         list eliminator before using a callback as evidence of descent. *)
      step_ensure_with policy (if name_eqb n list_rec_name then apply_rec_rule else app) st n mask
    else
    let key := kn_shared n mask in
    if completed_name_mem key (st_done st) then mret st else
    if KernameSet.mem key (st_busy st) then
      if KernameMap.mem (kn_rec_shared n mask) (st_globals st) then mret st
      else mreject "cyclic nested recursor signature" else
    mlet (env, uctx) := mlift (universe_context (xrec_univs r) mask) in
    build_nested_recursors st env uctx mask i
  | _ => step_ensure_using true policy app st n mask
  end.

Definition step_nested_ensure := step_nested_ensure_with specialize_all.

Definition step_nested (c : call) : orec call cret (cret c) :=
  match c as c return orec call cret (cret c) with
  | CEnsure st n mask => step_nested_ensure st n mask
  | c => step c
  end.

End Translate.

(** ** Entry point *)

Inductive import_result : Type :=
| ImportOk (Σ : Env.global_env)
| ImportParseError
| ImportDeclined (msg : string)
| ImportRejected (msg : string).

Definition import_of_ires (r : ires istate) : import_result :=
  match r with
  | IOk st =>
    let declared n := let k := kn n 0 in
      if KernameMap.mem k (st_globals st) then Some k else None in
    ImportOk {| Env.universes := ContextSet.empty; Env.declarations := st_decls st;
                Env.retroknowledge := {| Retroknowledge.retro_int63 := None; Retroknowledge.retro_float64 := None;
                  Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
                  Retroknowledge.retro_quot := declared quot_name; Retroknowledge.retro_quot_mk := declared quot_mk_name;
                  Retroknowledge.retro_eq := declared eq_name |} |}
  | IReject msg => ImportRejected msg
  | IDecline msg => ImportDeclined msg
  end.

(** The translation of a parsed Lean file ([parse_lean]); never
    [ImportParseError].  Partial only because the translation may not
    terminate; the executable evaluates [value (import_lean f) _]. *)
(** Keep the original translator and its read-back theorem on ordinary
    recursors. Auxiliary names select the extended nested-recursion path. *)
Definition ordinary_recursors (ds : list xdecl) : bool :=
  forallb (fun d => match d with
    | XDInd i => ordinary_inductive_recursors i
    | _ => true end) ds.

Definition import_step (ds : list xdecl) :=
  if ordinary_recursors ds then step (symbol_table ds) (KernameMap.empty _)
  else step_nested (symbol_table ds) (KernameMap.empty _).

Definition import_lean (f : lfile) : partial import_result :=
  match resolve f with
  | IReject msg => p_ret (ImportRejected msg)
  | IDecline msg => p_ret (ImportDeclined msg)
  | IOk ds =>
    p_bind (translator_pfix (import_step ds) (CImport st_init ds))
      (fun r : ires istate => p_ret (import_of_ires r))
  end.
