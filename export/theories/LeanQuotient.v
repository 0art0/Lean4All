(* Distributed under the terms of the MIT license. *)
(** * Lean imports: Template helpers and the quotient interface

    The first part of the port of the old OCaml importer
    ([tools/lean-template-import]) to Rocq:

    - the outcome type [ires] of every step of the translation: a value,
      a rejection (the input is wrong: exit code 1) or a refusal (the
      input is not supported or malformed: exit code 2), standing for
      the exceptions [Lean_export.Rejected] and [Lean_export.Error] (and
      [Failure], [Invalid_argument] and [Not_found], which the old
      [main.ml] also reported as declined);
    - Lean names, resolved to their components ([lean_name]), the name
      scheme of the generated declarations ([kn], [kn_rec] for
      recursors) and the helpers of
      [template_util.ml];
    - [quotient_template.ml]: the predeclared quotient interface of
      rocq-lean-import's [Lean.v], as Template syntax.

    Nothing here is verified: acceptance is decided by the environment
    checker alone.  [LeanTranslate] is the rest of the port. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson LeanAst.
Import ListNotations.
Local Open Scope bs_scope.

(** ** Outcomes *)

Inductive ires (A : Type) : Type :=
| IOk (a : A)
| IReject (msg : string)
| IDecline (msg : string).
Arguments IOk {A} a.
Arguments IReject {A} msg.
Arguments IDecline {A} msg.

Definition ibind {A B} (m : ires A) (k : A -> ires B) : ires B :=
  match m with
  | IOk a => k a
  | IReject msg => IReject msg
  | IDecline msg => IDecline msg
  end.

Declare Scope ires_scope.
Notation "'ilet' x ':=' m 'in' k" := (ibind m (fun x => k))
  (at level 100, x pattern, m at level 200, k at level 200, right associativity) : ires_scope.
Local Open Scope ires_scope.

(** [List.map] with a failing function, left to right as OCaml's
    [List.map]: the first failure is the outcome. *)
Fixpoint imap {A B} (f : A -> ires B) (l : list A) : ires (list B) :=
  match l with
  | [] => IOk []
  | x :: l => ilet y := f x in ilet ys := imap f l in IOk (y :: ys)
  end.

(** ** Lean names *)

(** A Lean name, root first: [Nat.succ] is [[NStr "Nat"; NStr "succ"]], the
    anonymous name is [[]]. *)
Inductive lean_comp : Set := NStr (s : string) | NNum (n : N).
Definition lean_name := list lean_comp.

Definition comp_eqb (a b : lean_comp) : bool :=
  match a, b with
  | NStr s, NStr t => String.eqb s t
  | NNum n, NNum m => N.eqb n m
  | _, _ => false
  end.

Fixpoint name_eqb (a b : lean_name) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => comp_eqb x y && name_eqb a b
  | _, _ => false
  end.

Definition string_of_N (n : N) : string := print_N n "".

(** [Lean_export.show]: the components joined by dots. *)
Definition show_name (n : lean_name) : string :=
  String.concat "." (map (fun c => match c with NStr s => s | NNum n => string_of_N n end) n).

(** yojson's escaping ([Yojson.Safe.to_string]). *)
Definition hex_digit (n : nat) : Byte.byte :=
  match Byte.of_nat (if Nat.ltb n 10 then n + 48 else n + 87) with Some b => b | None => "0"%byte end.

Fixpoint yojson_escape (s : string) : string :=
  match s with
  | String.EmptyString => String.EmptyString
  | String.String b s =>
    let rest := yojson_escape s in
    let n := Byte.to_nat b in
    if Nat.eqb n 34 then "\""" ^ rest
    else if Nat.eqb n 92 then "\\" ^ rest
    else if Nat.eqb n 8 then "\b" ^ rest
    else if Nat.eqb n 12 then "\f" ^ rest
    else if Nat.eqb n 10 then "\n" ^ rest
    else if Nat.eqb n 13 then "\r" ^ rest
    else if Nat.eqb n 9 then "\t" ^ rest
    else if Nat.ltb n 32 || Nat.eqb n 127 then
      "\u00" ^ String.String (hex_digit (Nat.div n 16)) (String.String (hex_digit (Nat.modulo n 16)) rest)
    else String.String b rest
  end.

(** [Yojson.Safe.to_string (Lean_export.name_json n)]: a JSON array of
    strings and integers, compact. *)
Definition render_name (n : lean_name) : string :=
  "[" ^ String.concat "," (map (fun c => match c with
    | NStr s => """" ^ yojson_escape s ^ """"
    | NNum n => string_of_N n end) n) ^ "]".

(** ** Template helpers ([template_util.ml]) *)

(** The kernel name of the specialization of [name] at the sort mask
    [mask] (bit [i] set when the [i]-th universe parameter is [SProp]). *)
Definition kn (name : lean_name) (mask : N) : kername :=
  (MPfile ["LeanDirect"], render_name name ^ "@" ^ string_of_N mask).

(** The same for a recursor, in the module [LeanDirect.Rec], so that a
    recursor can be told from a definition by its name alone. *)
Definition kn_rec (name : lean_name) (mask : N) : kername :=
  (MPdot (MPfile ["LeanDirect"]) "Rec", render_name name ^ "@" ^ string_of_N mask).

Definition ind (k : kername) : inductive := {| inductive_mind := k; inductive_ind := 0 |}.

Definition binder (n : lean_name) : aname :=
  {| binder_name := match n with [] => nAnon | _ => nNamed (show_name n) end;
     binder_relevance := Relevant |}.

Definition with_relevance (n : aname) (r : relevance) : aname :=
  {| binder_name := binder_name n; binder_relevance := r |}.

Definition rel (n : nat) : term := tRel n.
Definition lift0 (n : nat) (t : term) : term := lift n 0 t.
Definition subst0 (xs : list term) (t : term) : term := subst xs 0 t.
Definition inst (u : Instance.t) (t : term) : term := subst_instance_constr u t.
Definition app : term -> list term -> term := mkApps.

Fixpoint deapp (t : term) : term * list term :=
  match t with
  | tApp f xs => let '(f, ys) := deapp f in (f, (ys ++ xs)%list)
  | t => (t, [])
  end.

(** The outermost products, outermost first. *)
Fixpoint products (t : term) : Env.context * term :=
  match t with
  | tProd n a b => let '(ds, c) := products b in (Env.vass n a :: ds, c)
  | t => ([], t)
  end.

Definition prods (ds : Env.context) (t : term) : term :=
  fold_right (fun d t => tProd (decl_name d) (decl_type d) t) t ds.
Definition lambdas (ds : Env.context) (t : term) : term :=
  fold_right (fun d t => tLambda (decl_name d) (decl_type d) t) t ds.

Fixpoint take {A} (n : nat) (xs : list A) : ires (list A) :=
  match n, xs with
  | 0, _ => IOk []
  | S n, x :: xs => ilet ys := take n xs in IOk (x :: ys)
  | S _, [] => IDecline "too few binders/arguments"
  end.

Fixpoint drop {A} (n : nat) (xs : list A) : ires (list A) :=
  match n, xs with
  | 0, xs => IOk xs
  | S n, _ :: xs => drop n xs
  | S _, [] => IDecline "too few binders/arguments"
  end.

(** [List.nth] and [List.hd], failing as OCaml's. *)
Fixpoint nth_i {A} (xs : list A) (n : nat) : ires A :=
  match xs, n with
  | x :: _, 0 => IOk x
  | _ :: xs, S n => nth_i xs n
  | [], _ => IDecline "nth"
  end.

Definition hd_i {A} (xs : list A) : ires A :=
  match xs with x :: _ => IOk x | [] => IDecline "hd" end.

(** [List.init]. *)
Definition list_init {A} (n : nat) (f : nat -> A) : list A := map f (seq 0 n).

(** [vars count total]: the variables [total - 1], ..., [total - count].
    Every use has [count <= total]. *)
Definition vars (count total : nat) : list term := list_init count (fun j => rel (total - 1 - j)).

Definition relevance_of_sort (s : Sort.t) : relevance :=
  match s with Sort.sSProp => Irrelevant | _ => Relevant end.

Definition relevance_eqb (a b : relevance) : bool :=
  match a, b with
  | Relevant, Relevant | Irrelevant, Irrelevant => true
  | _, _ => false
  end.

Definition zero_universe : Universe.t := Universe.of_level Level.lzero.
Definition type1_universe : Universe.t := Universe.succ zero_universe.

(** ** The quotient interface

    Lean's four quotient primitives.  At mask 0 (the first universe a
    [Type]) they are the kernel's quotient primitives: constants without
    a body, [cst_quot := Some kind], whose types are the schema of
    [Environment.quot_type] ([quot_prim_type]), universes without
    constraints ([plain_universes]), and [Eq] at mask 0 has no constraint
    either ([quot_eq_shape]).  At a mask with the first universe [SProp]
    the quotient of a proposition is the proposition itself: [Quot] and
    [Quot.mk] are definitions ([quot_sprop_def]), and [Quot.lift] at
    [SProp] codomain over a [Type] is [Quot.ind] at mask 0. *)

Definition quot_name : lean_name := [NStr "Quot"].
Definition quot_mk_name : lean_name := [NStr "Quot"; NStr "mk"].
Definition quot_lift_name : lean_name := [NStr "Quot"; NStr "lift"].
Definition quot_ind_name : lean_name := [NStr "Quot"; NStr "ind"].
Definition eq_name : lean_name := [NStr "Eq"].

Definition quot_kind_of (n : lean_name) : option quot_kind :=
  if name_eqb n quot_name then Some QType
  else if name_eqb n quot_mk_name then Some QCtor
  else if name_eqb n quot_lift_name then Some QLift
  else if name_eqb n quot_ind_name then Some QInd
  else None.

(** The number of universe parameters of a primitive. *)
Definition quot_arity_of (k : quot_kind) : nat := match k with QLift => 2 | _ => 1 end.

(** The kernel's kind of a primitive. *)
Definition env_quot_kind (k : quot_kind) : Environment.quot_kind :=
  match k with QType => QuotType | QCtor => QuotMk | QLift => QuotLift | QInd => QuotInd end.

(** A universe context without constraints. *)
Definition plain_universes (u : universes_decl) : universes_decl :=
  match u with
  | Polymorphic_ctx (names, _) => Polymorphic_ctx (names, UnivConstraintSet.empty)
  | Monomorphic_ctx => Monomorphic_ctx
  end.

Definition bn (s : string) (r : relevance) : aname := {| binder_name := nNamed s; binder_relevance := r |}.
Definition lv0 : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition lv1 : Universe.t := Universe.make (LevelExpr.make (Level.lvar 1)).
Definition sProp : term := tSort Sort.sSProp.
Definition sTy (u : Universe.t) : term := tSort (Sort.sType u).

(** [Quot], [Quot.mk] at mask 0 and [Eq] at mask [m]. *)
Definition quot0 : term := tConst (kn quot_name 0) [lv0].
Definition quot_mk0 : term := tConst (kn quot_mk_name 0) [lv0].
Definition eq_at (m : N) (u : Instance.t) : term := tInd (ind (kn eq_name m)) u.

(** The schema types ([Environment.quot_type]) rendered in the Template
    syntax; [TemplateExportPipelineTests] checks them against [trans] of
    the schema. *)
Definition rel_ty (k : nat) : term := tProd (bn "a" Relevant) (tRel k) (tProd (bn "b" Relevant) (tRel (S k)) sProp).

Definition quot_prim_type (k : quot_kind) : term :=
  let alpha := tProd (bn "α" Relevant) (sTy lv0) in
  let rr := tProd (bn "r" Relevant) (rel_ty 0) in
  match k with
  | QType => alpha (rr (sTy lv0))
  | QCtor => alpha (rr (tProd (bn "a" Relevant) (tRel 1) (tApp quot0 [tRel 2; tRel 1])))
  | QLift =>
    alpha (rr (tProd (bn "β" Relevant) (sTy lv1)
      (tProd (bn "f" Relevant) (tProd (bn "a" Relevant) (tRel 2) (tRel 1))
        (tProd (bn "h" Irrelevant)
          (tProd (bn "a" Relevant) (tRel 3) (tProd (bn "b" Relevant) (tRel 4)
            (tProd (bn "h" Irrelevant) (tApp (tRel 4) [tRel 1; tRel 0])
              (tApp (eq_at 0 [lv1]) [tRel 4; tApp (tRel 3) [tRel 2]; tApp (tRel 3) [tRel 1]]))))
          (tProd (bn "q" Relevant) (tApp quot0 [tRel 4; tRel 3]) (tRel 3))))))
  | QInd =>
    alpha (rr (tProd (bn "β" Relevant) (tProd (bn "q" Relevant) (tApp quot0 [tRel 1; tRel 0]) sProp)
      (tProd (bn "mk" Irrelevant)
        (tProd (bn "a" Relevant) (tRel 2) (tApp (tRel 1) [tApp quot_mk0 [tRel 3; tRel 2; tRel 0]]))
        (tProd (bn "q" Relevant) (tApp quot0 [tRel 3; tRel 2]) (tApp (tRel 2) [tRel 0])))))
  end.

(** The definitions at the masks with the first universe [SProp] (bit 0),
    and [Quot.lift] at mask 2 ([α : Type], [β : SProp]): the type and the
    body, with the binders' relevances ([annotate] recomputes them).  The
    universes of a definition at mask [m] are its unmasked parameters. *)
Definition quot1 : term := tConst (kn quot_name 1) [].
Definition quot_mk1 : term := tConst (kn quot_mk_name 1) [].

Definition sprop_lams (ds : list (aname * term)) (t : term) : term :=
  fold_right (fun '(na, ty) t => tLambda na ty t) t ds.
Definition sprop_prods (ds : list (aname * term)) (t : term) : term :=
  fold_right (fun '(na, ty) t => tProd na ty t) t ds.

Definition rel_ty_irr (k : nat) : term :=
  tProd (bn "a" Irrelevant) (tRel k) (tProd (bn "b" Irrelevant) (tRel (S k)) sProp).

(** The hypothesis [∀ a b, r a b → eq (f a) (f b)] with [α] at [kα], [r]
    at [kr] and [f] at [kf] (indices before its binders). *)
(** [∀ a b, r a b → eq β (f a) (f b)] with [α], [r], [f] at the given
    indices and [β] the binder right before [f]. *)
Definition respect_ty (ra : relevance) (eq : term) (kα kr kf : nat) : term :=
  tProd (bn "a" ra) (tRel kα) (tProd (bn "b" ra) (tRel (S kα))
    (tProd (bn "h" Irrelevant) (tApp (tRel (kr + 2)) [tRel 1; tRel 0])
      (tApp eq [tRel (kf + 4); tApp (tRel (kf + 3)) [tRel 2]; tApp (tRel (kf + 3)) [tRel 1]]))).

(** Lean 3.2 exports Quot.{0} in Type. A quotient of proofs can be
    represented by a one-field record. Projection recovers the proof
    for lift, and record eta supplies the dependent conversion for ind.
    The referenced declarations and all four signatures are checked. *)
Definition proof_box_name : lean_name := [NStr "_Rocq4All"; NStr "QuotProp"].
Definition proof_box_mk_name : lean_name := (proof_box_name ++ [NStr "mk"])%list.
Definition proof_box_down_name : lean_name := (proof_box_name ++ [NStr "down"])%list.
Definition quot_unbox (boxed : bool) (alpha : nat) :=
  if boxed then tApp (tConst (kn proof_box_down_name 0) []) [tRel alpha; tRel 0] else tRel 0.

Definition quot_masked_def (boxed : bool) (k : quot_kind) (mask : N) : option (term * term) :=
  match k, mask with
  | QType, 1%N =>
    let ds := [(bn "α" Relevant, sProp); (bn "r" Relevant, rel_ty_irr 0)] in
    if boxed then
      Some (sprop_prods ds (tSort (Sort.super Sort.sSProp)),
            sprop_lams ds (tApp (tInd (ind (kn proof_box_name 0)) []) [tRel 1]))
    else Some (sprop_prods ds sProp, sprop_lams ds (tRel 1))
  | QCtor, 1%N =>
    let ds := [(bn "α" Relevant, sProp); (bn "r" Relevant, rel_ty_irr 0); (bn "a" Irrelevant, tRel 1)] in
    Some (sprop_prods ds (tApp quot1 [tRel 2; tRel 1]), sprop_lams ds
      (if boxed then tApp (tConstruct (ind (kn proof_box_name 0)) 0 []) [tRel 2; tRel 0] else tRel 0))
  | QLift, 1%N =>
    let ds := [(bn "α" Relevant, sProp); (bn "r" Relevant, rel_ty_irr 0); (bn "β" Relevant, sTy lv0);
               (bn "f" Relevant, tProd (bn "a" Irrelevant) (tRel 2) (tRel 1));
               (bn "h" Irrelevant, respect_ty Irrelevant (eq_at 0 [lv0]) 3 2 0);
               (bn "q" (if boxed then Relevant else Irrelevant), tApp quot1 [tRel 4; tRel 3])] in
    Some (sprop_prods ds (tRel 3), sprop_lams ds (tApp (tRel 2) [quot_unbox boxed 5]))
  | QLift, 3%N =>
    let ds := [(bn "α" Relevant, sProp); (bn "r" Relevant, rel_ty_irr 0); (bn "β" Relevant, sProp);
               (bn "f" Irrelevant, tProd (bn "a" Irrelevant) (tRel 2) (tRel 1));
               (bn "h" Irrelevant, respect_ty Irrelevant (eq_at 1 []) 3 2 0);
               (bn "q" (if boxed then Relevant else Irrelevant), tApp quot1 [tRel 4; tRel 3])] in
    Some (sprop_prods ds (tRel 3), sprop_lams ds (tApp (tRel 2) [quot_unbox boxed 5]))
  | QLift, 2%N =>
    let ds := [(bn "α" Relevant, sTy lv0); (bn "r" Relevant, rel_ty 0); (bn "β" Relevant, sProp);
               (bn "f" Irrelevant, tProd (bn "a" Relevant) (tRel 2) (tRel 1));
               (bn "h" Irrelevant, respect_ty Relevant (eq_at 1 []) 3 2 0);
               (bn "q" Relevant, tApp quot0 [tRel 4; tRel 3])] in
    Some (sprop_prods ds (tRel 3),
          sprop_lams ds (tApp (tConst (kn quot_ind_name 0) [lv0])
            [tRel 5; tRel 4; tLambda (bn "q" Relevant) (tApp quot0 [tRel 5; tRel 4]) (tRel 4); tRel 2; tRel 0]))
  | QInd, 1%N =>
    let ds := [(bn "α" Relevant, sProp); (bn "r" Relevant, rel_ty_irr 0);
               (bn "β" Relevant, tProd (bn "q" (if boxed then Relevant else Irrelevant)) (tApp quot1 [tRel 1; tRel 0]) sProp);
               (bn "mk" Irrelevant, tProd (bn "a" Irrelevant) (tRel 2) (tApp (tRel 1) [tApp quot_mk1 [tRel 3; tRel 2; tRel 0]]));
               (bn "q" (if boxed then Relevant else Irrelevant), tApp quot1 [tRel 3; tRel 2])] in
    Some (sprop_prods ds (tApp (tRel 2) [tRel 0]), sprop_lams ds (tApp (tRel 1) [quot_unbox boxed 4]))
  | _, _ => None
  end.

Definition quot_sprop_def := quot_masked_def false.
