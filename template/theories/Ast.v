(* Distributed under the terms of the MIT license. *)
(** Template Rocq term syntax and structural operations recovered from MetaRocq.
    Instances and array universes use this fork's algebraic universes. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Export Universes Primitive.
From MetaRocq.Common Require Import Environment.
From MetaRocq.Common Require NatLit.
From MetaRocq.Common Require Import StringLit.
From MetaRocq.Template Require Export TemplateBasicAst.
From Stdlib Require Uint63 Floats.PrimFloat Floats.SpecFloat PArray PrimString.
From Stdlib Require Import ssreflect Morphisms.

Record predicate {term} := mk_predicate {
  puinst : Instance.t; (* The universe instance *)
  pparams : list term; (* The parameters *)
  pcontext : list aname; (* Names of binders of indices and inductive application,
                          in same order as context (i.e. name of "inductive application"
                          binder is first). Types are obtained from inductive declaration.
                          Also used for lifting/substitution for the return type. *)
  preturn : term; (* The return type *)
  pinvert : option (list term); (* The indices of the scrutinee's type, as Rocq's
                                   [CaseInvert] stores them for a match whose
                                   elimination is guarded by definitional UIP.
                                   They live where the parameters do. *) }.

Arguments predicate : clear implicits.
Arguments mk_predicate {_}.

From MetaRocq.Utils Require Import MRNoConfusion.

Derive NoConfusion for predicate.
Global Instance predicate_eq_dec term :
  Classes.EqDec term ->
  Classes.EqDec (predicate term).
Proof.
  intros dec [u ps ctx r inv] [u' ps' ctx' r' inv'].
  destruct (Classes.eq_dec u u'); [subst|right; congruence].
  destruct (Classes.eq_dec ps ps'); [subst|right; congruence].
  destruct (Classes.eq_dec ctx ctx'); [subst|right; congruence].
  destruct (dec r r'); [subst|right; congruence].
  destruct inv as [l|], inv' as [l'|]; try (right; congruence).
  - destruct (Classes.eq_dec l l'); [subst; now left|right; congruence].
  - now left.
Qed.

Definition string_of_predicate {term} (f : term -> string) (p : predicate term) :=
  "(" ^ "(" ^ String.concat "," (map f (pparams p)) ^ ")"
  ^ "," ^ string_of_universe_instance (puinst p)
  ^ ",(" ^ String.concat "," (map (string_of_name ∘ binder_name) (pcontext p)) ^ ")"
  ^ "," ^ f (preturn p) ^ ")".

Definition test_predicate {term}
            (instf : Instance.t -> bool) (paramf preturnf : term -> bool) (p : predicate term) :=
  instf p.(puinst) && forallb paramf p.(pparams) && preturnf p.(preturn) &&
  option_default (forallb paramf) p.(pinvert) true.

Definition eqb_predicate {term} (eqb_univ_instance : Instance.t -> Instance.t -> bool) (eqterm : term -> term -> bool) (p p' : predicate term) :=
  forallb2 eqterm p.(pparams) p'.(pparams) &&
  eqb_univ_instance p.(puinst) p'.(puinst) &&
  forallb2 eqb_binder_annot p.(pcontext) p'.(pcontext) &&
  eqterm p.(preturn) p'.(preturn) &&
  match p.(pinvert), p'.(pinvert) with
  | Some l, Some l' => forallb2 eqterm l l'
  | None, None => true
  | _, _ => false
  end.

Section map_predicate.
  Context {term term' : Type}.
  Context (uf : Instance.t -> Instance.t).
  Context (paramf preturnf : term -> term').

  Definition map_predicate (p : predicate term) :=
    {| pparams := map paramf p.(pparams);
        puinst := uf p.(puinst);
        pcontext := p.(pcontext);
        preturn := preturnf p.(preturn);
        pinvert := option_map (map paramf) p.(pinvert) |}.

  Lemma map_pparams (p : predicate term) :
    map paramf (pparams p) = pparams (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_preturn (p : predicate term) :
    preturnf (preturn p) = preturn (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_puints (p : predicate term) :
    uf (puinst p) = puinst (map_predicate p).
  Proof using Type. reflexivity. Qed.

End map_predicate.

Lemma map_predicate_map_predicate
      {term term' term''}
      (finst finst' : Instance.t -> Instance.t)
      (f g : term' -> term'')
      (f' g' : term -> term')
      (p : predicate term) :
  map_predicate finst f g (map_predicate finst' f' g' p) =
  map_predicate (finst ∘ finst') (f ∘ f') (g ∘ g') p.
Proof.
  destruct p as [? ? ? ? []]; cbv -[map].
  all: f_equal; try f_equal; apply map_map.
Qed.

Lemma map_predicate_id {t} x : map_predicate (@id _) (@id t) (@id t) x = id x.
Proof.
  destruct x as [? ? ? ? []]; cbv -[map].
  all: f_equal; try f_equal; apply map_id.
Qed.
#[global] Hint Rewrite @map_predicate_id : map.

Definition tCasePredProp {term}
            (Pparams Preturn : term -> Type)
            (p : predicate term) :=
  All Pparams p.(pparams) × Preturn p.(preturn) ×
  on_some_or_none (All Pparams) p.(pinvert).

Lemma map_predicate_eq_spec {A B} (finst finst' : Instance.t -> Instance.t) (f f' g g' : A -> B) (p : predicate A) :
  finst (puinst p) = finst' (puinst p) ->
  map f (pparams p) = map g (pparams p) ->
  f' (preturn p) = g' (preturn p) ->
  option_map (map f) (pinvert p) = option_map (map g) (pinvert p) ->
  map_predicate finst f f' p = map_predicate finst' g g' p.
Proof.
  intros. unfold map_predicate; f_equal; auto.
Qed.
#[global] Hint Resolve map_predicate_eq_spec : all.

Lemma map_predicate_id_spec {A} finst (f f' : A -> A) (p : predicate A) :
  finst (puinst p) = puinst p ->
  map f (pparams p) = pparams p ->
  f' (preturn p) = preturn p ->
  option_map (map f) (pinvert p) = pinvert p ->
  map_predicate finst f f' p = p.
Proof.
  unfold map_predicate.
  intros -> -> -> ->; destruct p; auto.
Qed.
#[global] Hint Resolve map_predicate_id_spec : all.

#[global] Instance map_predicate_proper {term} : Proper (`≐1` ==> `≐1` ==> Logic.eq ==> Logic.eq)%signature (@map_predicate term term id).
Proof.
  intros eqf0 eqf1 eqf.
  intros eqf'0 eqf'1 eqf'.
  intros x y ->.
  apply map_predicate_eq_spec; auto.
  - now apply map_ext => x.
  - destruct (pinvert y); cbn; auto.
    f_equal; now apply map_ext => x.
Qed.

#[global] Instance map_predicate_proper' {term} f : Proper (`≐1` ==> Logic.eq ==> Logic.eq) (@map_predicate term term id f).
Proof.
  intros eqf0 eqf1 eqf.
  intros x y ->.
  apply map_predicate_eq_spec; auto.
Qed.

Abbreviation shiftf f k := (fun k' => f (k' + k)).

Section map_predicate_k.
  Context {term : Type}.
  Context (uf : Instance.t -> Instance.t).
  Context (f : nat -> term -> term).

  Definition map_predicate_k k (p : predicate term) :=
    {| pparams := map (f k) p.(pparams);
        puinst := uf p.(puinst);
        pcontext := p.(pcontext);
        preturn := f (#|p.(pcontext)| + k) p.(preturn);
        pinvert := option_map (map (f k)) p.(pinvert) |}.

  Lemma map_k_pparams k (p : predicate term) :
    map (f k) (pparams p) = pparams (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_preturn k (p : predicate term) :
    f (#|p.(pcontext)| + k) (preturn p) = preturn (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_pcontext k (p : predicate term) :
    pcontext p = pcontext (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_puinst k (p : predicate term) :
    uf (puinst p) = puinst (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Definition test_predicate_k (instp : Instance.t -> bool)
    (p : nat -> term -> bool) k (pred : predicate term) :=
    instp pred.(puinst) && forallb (p k) pred.(pparams) &&
    p (#|pred.(pcontext)| + k) pred.(preturn) &&
    option_default (forallb (p k)) pred.(pinvert) true.

End map_predicate_k.

Section Branch.
  Context {term : Type}.
  (* Parameterized by term types as they are not yet defined. *)
  Record branch := mk_branch {
    bcontext : list aname; (* Names of binders of the branch, in "context" order.
                          Also used for lifting/substitution for the branch body. *)
    bbody : term; (* The branch body *) }.

  Derive NoConfusion for branch.
  Global Instance branch_eq_dec :
    Classes.EqDec term ->
    Classes.EqDec branch.
  Proof using Type. ltac:(Equations.Prop.Tactics.eqdec_proof). Qed.

  Definition string_of_branch (f : term -> string) (b : branch) :=
  "([" ^ String.concat "," (map (string_of_name ∘ binder_name) (bcontext b)) ^ "], "
  ^ f (bbody b) ^ ")".

  Definition pretty_string_of_branch (f : term -> string) (b : branch) :=
    String.concat " " (map (string_of_name ∘ binder_name) (bcontext b)) ^ " => " ^ f (bbody b).

  Definition test_branch (bodyf : term -> bool) (b : branch) :=
    bodyf b.(bbody).
End Branch.
Arguments branch : clear implicits.

Section map_branch.
  Context {term term' : Type}.
  Context (bbodyf : term -> term').

    Definition map_branch (b : branch term) :=
    {| bcontext := b.(bcontext);
      bbody := bbodyf b.(bbody) |}.

    Lemma map_bbody (b : branch term) :
      bbodyf (bbody b) = bbody (map_branch b).
    Proof using Type. destruct b; auto. Qed.
End map_branch.

Lemma map_branch_map_branch
      {term term' term''}
      (f : term' -> term'')
      (f' : term -> term')
      (b : branch term) :
  map_branch f (map_branch f' b) =
  map_branch (f ∘ f') b.
Proof.
  destruct b; cbv.
  f_equal.
Qed.

Lemma map_branch_id {t} x : map_branch (@id t) x = id x.
Proof.
  destruct x; cbv.
  f_equal.
Qed.
#[global] Hint Rewrite @map_branch_id : map.

Lemma map_branch_eq_spec {A B} (f g : A -> B) (x : branch A) :
  f (bbody x) = g (bbody x) ->
  map_branch f x = map_branch g x.
Proof.
  intros. unfold map_branch; f_equal; auto.
Qed.
#[global] Hint Resolve map_branch_eq_spec : all.

#[global] Instance map_branch_proper {term} : Proper (`≐1` ==> Logic.eq ==> Logic.eq) (@map_branch term term).
Proof.
  intros eqf0 eqf1 eqf.
  intros x y ->.
  apply map_branch_eq_spec; auto.
Qed.

Lemma map_branch_id_spec {A} (f : A -> A) (x : branch A) :
  f (bbody x) = (bbody x) ->
  map_branch f x = x.
Proof.
  intros. rw (map_branch_eq_spec _ id); auto. destruct x; auto.
Qed.
#[global] Hint Resolve map_branch_id_spec : all.

Lemma map_branches_map_branches
      {term term' term''}
      (f : term' -> term'')
      (f' : term -> term')
      (l : list (branch term)) :
  map (fun b => map_branch f (map_branch f' b)) l =
  map (map_branch (f ∘ f')) l.
Proof.
  eapply map_ext => b. apply map_branch_map_branch.
Qed.

Definition map_branches {term B} (f : term -> B) l := List.map (map_branch f) l.

Abbreviation map_branches_k f k brs :=
  (List.map (fun b => map_branch (f (#|b.(bcontext)| + k)) b) brs).
Abbreviation test_branches_k test k brs :=
  (List.forallb (fun b => test_branch (test (#|b.(bcontext)| + k)) b) brs).

#[warning="-register-all"] Inductive term : Type :=
| tRel (n : nat)
| tVar (id : ident) (* For free variables (e.g. in a goal) *)
| tEvar (ev : nat) (args : list term)
| tSort (s : sort)
| tCast (t : term) (kind : cast_kind) (v : term)
| tProd (na : aname) (ty : term) (body : term)
| tLambda (na : aname) (ty : term) (body : term)
| tLetIn (na : aname) (def : term) (def_ty : term) (body : term)
| tApp (f : term) (args : list term)
| tConst (c : kername) (u : Instance.t)
| tInd (ind : inductive) (u : Instance.t)
| tConstruct (ind : inductive) (idx : nat) (u : Instance.t)
| tCase (ci : case_info) (type_info:predicate term)
        (discr:term) (branches : list (branch term))
| tProj (proj : projection) (t : term)
| tFix (mfix : mfixpoint term) (idx : nat)
| tCoFix (mfix : mfixpoint term) (idx : nat)
| tInt (i : PrimInt63.int)
| tFloat (f : PrimFloat.float)
| tString (s : PrimString.string)
| tArray (u : Universe.t) (arr : list term) (default : term) (type : term)
| tNat (ind : inductive) (value : NatLit.natlit)
(** A Lean string literal: its registration, its code points and its
    expansion [String.ofList [Char.ofNat c1; ...]], which a checked literal
    carries as [string_expansion names payload] and which recursions read as
    a subterm. *)
| tStr (names : string_names) (payload : string_payload) (expansion : term).

(** This can be used to represent holes, that, when unquoted, turn into fresh existential variables.
    The fresh evar will depend on the whole context at this point in the term, despite the empty instance.
    Denotation will call Rocq's Typing.solve_evars to try and fill these holes using typing information.
*)
Definition hole := tEvar fresh_evar_id [].

Definition mkApps t us :=
  match us with
  | nil => t
  | _ => match t with
        | tApp f args => tApp f (args ++ us)
        | _ => tApp t us
        end
  end.

(** Expose exactly one constructor; the predecessor remains binary. *)
Definition native_nat_constructor (ind : inductive) (value : NatLit.natlit) : term :=
 match NatLit.pred_view value with
 | None => tConstruct ind 0 []
 | Some previous => mkApps (tConstruct ind 1 []) [tNat ind previous]
 end.

(** The expansion of a string literal, as Lean's kernel builds it:
    [String.ofList (List.cons Char (Char.ofNat c1) ... (List.nil Char))]. *)
Definition string_char (n : string_names) : term := tInd n.(sn_char) [].

Definition string_character (n : string_names) (c : NatLit.natlit) : term :=
  mkApps (tConst n.(sn_of_nat) []) [tNat (mkInd n.(sn_nat) 0) c].

Definition string_list (n : string_names) (p : string_payload) : term :=
  List.fold_right (fun c rest =>
    mkApps (tConstruct n.(sn_list) 1 n.(sn_list_univ))
      [string_char n; string_character n c; rest])
    (mkApps (tConstruct n.(sn_list) 0 n.(sn_list_univ)) [string_char n]) p.

Definition string_expansion (n : string_names) (p : string_payload) : term :=
  mkApps (tConst n.(sn_of_list) []) [string_list n p].

(** Term lifting / weakening *)

Fixpoint lift n k t : term :=
  match t with
  | tRel i => tRel (if Nat.leb k i then n + i else i)
  | tEvar ev args => tEvar ev (List.map (lift n k) args)
  | tLambda na T M => tLambda na (lift n k T) (lift n (S k) M)
  | tApp u v => tApp (lift n k u) (List.map (lift n k) v)
  | tProd na A B => tProd na (lift n k A) (lift n (S k) B)
  | tCast c kind t => tCast (lift n k c) kind (lift n k t)
  | tLetIn na b t b' => tLetIn na (lift n k b) (lift n k t) (lift n (S k) b')
  | tCase ind p c brs =>
    let k' := List.length (pcontext p) + k in
    let p' := map_predicate id (lift n k) (lift n k') p in
    let brs' := map_branches_k (lift n) k brs in
    tCase ind p' (lift n k c) brs'
  | tProj p c => tProj p (lift n k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (lift n k) (lift n k')) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (lift n k) (lift n k')) mfix in
    tCoFix mfix' idx
  | tArray u arr def ty =>
    tArray u (List.map (lift n k) arr) (lift n k def) (lift n k ty)
  | tStr names p x => tStr names p (lift n k x)
  | x => x
  end.

Abbreviation lift0 n := (lift n 0).

(** Parallel substitution: it assumes that all terms in the substitution live in the
    same context *)

Fixpoint subst s k u :=
  match u with
  | tRel n =>
    if Nat.leb k n then
      match nth_error s (n - k) with
      | Some b => lift0 k b
      | None => tRel (n - List.length s)
      end
    else tRel n
  | tEvar ev args => tEvar ev (List.map (subst s k) args)
  | tLambda na T M => tLambda na (subst s k T) (subst s (S k) M)
  | tApp u v => mkApps (subst s k u) (List.map (subst s k) v)
  | tProd na A B => tProd na (subst s k A) (subst s (S k) B)
  | tCast c kind ty => tCast (subst s k c) kind (subst s k ty)
  | tLetIn na b ty b' => tLetIn na (subst s k b) (subst s k ty) (subst s (S k) b')
  | tCase ind p c brs =>
    let k' := List.length (pcontext p) + k in
    let p' := map_predicate id (subst s k) (subst s k') p in
    let brs' := map_branches_k (subst s) k brs in
    tCase ind p' (subst s k c) brs'
  | tProj p c => tProj p (subst s k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (subst s k) (subst s k')) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (subst s k) (subst s k')) mfix in
    tCoFix mfix' idx
  | tArray u arr def ty =>
    tArray u (List.map (subst s k) arr) (subst s k def) (subst s k ty)
  | tStr names p x => tStr names p (subst s k x)
  | x => x
  end.

(** Substitutes [t1 ; .. ; tn] in u for [Rel 0; .. Rel (n-1)] *in parallel* *)
Abbreviation subst0 t := (subst t 0).
Definition subst1 t k u := subst [t] k u.
Abbreviation subst10 t := (subst1 t 0).
#[warning="-postfix-notation-not-level-1"]
Notation "M { j := N }" := (subst1 N j M) (at level 10, right associativity).

Fixpoint closedn k (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k
  | tEvar ev args => List.forallb (closedn k) args
  | tLambda _ T M | tProd _ T M => closedn k T && closedn (S k) M
  | tApp u v => closedn k u && List.forallb (closedn k) v
  | tCast c kind t => closedn k c && closedn k t
  | tLetIn na b t b' => closedn k b && closedn k t && closedn (S k) b'
  | tCase ind p c brs =>
    let k' := List.length (pcontext p) + k in
    let p' := test_predicate (fun _ => true) (closedn k) (closedn k') p in
    let brs' := test_branches_k closedn k brs in
    p' && closedn k c && brs'
  | tProj p c => closedn k c
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (closedn k) (closedn k')) mfix
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (closedn k) (closedn k')) mfix
  | tArray u arr def ty =>
    List.forallb (closedn k) arr && closedn k def && closedn k ty
  | tStr _ _ x => closedn k x
  | _ => true
  end.

Abbreviation closed t := (closedn 0 t).

Fixpoint noccur_between k n (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | tEvar ev args => List.forallb (noccur_between k n) args
  | tLambda _ T M | tProd _ T M => noccur_between k n T && noccur_between (S k) n M
  | tApp u v => noccur_between k n u && List.forallb (noccur_between k n) v
  | tCast c kind t => noccur_between k n c && noccur_between k n t
  | tLetIn na b t b' => noccur_between k n b && noccur_between k n t && noccur_between (S k) n b'
  | tCase ind p c brs =>
    let k' := List.length (pcontext p) + k in
    let p' := test_predicate (fun _ => true) (noccur_between k n) (noccur_between k' n) p in
    let brs' := test_branches_k (fun k => noccur_between k n) k brs in
    p' && noccur_between k n c && brs'
  | tProj p c => noccur_between k n c
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
  | tArray u arr def ty =>
    List.forallb (noccur_between k n) arr &&
    noccur_between k n def && noccur_between k n ty
  | tStr _ _ x => noccur_between k n x
  | _ => true
  end.

#[global] Instance subst_instance_constr : UnivSubst term :=
  fix subst_instance_constr u c {struct c} : term :=
  match c with
  | tRel _ | tVar _ => c
  | tInt _ | tFloat _ | tString _ | tNat _ _ => c
  | tStr n p x => tStr n p (subst_instance_constr u x)
  | tArray u' arr def ty => tArray (subst_instance_universe u u') (List.map (subst_instance_constr u) arr)
    (subst_instance_constr u def) (subst_instance_constr u ty)
  | tEvar ev args => tEvar ev (List.map (subst_instance_constr u) args)
  | tSort s => tSort (subst_instance_sort u s)
  | tConst c u' => tConst c (subst_instance_instance u u')
  | tInd i u' => tInd i (subst_instance_instance u u')
  | tConstruct ind k u' => tConstruct ind k (subst_instance_instance u u')
  | tLambda na T M => tLambda na (subst_instance_constr u T) (subst_instance_constr u M)
  | tApp f v => tApp (subst_instance_constr u f) (List.map (subst_instance_constr u) v)
  | tProd na A B => tProd na (subst_instance_constr u A) (subst_instance_constr u B)
  | tCast c kind ty => tCast (subst_instance_constr u c) kind (subst_instance_constr u ty)
  | tLetIn na b ty b' => tLetIn na (subst_instance_constr u b) (subst_instance_constr u ty)
                                (subst_instance_constr u b')
  | tCase ind p c brs =>
    let p' := map_predicate (subst_instance_instance u) (subst_instance_constr u) (subst_instance_constr u) p in
    let brs' := List.map (map_branch (subst_instance_constr u)) brs in
    tCase ind p' (subst_instance_constr u c) brs'
  | tProj p c => tProj p (subst_instance_constr u c)
  | tFix mfix idx =>
    let mfix' := List.map (map_def (subst_instance_constr u) (subst_instance_constr u)) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let mfix' := List.map (map_def (subst_instance_constr u) (subst_instance_constr u)) mfix in
    tCoFix mfix' idx
  end.

(** Tests that the term is closed over [k] universe variables *)
Fixpoint closedu (k : nat) (t : term) : bool :=
  match t with
  | tSort univ => closedu_sort k univ
  | tInd _ u => closedu_instance k u
  | tConstruct _ _ u => closedu_instance k u
  | tConst _ u => closedu_instance k u
  | tRel i => true
  | tEvar ev args => forallb (closedu k) args
  | tLambda _ T M | tProd _ T M => closedu k T && closedu k M
  | tApp u v => closedu k u && forallb (closedu k) v
  | tCast c kind t => closedu k c && closedu k t
  | tLetIn na b t b' => closedu k b && closedu k t && closedu k b'
  | tCase ind p c brs =>
    let p' := test_predicate (closedu_instance k) (closedu k) (closedu k) p in
    let brs' := forallb (test_branch (closedu k)) brs in
    p' && closedu k c && brs'
  | tProj p c => closedu k c
  | tFix mfix idx =>
    forallb (test_def (closedu k) (closedu k)) mfix
  | tCoFix mfix idx =>
    forallb (test_def (closedu k) (closedu k)) mfix
  | tArray u arr def ty =>
    closedu_universe k u && forallb (closedu k) arr && closedu k def && closedu k ty
  | tStr _ _ x => closedu k x
  | _ => true
  end.

Module Env.
  Definition context_decl := TemplateBasicAst.context_decl term.
  Definition context := list context_decl.
  Definition vass na A : context_decl :=
    {| decl_name := na; decl_body := None; decl_type := A |}.
  Definition vdef na b A : context_decl :=
    {| decl_name := na; decl_body := Some b; decl_type := A |}.

  Record constructor_body := {
    (** Constructor name, without the module path. *)
    cstr_name : ident;
    (** Arguments of the constructor, which can depend on the inductives in the same block
        and the parameters of the inductive : `ind_bodies ,,, ind_params |- cstr_args`. *)
    cstr_args : context;
    (** Indices of the constructor, which can depend on the inductives in the same block,
        the parameters of the inductive and the constructor arguments :
        `ind_bodies ,,, ind_params ,,, cstr_args |- cstr_indices`. *)
    cstr_indices : list term;
    (** Full type of the constructor, which can depend on the inductives in the same block :
        `ind_bodies |- cstr_type`. This should be equal to
        `forall ind_params cstr_args, I ind_params cstr_indices` *)
    cstr_type : term;
    (** Number of arguments of the constructor, _without_ let-in arguments and _without_ parameters.
        This should be equal to `context_assumptions cstr_args`. *)
    cstr_arity : nat;
  }.

  Record projection_body := {
    (** Projection name, without the module path. *)
    proj_name : ident;
    (** Relevance of the projection. *)
    proj_relevance : relevance;
    (** Type of the projection, wich can depend on the parameters of the inductive
        and on the object we are projecting from : `ind_params ,,, x |- proj_type`. *)
    proj_type : term;
  }.

  Record one_inductive_body := {
    (** Name of the inductive, without the module path. *)
    ind_name : ident;
    (** Indices of the inductive, which can depend on the parameters :
        `ind_params |- ind_indices`. *)
    ind_indices : context;
    (** Sort of the inductive. *)
    ind_sort : Sort.t;
    (** Full type of the inductive. This should be equal to
        `forall ind_params ind_indices, tSort ind_sort` *)
    ind_type : term;
    (** Allowed eliminations for the inductive. *)
    ind_kelim : allowed_eliminations;
    (** Constructors of the inductive. Order is important. *)
    ind_ctors : list constructor_body;
    (** Names and types of primitive projections, if any. *)
    ind_projs : list projection_body;
    (** Relevance of the inductive. *)
    ind_relevance : relevance }.

  Record mutual_inductive_body := {
    (** Whether the block is inductive, coinductive or non-recursive (Records). *)
    ind_finite : recursivity_kind;
    (** Number of parameters (including non-uniform ones), _without_ counting let-in parameters.
        This should be equal to `context_assumptions ind_params`. *)
    ind_npars : nat;
    (** Certified prefix of recursively uniform parameter assumptions. *)
    ind_npars_rec : nat;
    (** Context of parameters (including non-uniform ones), _with_ let-in parameters. *)
    ind_params : context;
    (** Components of the mutual inductive block. Order is important. *)
    ind_bodies : list one_inductive_body ;
    (** Whether the mutual inductive is universe monomorphic or universe polymorphic,
        and information about the local universes if polymorphic. *)
    ind_universes : universes_decl;
    (** Variance information. `None` when non-cumulative. *)
    ind_variance : option (list Universes.Variance.t) }.

  Record constant_body := {
    (** Type of the constant. *)
    cst_type : term;
    (** Body of the constant. For axioms this is [None]. *)
    cst_body : option term;
    (** Whether the constant is universe monomorphic or polymorphic, and if polymorphic
        information about its local universes. *)
    cst_universes : universes_decl;
    (** Proof relevance of this constant. *)
    cst_relevance : relevance ;
    (** Which of Lean's four quotient constants this is, if any. *)
    cst_quot : option quot_kind;
    (** Definition dependency height, used only to choose delta-unfolding order.
        Opaque constants have height zero. The hint never changes conversion. *)
    cst_height : nat;
    (** Abbreviations are unfolded before ordinary definitions. Scheduling only. *)
    cst_abbrev : bool;
    (** Opaque in the source: a Rocq [Qed] constant, a Lean theorem or a Lean
        [opaque] declaration.  Recorded so that it round-trips; it never
        changes typing or conversion. *)
    cst_opaque : bool }.

  Inductive global_decl :=
  | ConstantDecl : constant_body -> global_decl
  | InductiveDecl : mutual_inductive_body -> global_decl.
  Derive NoConfusion for global_decl.

  Definition global_declarations := list (kername * global_decl).

  Record global_env := mk_global_env
    { universes : ContextSet.t;
      declarations : global_declarations;
      retroknowledge : Retroknowledge.t }.

  Coercion universes : global_env >-> ContextSet.t.

  Definition empty_global_env :=
    {| universes := ContextSet.empty; declarations := [];
       retroknowledge := Retroknowledge.empty |}.

  Definition global_env_ext : Type := global_env * universes_decl.
  Definition program : Type := global_env * term.
End Env.
Export Env.

Definition tDummy := tVar "".
Definition mkApp t u := mkApps t [u].
Definition isApp t := match t with tApp _ _ => true | _ => false end.
Definition isLambda t := match t with tLambda _ _ _ => true | _ => false end.

Record parameter_entry := {
  parameter_entry_type      : term;
  parameter_entry_universes : universes_entry }.

Record definition_entry := {
  definition_entry_type      : option term;
  definition_entry_body      : term;
  definition_entry_universes : universes_entry;
  definition_entry_opaque    : bool }.


Inductive constant_entry :=
| ParameterEntry  (p : parameter_entry)
| DefinitionEntry (def : definition_entry).

(** *** Inductive entries *)

(** This is the representation of mutual inductives.
    nearly copied from [kernel/entries.mli]

  Assume the following definition in concrete syntax:

[[
  Inductive I1 (x1:X1) ... (xn:Xn) : A1 := c11 : T11 | ... | c1n1 : T1n1
  ...
  with      Ip (x1:X1) ... (xn:Xn) : Ap := cp1 : Tp1  ... | cpnp : Tpnp.
]]

  then, in [i]th block, [mind_entry_params] is [xn:Xn;...;x1:X1];
  [mind_entry_arity] is [Ai], defined in context [x1:X1;...;xn:Xn];
  [mind_entry_lc] is [Ti1;...;Tini], defined in context
  [A'1;...;A'p;x1:X1;...;xn:Xn] where [A'i] is [Ai] generalized over
  [x1:X1;...;xn:Xn].
*)

Record one_inductive_entry := {
  mind_entry_typename : ident;
  mind_entry_arity : term;
  mind_entry_consnames : list ident;
  mind_entry_lc : list term (* constructor list *) }.

Record mutual_inductive_entry := {
  mind_entry_record    : option (option ident);
  (* Is this mutual inductive defined as a record?
     If so, is it primitive, using binder name [ident]
     for the record in primitive projections ? *)
  mind_entry_finite    : recursivity_kind;
  mind_entry_params    : context;
  mind_entry_inds      : list one_inductive_entry;
  mind_entry_universes : universes_entry;
  mind_entry_template : bool; (* template polymorphism *)
  mind_entry_variance  : option (list (option Universes.Variance.t));
  mind_entry_private   : option bool
  (* Private flag for sealing an inductive definition in an enclosing
     module. Not handled by Template Rocq yet. *) }.
