(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality.
From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require PString.

(** Deep comparison syntax retains proposition types, binder relevance, and
   the types tested by irrelevant cases. [normal_derivation] selects valid
   normal forms from this syntax; [nfNil] and [nfCons] encode nested lists. *)
Inductive normal_form : Type :=
| nfProof (proposition : normal_form)
| nfRel (index : nat)
| nfSort (s : sort)
| nfProd (r : relevance) (domain_sort codomain_sort : sort) (domain codomain : normal_form)
| nfLambda (r : relevance) (domain_sort codomain_sort : sort) (domain codomain body : normal_form)
| nfConst (name : kername) (instance : normal_form)
| nfInd (name : inductive) (instance arguments : normal_form)
| nfConstruct (name : inductive) (constructor : nat) (instance arguments : normal_form)
| nfApp (r : relevance) (domain_sort codomain_sort : sort)
    (function domain codomain argument : normal_form)
| nfCase (ind : inductive) (npars : nat) (r : relevance) (predicate_sort : sort)
    (instance arguments predicate_context predicate branches scrutinee tests : normal_form)
| nfProj (projection : projection) (instance parameters : normal_form)
    (field_sort : sort) (scrutinee : normal_form)
| nfFix (index : nat) (definitions arguments : normal_form)
| nfCoFix (index : nat) (definitions arguments : normal_form)
| nfMfix (r : relevance) (recursive_argument : nat) (result_sort : sort)
    (type body : normal_form)
| nfBranch (context type body : normal_form)
| nfAssum (r : relevance) (s : sort) (type : normal_form)
| nfDef (r : relevance) (s : sort) (type body : normal_form)
| nfUniverse (universe : Universe.t)
(** Primitive values: the literal of a scalar, and for an array the forms
    of its universe, its type, its default and its values. *)
| nfPrimInt (literal : Uint63.int)
| nfPrimFloat (literal : PrimFloat.float)
| nfPrimString (literal : PrimString.string)
| nfPrimArray (universe type default values : normal_form)
(** One argument of a spine, with the relevance of the telescope binder it
    instantiates and the normal forms of its domain and codomain. Recording them is what
    lets the comparator's soundness relate the two telescopes without an
    injectivity hypothesis on products. *)
| nfArg (r : relevance) (domain_sort codomain_sort : sort)
    (domain codomain argument : normal_form)
| nfNil
| nfCons (head tail : normal_form)
(** A stuck explicit lift [tUp s s' code]: [code] is a neutral, an inductive
    type or a sort, and [s] and [s'] differ. *)
| nfUp (s s' : sort) (code : normal_form).

Fixpoint normal_instance (u : Instance.t) : normal_form :=
  match u with
  | [] => nfNil
  | l :: u => nfCons (nfUniverse l) (normal_instance u)
  end.

(** Universe expressions are compared modulo the ambient constraints, not
    as raw syntax. Otherwise even two equal universe expressions, or two
    instances identified by a constraint, could spuriously block a match. *)
Definition normal_universe_eqb (phi : UnivConstraintSet.t) : Universe.t -> Universe.t -> bool :=
  let compare := eq_universe_dec phi in
  fun u v => if compare u v then true else false.

Definition normal_sort_eqb (phi : UnivConstraintSet.t) : sort -> sort -> bool :=
  let compare := @eq_sort_dec phi in
  fun s t => if compare s t then true else false.

Definition prim_string_eqb (x y : PrimString.string) : bool :=
  match PrimString.compare x y with Eq => true | _ => false end.

Lemma prim_string_eqb_spec x y : prim_string_eqb x y = true <-> x = y.
Proof.
  unfold prim_string_eqb. split.
  - intro h. apply PString.compare_eq_correct.
    destruct (PrimString.compare x y); congruence.
  - intros ->. now rewrite PString.compare_refl.
Qed.

Lemma prim_string_eqb_refl x : prim_string_eqb x x = true.
Proof. now apply prim_string_eqb_spec. Qed.

Fixpoint normal_form_eqb (phi : UnivConstraintSet.t) (x y : normal_form) : bool :=
  match x, y with
  | nfProof a, nfProof b => normal_form_eqb phi a b
  | nfRel i, nfRel j => eqb i j
  | nfSort s, nfSort t => normal_sort_eqb phi s t
  | nfProd r sa sb a b, nfProd r' sa' sb' a' b' =>
      eqb r r' && normal_sort_eqb phi sa sa' && normal_sort_eqb phi sb sb'
        && normal_form_eqb phi a a' && normal_form_eqb phi b b'
  | nfLambda r sa sb a b t, nfLambda r' sa' sb' a' b' t' =>
      eqb r r' && normal_sort_eqb phi sa sa' && normal_sort_eqb phi sb sb'
        && normal_form_eqb phi a a' && normal_form_eqb phi b b'
        && normal_form_eqb phi t t'
  | nfConst c u, nfConst c' u' => eqb c c' && normal_form_eqb phi u u'
  | nfInd i u a, nfInd i' u' a' =>
      eqb i i' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
  | nfConstruct i k u a, nfConstruct i' k' u' a' =>
      eqb i i' && eqb k k' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
  | nfApp r sa sb f a b t, nfApp r' sa' sb' f' a' b' t' =>
      eqb r r' && normal_sort_eqb phi sa sa' && normal_sort_eqb phi sb sb'
        && normal_form_eqb phi f f' && normal_form_eqb phi a a'
        && normal_form_eqb phi b b' && normal_form_eqb phi t t'
  | nfCase i n r s u a ctx p bs c ts, nfCase i' n' r' s' u' a' ctx' p' bs' c' ts' =>
      eqb i i' && eqb n n' && eqb r r' && normal_sort_eqb phi s s'
        && normal_form_eqb phi u u'
        && normal_form_eqb phi a a' && normal_form_eqb phi ctx ctx'
        && normal_form_eqb phi p p' && normal_form_eqb phi bs bs'
        && normal_form_eqb phi c c' && normal_form_eqb phi ts ts'
  | nfProj p u a s c, nfProj p' u' a' s' c' =>
      eqb p p' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
        && normal_sort_eqb phi s s' && normal_form_eqb phi c c'
  | nfFix i ds a, nfFix i' ds' a'
  | nfCoFix i ds a, nfCoFix i' ds' a' =>
      eqb i i' && normal_form_eqb phi ds ds' && normal_form_eqb phi a a'
  | nfMfix r i s a b, nfMfix r' i' s' a' b' =>
      eqb r r' && eqb i i' && normal_sort_eqb phi s s'
        && normal_form_eqb phi a a' && normal_form_eqb phi b b'
  | nfBranch ctx a t, nfBranch ctx' a' t' =>
      normal_form_eqb phi ctx ctx' && normal_form_eqb phi a a'
        && normal_form_eqb phi t t'
  | nfAssum r s a, nfAssum r' s' a' =>
      eqb r r' && normal_sort_eqb phi s s' && normal_form_eqb phi a a'
  | nfDef r s a t, nfDef r' s' a' t' =>
      eqb r r' && normal_sort_eqb phi s s'
        && normal_form_eqb phi a a' && normal_form_eqb phi t t'
  | nfUniverse u, nfUniverse v => normal_universe_eqb phi u v
  | nfPrimInt i, nfPrimInt j => eqb i j
  | nfPrimFloat f, nfPrimFloat g => eqb f g
  | nfPrimString x, nfPrimString y => prim_string_eqb x y
  | nfPrimArray u a d v, nfPrimArray u' a' d' v' =>
      normal_form_eqb phi u u' && normal_form_eqb phi a a'
        && normal_form_eqb phi d d' && normal_form_eqb phi v v'
  | nfArg r sa sb a b t, nfArg r' sa' sb' a' b' t' =>
      eqb r r' && normal_sort_eqb phi sa sa' && normal_sort_eqb phi sb sb'
        && normal_form_eqb phi a a' && normal_form_eqb phi b b'
        && normal_form_eqb phi t t'
  | nfNil, nfNil => true
  | nfCons a b, nfCons a' b' => normal_form_eqb phi a a' && normal_form_eqb phi b b'
  | nfUp s s' a, nfUp t t' b =>
      normal_sort_eqb phi s t && normal_sort_eqb phi s' t' && normal_form_eqb phi a b
  | _, _ => false
  end.

Definition normal_form_eq phi x y : Prop := normal_form_eqb phi x y = true.

Definition normal_form_eq_dec phi x y :
  {normal_form_eq phi x y} + {~ normal_form_eq phi x y}.
Proof.
  unfold normal_form_eq. destruct (normal_form_eqb phi x y) eqn:e.
  - left. reflexivity.
  - right. discriminate.
Defined.

Lemma normal_universe_eqb_spec phi u v :
  normal_universe_eqb phi u v = true <-> eq_universe phi u v.
Proof.
  unfold normal_universe_eqb. destruct (eq_universe_dec phi u v) as [h|h]; split.
  - intros _. exact h.
  - intros _. reflexivity.
  - discriminate.
  - intro e. contradiction.
Qed.

Lemma normal_sort_eqb_spec phi s t :
  normal_sort_eqb phi s t = true <-> eq_sort phi s t.
Proof.
  unfold normal_sort_eqb. destruct (@eq_sort_dec phi s t) as [h|h]; split.
  - intros _. exact h.
  - intros _. reflexivity.
  - discriminate.
  - intro e. contradiction.
Qed.

Lemma normal_sort_eqb_refl phi s : normal_sort_eqb phi s s = true.
Proof. apply normal_sort_eqb_spec. reflexivity. Qed.

Lemma normal_sort_eqb_sym phi s t :
  normal_sort_eqb phi s t = true -> normal_sort_eqb phi t s = true.
Proof. rw !normal_sort_eqb_spec. intro e. now symmetry. Qed.

Lemma normal_sort_eqb_trans phi s t v :
  normal_sort_eqb phi s t = true -> normal_sort_eqb phi t v = true ->
  normal_sort_eqb phi s v = true.
Proof. rw !normal_sort_eqb_spec. intros e e'. now transitivity t. Qed.

Lemma normal_form_eqb_refl phi x : normal_form_eqb phi x x = true.
Proof.
  induction x; cbn;
    repeat match goal with h : _ = true |- _ => rw h end;
    rw ?eqb_refl;
    repeat match goal with
    | |- context [normal_sort_eqb ?p ?s ?s] => rw (normal_sort_eqb_refl p s)
    | |- context [normal_universe_eqb ?p ?u ?u] =>
        rw (normal_universe_eqb_spec p u u); reflexivity
    | |- context [prim_string_eqb ?x ?x] => rw (prim_string_eqb_refl x)
    end;
    reflexivity.
Qed.

(** Comparison of two normal types as types of the same elements: explicit
    lifts are erased at the top and in product codomains, where a lift on a
    product moves to, and codomain sorts are compared by relevance only. *)
Fixpoint normal_type_el_eqb (phi : UnivConstraintSet.t) (x : normal_form) {struct x}
    : normal_form -> bool :=
  match x with
  | nfUp _ _ x' => normal_type_el_eqb phi x'
  | nfProd r sa sb a b =>
      fix go y :=
        match y with
        | nfUp _ _ y' => go y'
        | nfProd r' sa' sb' a' b' =>
            eqb r r' && normal_sort_eqb phi sa sa'
              && eqb (relevance_of_sort sb) (relevance_of_sort sb')
              && normal_form_eqb phi a a' && normal_type_el_eqb phi b b'
        | _ => false
        end
  | x =>
      fix go y :=
        match y with
        | nfUp _ _ y' => go y'
        | y => normal_form_eqb phi x y
        end
  end.

Lemma normal_type_el_eqb_up_r phi x s s' y :
  normal_type_el_eqb phi x (nfUp s s' y) = normal_type_el_eqb phi x y.
Proof. induction x in y |- *; cbn; try reflexivity. apply IHx. Qed.

Lemma normal_type_el_eqb_refl phi x : normal_type_el_eqb phi x x = true.
Proof.
  induction x; cbn [normal_type_el_eqb].
  all: first [ rw normal_type_el_eqb_up_r; assumption
             | exact (normal_form_eqb_refl _ _)
             | idtac ].
  all: cbn; rw ?eqb_refl ?normal_sort_eqb_refl ?normal_form_eqb_refl;
    repeat match goal with h : normal_type_el_eqb _ ?b ?b = true |- _ => rw h end;
    reflexivity.
Qed.

(** Elimination permission also covers index-determined data. The projection
    reconstruction used by guarded singleton reduction requires proof fields. *)
Definition normal_case_guard phi cd left right : bool :=
  constructor_fields_are_proofs cd && normal_form_eqb phi left right.

Lemma normal_case_guard_true phi cd left right :
  normal_case_guard phi cd left right = true ->
  constructor_fields_are_proofs cd = true /\ normal_form_eqb phi left right = true.
Proof. exact (proj1 (andb_true_iff _ _)). Qed.

Lemma normal_case_guard_fields phi cd left right :
  normal_case_guard phi cd left right = true -> constructor_fields_are_proofs cd = true.
Proof. intro guard. exact (proj1 (normal_case_guard_true _ _ _ _ guard)). Qed.

Lemma normal_case_guard_comparison phi cd left right :
  normal_case_guard phi cd left right = true -> normal_form_eqb phi left right = true.
Proof. intro guard. exact (proj2 (normal_case_guard_true _ _ _ _ guard)). Qed.

Lemma normal_case_guard_intro phi cd left right :
  constructor_fields_are_proofs cd = true -> normal_form_eqb phi left right = true ->
  normal_case_guard phi cd left right = true.
Proof. intros fields equal. unfold normal_case_guard. now rw fields equal. Qed.

Lemma normal_case_guard_compat phi cd cd' left right left' right' :
  constructor_fields_are_proofs cd = constructor_fields_are_proofs cd' ->
  normal_form_eqb phi left right = normal_form_eqb phi left' right' ->
  normal_case_guard phi cd left right = normal_case_guard phi cd' left' right'.
Proof. intros fields equal. unfold normal_case_guard. now rw fields equal. Qed.
