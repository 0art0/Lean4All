(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEraseAnnotations PCUICEquality.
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
| nfUp (s s' : sort) (code : normal_form)
(** A node of an inductive block with a variance and a movable telescope
    (TO_REVIEW note 127), possibly under a stuck lift: [s] is the sort the
    node, or its lift, is typed at; the instance is masked at the irrelevant
    positions; the argument of a sort entry of the declared telescope is
    wrapped in [nfEl]. *)
| nfIndV (name : inductive) (s : sort) (instance arguments : normal_form)
(** The argument of a sort entry of a variance block: a type at sort [s],
    compared as a type of the same elements. *)
| nfEl (s : sort) (code : normal_form)
(* A family of types over a variable, as an argument of a node of a cumulative
   block: the form of the family applied to the variable, compared up to
   lifts (TO_REVIEW note 127). *)
| nfElFam (s : sort) (body : normal_form).

Fixpoint normal_instance (u : Instance.t) : normal_form :=
  match u with
  | [] => nfNil
  | l :: u => nfCons (nfUniverse l) (normal_instance u)
  end.

(** The instance of a node of a variance block: the irrelevant positions
    are masked, so two instances that differ there have one form. *)
Fixpoint masked_instance (v : list Variance.t) (u : Instance.t) : normal_form :=
  match u with
  | [] => nfNil
  | l :: u =>
      match v with
      | Variance.Irrelevant :: v => nfCons nfNil (masked_instance v u)
      | _ :: v => nfCons (nfUniverse l) (masked_instance v u)
      | [] => nfCons (nfUniverse l) (masked_instance [] u)
      end
  end.

(** The instance of a constructor of a variance block.  The leading [nfNil]
    keeps this form apart from [normal_instance u] whatever the variance, so
    a constructor form tells which of the two constructor rules made it
    (TO_REVIEW note 132). *)
Definition ctor_mask (v : list Variance.t) (u : Instance.t) : normal_form :=
  nfCons nfNil (masked_instance v u).

Lemma normal_instance_not_ctor_mask u v u' : normal_instance u <> ctor_mask v u'.
Proof. destruct u; discriminate. Qed.

(** Refutes an equation between a constructor form at a plain instance and
    one at the tagged instance of a cumulative block. *)
Ltac ctor_mask_absurd :=
  exfalso;
  match goal with
  | H : nfConstruct _ _ _ _ = nfConstruct _ _ (ctor_mask _ _) _ |- _ =>
      injection H; intros; eapply normal_instance_not_ctor_mask; eassumption
  | H : nfConstruct _ _ (ctor_mask _ _) _ = nfConstruct _ _ _ _ |- _ =>
      injection H; intros; eapply normal_instance_not_ctor_mask;
      symmetry; eassumption
  end.

(** The forms of the fields of a constructor: the first [k] components of
    the forms of its arguments, those of the parameters, are dropped. *)
Fixpoint nf_skipn (k : nat) (n : normal_form) : normal_form :=
  match k, n with
  | S k, nfCons _ n => nf_skipn k n
  | _, _ => n
  end.

(** The arguments of a node of a variance block: the form of the argument of
    a sort entry [tSort l] of the declared telescope is wrapped in [nfEl] at
    the entry's sort (TO_REVIEW note 127).  A movable telescope has no let
    entry, so forms and entries are aligned. *)
(** The form of an argument of a node of a cumulative block, by the lift
    core of the declared type of its entry. *)
Definition el_arg (u : Instance.t) (ty : term) (a : normal_form) : normal_form :=
  match up_core ty with
  | tSort l => nfEl (subst_instance_sort u l) a
  | tProd _ _ _ D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      match a with
      | nfLambda _ _ _ _ _ body => nfElFam (subst_instance_sort u l) body
      | _ => a
      end
    | _, _ => a
    end
  | _ => a
  end.

Fixpoint el_args (u : Instance.t) (tel : context) (n : normal_form) : normal_form :=
  match tel, n with
  | d :: tel, nfCons a n =>
      nfCons (el_arg u d.(decl_type) a) (el_args u tel n)
  | _, _ => n
  end.

Definition ind_declared_telescope (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : context :=
  List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)).

(** The form of a stuck lift.  A lift over a node of a variance block is the
    node at the upper sort ([conv_up_Ind]), so it keeps the node's form at
    the target sort; any other stuck lift is recorded as a lift. *)
Definition nf_up (s s' : sort) (n : normal_form) : normal_form :=
  match n with
  | nfIndV i _ m a => nfIndV i s' m a
  | n => nfUp s s' n
  end.

Ltac nf_up_absurd :=
  match goal with
  | H : nf_up _ _ ?n = _ |- _ => destruct n; discriminate H
  | H : _ = nf_up _ _ ?n |- _ => destruct n; discriminate H
  end.

Lemma nf_up_indV_inv s s' n i S m a :
  nf_up s s' n = nfIndV i S m a -> ∑ s0, n = nfIndV i s0 m a /\ s' = S.
Proof.
  destruct n; cbn [nf_up]; intro h; try discriminate h.
  injection h as -> -> -> ->. eexists; split; reflexivity.
Qed.

Definition nf_is_indV_pre (n : normal_form) : bool :=
  match n with nfIndV _ _ _ _ => true | _ => false end.

Lemma nf_up_nfUp_inv s s' n t t' m :
  nf_up s s' n = nfUp t t' m -> (s = t /\ s' = t' /\ n = m) /\ nf_is_indV_pre n = false.
Proof.
  destruct n; cbn [nf_up]; intro h; try discriminate h.
  all: injection h as -> -> <-; repeat split; reflexivity.
Qed.

Definition nf_is_indV (n : normal_form) : bool :=
  match n with nfIndV _ _ _ _ => true | _ => false end.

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

(** Comparison of two normal types as types of the same elements: explicit
    lifts are erased at the top and in product domains and codomains, where
    a lift on a product moves to (conv_up_Prod, conv_up_dom), and
    intermediate domain and codomain sorts are compared by relevance only.  Each side carries the sort its current form is typed at: it starts
    at the given sort, becomes the lift's inner sort under [nfUp] and the
    codomain sort under [nfProd], and the two carried sorts are compared when
    both walks reach a core form (neither a lift nor a product).  This is what
    lets a chain between the two types be built through a common upper sort.
    It is parametrized by the comparison [eqf] used for every other subform,
    so that [normal_form_eqb] can use it for the domains and codomains of
    product, lambda and application nodes, whose annotations may differ by
    lift placement (TO_REVIEW note 37); the
    comparison proper is [normal_type_el_eqb] below. *)
Fixpoint el_gen (eqf : normal_form -> normal_form -> bool)
    (phi : UnivConstraintSet.t) (sx : sort) (x : normal_form) {struct x}
    : sort -> normal_form -> bool :=
  match x with
  | nfUp s _ x' => el_gen eqf phi s x'
  | nfProd r sa sb a b =>
      fix go sy y :=
        match y with
        | nfUp s _ y' => go s y'
        | nfProd r' sa' sb' a' b' =>
            eqb r r' && eqb (relevance_of_sort sa) (relevance_of_sort sa')
              && eqb (relevance_of_sort sb) (relevance_of_sort sb')
              && el_gen eqf phi sa a sa' a' && el_gen eqf phi sb b sb' b'
        | _ => false
        end
  | nfIndV i _ m a =>
      (* Two nodes of a variance block with equal masked instances and
         arguments are types of the same elements at any two sorts
         ([conv_up_Ind], TO_REVIEW note 127). *)
      fix go sy y :=
        match y with
        | nfUp s _ y' => go s y'
        | nfIndV i' _ m' a' => eqb i i' && eqf m m' && eqf a a'
        | _ => false
        end
  | x =>
      fix go sy y :=
        match y with
        | nfUp s _ y' => go s y'
        | y => normal_sort_eqb phi sx sy && eqf x y
        end
  end.

(** The branches and the irrelevant case tests of a match are typed at the
    sort of its predicate, so two matches whose returns differ by a lift
    ([conv_case_up]) compare their branch and test types with [el_gen] at
    the two predicate sorts (TO_REVIEW note 37).  Contexts and bodies are
    compared with [eqf], and so are forms of any other shape. *)
Fixpoint branches_el_gen (eqf : normal_form -> normal_form -> bool)
    (phi : UnivConstraintSet.t) (sx : sort) (x : normal_form) {struct x}
    : sort -> normal_form -> bool :=
  fun sy y =>
  match x, y with
  | nfCons h xs, nfCons h' ys =>
      match h, h' with
      | nfBranch ctx a t, nfBranch ctx' a' t' =>
          eqf ctx ctx' && el_gen eqf phi sx a sy a' && eqf t t'
      | _, _ => eqf h h'
      end && branches_el_gen eqf phi sx xs sy ys
  | _, _ => eqf x y
  end.

(** One entry of [branches_el_gen]. *)
Definition branch_el_gen (eqf : normal_form -> normal_form -> bool)
    (phi : UnivConstraintSet.t) (sx : sort) (x : normal_form) (sy : sort)
    (y : normal_form) : bool :=
  match x, y with
  | nfBranch ctx a t, nfBranch ctx' a' t' =>
      eqf ctx ctx' && el_gen eqf phi sx a sy a' && eqf t t'
  | _, _ => eqf x y
  end.

Lemma branches_el_gen_cons eqf phi sx h xs sy h' ys :
  branches_el_gen eqf phi sx (nfCons h xs) sy (nfCons h' ys)
  = branch_el_gen eqf phi sx h sy h' && branches_el_gen eqf phi sx xs sy ys.
Proof. destruct h, h'; reflexivity. Qed.

Fixpoint list_el_gen (eqf : normal_form -> normal_form -> bool)
    (phi : UnivConstraintSet.t) (sx : sort) (x : normal_form) {struct x}
    : sort -> normal_form -> bool :=
  fun sy y =>
  match x, y with
  | nfCons a xs, nfCons a' ys =>
      el_gen eqf phi sx a sy a' && list_el_gen eqf phi sx xs sy ys
  | _, _ => eqf x y
  end.

Definition nf_is_branch (x : normal_form) : bool :=
  match x with nfBranch _ _ _ => true | _ => false end.

Definition nf_is_cons (x : normal_form) : bool :=
  match x with nfCons _ _ => true | _ => false end.

Lemma branch_el_gen_other_l eqf phi sx x sy y :
  nf_is_branch x = false -> branch_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try discriminate; reflexivity. Qed.

Lemma branch_el_gen_other_r eqf phi sx x sy y :
  nf_is_branch y = false -> branch_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try reflexivity. destruct y; try discriminate; reflexivity. Qed.

Lemma branches_el_gen_other_l eqf phi sx x sy y :
  nf_is_cons x = false -> branches_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try discriminate; reflexivity. Qed.

Lemma branches_el_gen_other_r eqf phi sx x sy y :
  nf_is_cons y = false -> branches_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try reflexivity. destruct y; try discriminate; reflexivity. Qed.

Lemma list_el_gen_other_l eqf phi sx x sy y :
  nf_is_cons x = false -> list_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try discriminate; reflexivity. Qed.

Lemma list_el_gen_other_r eqf phi sx x sy y :
  nf_is_cons y = false -> list_el_gen eqf phi sx x sy y = eqf x y.
Proof. destruct x; try reflexivity. destruct y; try discriminate; reflexivity. Qed.

Fixpoint normal_form_eqb (phi : UnivConstraintSet.t) (x y : normal_form) : bool :=
  match x, y with
  | nfProof a, nfProof b => normal_form_eqb phi a b
  | nfRel i, nfRel j => eqb i j
  | nfSort s, nfSort t => normal_sort_eqb phi s t
  | nfProd r sa sb a b, nfProd r' sa' sb' a' b' =>
      (* Term-level products also agree on their own sort: a telescope spine
         records no argument type, so two products compared as arguments must
         sit at one sort for the comparison to be sound without assumptions
         (TO_REVIEW 1.12, note 23). *)
      eqb r r' && eqb (relevance_of_sort sa) (relevance_of_sort sa')
        && normal_sort_eqb phi (Sort.sort_of_product sa sb)
             (Sort.sort_of_product sa' sb')
        && eqb (relevance_of_sort sb) (relevance_of_sort sb')
        && el_gen (normal_form_eqb phi) phi sa a sa' a' && el_gen (normal_form_eqb phi) phi sb b sb' b'
  | nfLambda r sa sb a b t, nfLambda r' sa' sb' a' b' t' =>
      eqb r r' && eqb (relevance_of_sort sa) (relevance_of_sort sa')
        && eqb (relevance_of_sort sb) (relevance_of_sort sb')
        && el_gen (normal_form_eqb phi) phi sa a sa' a' && el_gen (normal_form_eqb phi) phi sb b sb' b'
        && normal_form_eqb phi t t'
  | nfConst c u, nfConst c' u' => eqb c c' && normal_form_eqb phi u u'
  | nfInd i u a, nfInd i' u' a' =>
      eqb i i' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
  | nfConstruct i k u a, nfConstruct i' k' u' a' =>
      eqb i i' && eqb k k' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
  | nfApp r sa sb f a b t, nfApp r' sa' sb' f' a' b' t' =>
      eqb r r' && eqb (relevance_of_sort sa) (relevance_of_sort sa')
        && eqb (relevance_of_sort sb) (relevance_of_sort sb')
        && normal_form_eqb phi f f' && el_gen (normal_form_eqb phi) phi sa a sa' a'
        && el_gen (normal_form_eqb phi) phi sb b sb' b' && normal_form_eqb phi t t'
  | nfCase i n r s u a ctx p bs c ts, nfCase i' n' r' s' u' a' ctx' p' bs' c' ts' =>
      (* The predicate sorts agree by relevance and the return, branch and
         test types are compared up to lifts ([conv_case_up], TO_REVIEW
         note 37). *)
      eqb i i' && eqb n n' && eqb r r'
        && eqb (relevance_of_sort s) (relevance_of_sort s')
        && normal_form_eqb phi u u'
        && normal_form_eqb phi a a' && normal_form_eqb phi ctx ctx'
        && el_gen (normal_form_eqb phi) phi s p s' p'
        && branches_el_gen (normal_form_eqb phi) phi s bs s' bs'
        && normal_form_eqb phi c c' && list_el_gen (normal_form_eqb phi) phi s ts s' ts'
  | nfProj p u a s c, nfProj p' u' a' s' c' =>
      eqb p p' && normal_form_eqb phi u u' && normal_form_eqb phi a a'
        && normal_sort_eqb phi s s' && normal_form_eqb phi c c'
  | nfFix i ds a, nfFix i' ds' a'
  | nfCoFix i ds a, nfCoFix i' ds' a' =>
      eqb i i' && normal_form_eqb phi ds ds' && normal_form_eqb phi a a'
  | nfMfix r i s a b, nfMfix r' i' s' a' b' =>
      (* Block types are compared up to lifts ([conv_fix_up]). *)
      eqb r r' && eqb i i' && eqb (relevance_of_sort s) (relevance_of_sort s')
        && el_gen (normal_form_eqb phi) phi s a s' a' && normal_form_eqb phi b b'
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
      eqb r r' && eqb (relevance_of_sort sa) (relevance_of_sort sa')
        && eqb (relevance_of_sort sb) (relevance_of_sort sb')
        && el_gen (normal_form_eqb phi) phi sa a sa' a' && el_gen (normal_form_eqb phi) phi sb b sb' b'
        && normal_form_eqb phi t t'
  | nfNil, nfNil => true
  | nfCons a b, nfCons a' b' => normal_form_eqb phi a a' && normal_form_eqb phi b b'
  | nfUp s s' a, nfUp t t' b =>
      normal_sort_eqb phi s t && normal_sort_eqb phi s' t' && normal_form_eqb phi a b
  | nfIndV i s u a, nfIndV i' s' u' a' =>
      eqb i i' && normal_sort_eqb phi s s' && normal_form_eqb phi u u'
        && normal_form_eqb phi a a'
  | nfEl s a, nfEl s' a' => el_gen (normal_form_eqb phi) phi s a s' a'
  | nfElFam s a, nfElFam s' a' => el_gen (normal_form_eqb phi) phi s a s' a'
  | _, _ => false
  end.

Notation normal_type_el_eqb phi := (el_gen (normal_form_eqb phi) phi).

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

Fixpoint nf_strip_up (n : normal_form) : normal_form :=
  match n with nfUp _ _ n' => nf_strip_up n' | n => n end.

(** The sort [el_gen] carries when it reaches [nf_strip_up n], starting at
    [s]: the inner sort of the innermost lift, or [s] without a lift. *)
Fixpoint nf_core_sort (s : sort) (n : normal_form) : sort :=
  match n with nfUp s' _ n' => nf_core_sort s' n' | _ => s end.

(** The forms [el_gen] compares with [eqf] after erasing the lifts of the
    other side: neither a lift nor a product. *)
Definition nf_el_core (x : normal_form) : bool :=
  match x with
  | nfUp _ _ _ | nfProd _ _ _ _ _ | nfIndV _ _ _ _ => false
  | _ => true
  end.

Lemma nf_strip_up_not_up n s s' m : nf_strip_up n <> nfUp s s' m.
Proof. induction n; cbn; try discriminate. exact IHn. Qed.

Lemma el_gen_up_r eqf phi sx x sy s s' y :
  el_gen eqf phi sx x sy (nfUp s s' y) = el_gen eqf phi sx x s y.
Proof. induction x in sx, y |- *; cbn; try reflexivity. apply IHx. Qed.

(** The form of a stuck lift is read by [el_gen] as its body at the inner
    sort, on either side. *)
Lemma el_gen_nf_up_l eqf phi sx s s' x :
  el_gen eqf phi sx (nf_up s s' x) = el_gen eqf phi s x.
Proof. destruct x; reflexivity. Qed.

Lemma el_gen_strip_r eqf phi sx x sy y :
  el_gen eqf phi sx x sy y = el_gen eqf phi sx x (nf_core_sort sy y) (nf_strip_up y).
Proof.
  induction y in sy |- *; cbn [nf_strip_up nf_core_sort]; try reflexivity.
  rw el_gen_up_r. exact (IHy _).
Qed.

Lemma el_gen_strip_l eqf phi sx x sy y :
  el_gen eqf phi sx x sy y = el_gen eqf phi (nf_core_sort sx x) (nf_strip_up x) sy y.
Proof.
  induction x in sx |- *; cbn [nf_strip_up nf_core_sort el_gen]; try reflexivity.
  exact (IHx _).
Qed.

Lemma el_gen_generic eqf phi sx x sy y : nf_el_core x = true ->
  el_gen eqf phi sx x sy y
  = normal_sort_eqb phi sx (nf_core_sort sy y) && eqf x (nf_strip_up y).
Proof.
  intro hx. induction y in sy |- *; destruct x; cbn in hx |- *; try discriminate;
    try reflexivity.
  all: exact (IHy _).
Qed.

Lemma el_gen_prod_inv eqf phi sx r sa sb a b sy y :
  el_gen eqf phi sx (nfProd r sa sb a b) sy y = true ->
  ∑ sa' sb' a' b', (nf_strip_up y = nfProd r sa' sb' a' b') ×
    (eqb (relevance_of_sort sa) (relevance_of_sort sa') = true) ×
    (eqb (relevance_of_sort sb) (relevance_of_sort sb') = true) ×
    (el_gen eqf phi sa a sa' a' = true) × (el_gen eqf phi sb b sb' b' = true).
Proof.
  induction y in sy |- *; cbn [el_gen nf_strip_up]; intro h; try discriminate.
  - repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    match goal with h : eqb r _ = true |- _ => apply eqb_eq in h; subst end.
    eexists _, _, _, _. repeat split; eassumption.
  - exact (IHy _ h).
Qed.

Lemma el_gen_prod_intro eqf phi sx r sa sb a b sy y sa' sb' a' b' :
  nf_strip_up y = nfProd r sa' sb' a' b' ->
  eqb (relevance_of_sort sa) (relevance_of_sort sa') = true ->
  eqb (relevance_of_sort sb) (relevance_of_sort sb') = true ->
  el_gen eqf phi sa a sa' a' = true -> el_gen eqf phi sb b sb' b' = true ->
  el_gen eqf phi sx (nfProd r sa sb a b) sy y = true.
Proof.
  intros e h1 h2 h3 h4. rw el_gen_strip_r e. cbn [el_gen].
  rw eqb_refl h1 h2 h3 h4. reflexivity.
Qed.

Lemma el_gen_indV_inv eqf phi sx i s m a sy y :
  el_gen eqf phi sx (nfIndV i s m a) sy y = true ->
  ∑ s' m' a', (nf_strip_up y = nfIndV i s' m' a') ×
    (eqf m m' = true) × (eqf a a' = true).
Proof.
  induction y in sy |- *; cbn [el_gen nf_strip_up]; intro h; try discriminate.
  - exact (IHy _ h).
  - repeat match goal with h : (_ && _) = true |- _ =>
      apply andb_true_iff in h; destruct h end.
    match goal with h : eqb i _ = true |- _ => apply eqb_eq in h; subst end.
    eexists _, _, _. repeat split; eassumption.
Qed.

Lemma el_gen_indV_intro eqf phi sx i s m a sy y s' m' a' :
  nf_strip_up y = nfIndV i s' m' a' ->
  eqf m m' = true -> eqf a a' = true ->
  el_gen eqf phi sx (nfIndV i s m a) sy y = true.
Proof.
  intros e h1 h2. rw el_gen_strip_r e. cbn [el_gen].
  rw eqb_refl h1 h2. reflexivity.
Qed.

(** Strictly equal forms at equal sorts compare equal up to lifts. *)
Lemma el_gen_nf_up_r phi sx x sy s s' y :
  normal_type_el_eqb phi sx x sy (nf_up s s' y) = normal_type_el_eqb phi sx x s y.
Proof.
  destruct y; cbn [nf_up]; try apply el_gen_up_r.
  induction x in sx |- *; cbn; rewrite ?andb_false_r; try reflexivity. apply IHx.
Qed.

Lemma normal_form_eqb_el phi x : forall y sx sy,
  normal_form_eqb phi x y = true -> normal_sort_eqb phi sx sy = true ->
  normal_type_el_eqb phi sx x sy y = true.
Proof.
  induction x; intros y sx sy h hs; destruct y; cbn [normal_form_eqb] in h;
    try discriminate h.
  all: try (match goal with |- el_gen _ _ _ ?x _ ?y = true =>
      rewrite (el_gen_generic _ _ _ x _ y eq_refl) end;
    cbn [nf_core_sort nf_strip_up];
    apply andb_true_iff; split; [exact hs|exact h]).
  - apply andb_true_iff in h; destruct h as [h e5].
    apply andb_true_iff in h; destruct h as [h e4].
    apply andb_true_iff in h; destruct h as [h e3].
    apply andb_true_iff in h; destruct h as [h _].
    apply andb_true_iff in h; destruct h as [e1 e2].
    cbn [el_gen]. rw e1 e2 e3 e4 e5. reflexivity.
  - apply andb_true_iff in h; destruct h as [h1 h2].
    apply andb_true_iff in h1; destruct h1 as [h1 _].
    cbn [el_gen]. rw el_gen_up_r.
    exact (IHx _ _ _ h2 h1).
  - (* a variance node: the el comparison drops the sort *)
    apply andb_true_iff in h; destruct h as [h e4].
    apply andb_true_iff in h; destruct h as [h e3].
    apply andb_true_iff in h; destruct h as [e1 _].
    cbn [el_gen]. rw e1 e3 e4. reflexivity.
Qed.

Lemma branches_el_gen_of_eqb phi x : forall y sx sy,
  normal_form_eqb phi x y = true -> normal_sort_eqb phi sx sy = true ->
  branches_el_gen (normal_form_eqb phi) phi sx x sy y = true.
Proof.
  induction x; intros y sx sy h hs; destruct y; try exact h.
  rw branches_el_gen_cons.
  cbn [normal_form_eqb] in h. apply andb_true_iff in h; destruct h as [h e4].
  rw (IHx2 _ _ _ e4 hs) andb_true_r.
  destruct x1; try exact h. destruct y1; try exact h.
  cbn [normal_form_eqb] in h.
  apply andb_true_iff in h; destruct h as [h e3].
  apply andb_true_iff in h; destruct h as [e1 e2].
  cbn [branch_el_gen]. rw e1 e3 (normal_form_eqb_el _ _ _ _ _ e2 hs). reflexivity.
Qed.

Lemma list_el_gen_of_eqb phi x : forall y sx sy,
  normal_form_eqb phi x y = true -> normal_sort_eqb phi sx sy = true ->
  list_el_gen (normal_form_eqb phi) phi sx x sy y = true.
Proof.
  induction x; intros y sx sy h hs; cbn [list_el_gen]; try exact h.
  destruct y; try exact h. cbn [normal_form_eqb] in h.
  apply andb_true_iff in h; destruct h as [e1 e2].
  rw (normal_form_eqb_el _ _ _ _ _ e1 hs) (IHx2 _ _ _ e2 hs). reflexivity.
Qed.

Lemma normal_form_eqb_refl_both phi x :
  (normal_form_eqb phi x x = true) × (forall s, normal_type_el_eqb phi s x s x = true).
Proof.
  induction x;
    repeat match goal with h : _ × _ |- _ => destruct h end.
  all: match goal with |- (normal_form_eqb _ ?x _ = true) × _ =>
    assert (c1 : normal_form_eqb phi x x = true) end.
  all: try (cbn [normal_form_eqb];
    repeat match goal with h : _ = true |- _ => rw h end;
    repeat match goal with h : forall s, el_gen _ _ s _ s _ = true |- _ => rw h end;
    rw ?eqb_refl;
    repeat match goal with
    | |- context [normal_sort_eqb ?p ?s ?s] => rw (normal_sort_eqb_refl p s)
    | |- context [normal_universe_eqb ?p ?u ?u] =>
        rw (normal_universe_eqb_spec p u u); reflexivity
    | |- context [prim_string_eqb ?x ?x] => rw (prim_string_eqb_refl x)
    | h : normal_form_eqb ?p ?x ?x = true
      |- context [branches_el_gen _ _ ?s ?x ?s ?x] =>
        rw (branches_el_gen_of_eqb p x x s s h (normal_sort_eqb_refl p s))
    | h : normal_form_eqb ?p ?x ?x = true
      |- context [list_el_gen _ _ ?s ?x ?s ?x] =>
        rw (list_el_gen_of_eqb p x x s s h (normal_sort_eqb_refl p s))
    end;
    reflexivity).
  all: split; [exact c1|]; intro s0.
  all: first
    [ cbn [el_gen]; rw el_gen_up_r; auto
    | cbn [el_gen]; rw ?eqb_refl ?normal_sort_eqb_refl;
      repeat match goal with h : _ = true |- _ => rw h end;
      repeat match goal with h : forall s, el_gen _ _ s _ s _ = true |- _ => rw h end;
      reflexivity
    | rewrite el_gen_generic; [|reflexivity]; cbn [nf_core_sort nf_strip_up];
      rw normal_sort_eqb_refl c1; reflexivity ].
Qed.

Lemma normal_form_eqb_refl phi x : normal_form_eqb phi x x = true.
Proof. exact (fst (normal_form_eqb_refl_both phi x)). Qed.

(** Wrapping the sort entries keeps equal argument forms equal. *)
Lemma el_arg_eqb phi u ty a b :
  normal_form_eqb phi a b = true ->
  normal_form_eqb phi (el_arg u ty a) (el_arg u ty b) = true.
Proof.
  intro h. unfold el_arg. destruct (up_core ty) as [| | | | | ? ? ? D C | | | | | | | | | | | | | ]; try exact h.
  - cbn [normal_form_eqb].
    exact (normal_form_eqb_el _ _ _ _ _ h (normal_sort_eqb_refl _ _)).
  - destruct (up_core D); try exact h. destruct (up_core C); try exact h.
    destruct a, b; try exact h; try discriminate h.
    cbn [normal_form_eqb] in h |- *.
    repeat (apply andb_true_iff in h as [h ?]).
    apply (normal_form_eqb_el _ _ _ _ _); [assumption|apply normal_sort_eqb_refl].
Qed.

Lemma el_args_eqb phi u tel n m :
  normal_form_eqb phi n m = true ->
  normal_form_eqb phi (el_args u tel n) (el_args u tel m) = true.
Proof.
  induction tel in n, m |- *; cbn [el_args]; [exact id|].
  destruct n, m; cbn [normal_form_eqb]; try exact id; try discriminate.
  intro h. apply andb_true_iff in h as [h1 h2].
  apply andb_true_iff; split; [|exact (IHtel _ _ h2)].
  exact (el_arg_eqb _ _ _ _ _ h1).
Qed.

Lemma nf_skipn_eqb phi k n m :
  normal_form_eqb phi n m = true ->
  normal_form_eqb phi (nf_skipn k n) (nf_skipn k m) = true.
Proof.
  induction k in n, m |- *; cbn [nf_skipn]; [exact id|].
  destruct n, m; cbn [normal_form_eqb]; try exact id; try discriminate.
  intro h. apply andb_true_iff in h as [_ h2]. exact (IHk _ _ h2).
Qed.

Lemma nf_up_eqb phi s s' n m :
  normal_form_eqb phi n m = true ->
  normal_form_eqb phi (nf_up s s' n) (nf_up s s' m) = true.
Proof.
  intro h.
  destruct n, m; cbn [nf_up normal_form_eqb] in h |- *; try discriminate h;
    rewrite ?normal_sort_eqb_refl; cbn [andb]; try exact h.
  repeat match goal with h : (_ && _) = true |- _ =>
    apply andb_true_iff in h; destruct h end.
  repeat (apply andb_true_iff; split); try assumption; try reflexivity.
Qed.

Lemma normal_type_el_eqb_up_r phi sx x sy s s' y :
  normal_type_el_eqb phi sx x sy (nfUp s s' y) = normal_type_el_eqb phi sx x s y.
Proof. apply el_gen_up_r. Qed.

Lemma normal_type_el_eqb_refl phi s x : normal_type_el_eqb phi s x s x = true.
Proof. exact (snd (normal_form_eqb_refl_both phi x) s). Qed.

Lemma normal_sort_eqb_relevance phi s t :
  normal_sort_eqb phi s t = true -> relevance_of_sort s = relevance_of_sort t.
Proof.
  rw normal_sort_eqb_spec. intro e. destruct s, t; cbn in e |- *; try contradiction;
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
