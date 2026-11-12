(* Distributed under the terms of the MIT license. *)
(** Injectivity and certified comparison interfaces.

    [DeepTypeCtorInjStatement] states constructor agreement for weak-head normal types.
    [NeutralAppInjStatement] states declarative injectivity of neutral applications.
    [DeclarativeNeutralInjectivity] also covers the other neutral heads,
    with no-confusion at positive result types.
    [CertifiedNeutralAppComparison] separately states equality of their
    certified normal forms. The latter is a completeness contract, rather
    than a declarative injectivity property. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICIndCommutation PCUICIndMovable.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Both endpoints are sorted at the index of the comparison. *)
Definition sconv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ  A B s : Type :=
  typing Σ Γ A (tSort s) × typing Σ Γ B (tSort s) ×
    convSpec0 typing Σ Γ  A B (tSort s).



Definition sconv_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) : typing Σ Γ A (tSort s) := h.1.
Definition sconv_right {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) : typing Σ Γ B (tSort s) := h.2.1.
Definition sconv_conv {cf : checker_flags} {gc : GuardChecker} {Σ Γ  A B s}
    (h : sconv Σ Γ  A B s) :
    convSpec0 typing Σ Γ  A B (tSort s) := h.2.2.

(** Arguments of two nodes of a movable cumulative block agree entry by
    entry along the DECLARED telescope (TO_REVIEW note 128): a sort entry by
    a chain, an arity entry by a chain at every argument, any other entry
    by a conversion.  [s] and [s'] are the earlier arguments of the two
    sides, most recent first. *)
Definition entry_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) (s s' : list term) (ty : term) (a a' : term) : Type :=
  match ty with
  | tSort _ => Chain Σ Γ a a'
  | tProd na sA sB (tRel j) (tSort l) =>
      forall x, typing Σ Γ x (nth j s (tRel 0)) ->
        Chain Σ Γ
          (tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
             (nth j s (tRel 0)) (tSort (subst_instance_sort u l)) a x)
          (tApp na (subst_instance_sort u' sA) (subst_instance_sort u' sB)
             (nth j s' (tRel 0)) (tSort (subst_instance_sort u' l)) a' x)
  | _ => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a a' T
  end.

Inductive args_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    (u u' : Instance.t) : list term -> list term -> context -> list term -> list term -> Type :=
| args_chain_nil s s' : args_chain Σ Γ u u' s s' [] [] []
| args_chain_cons s s' d tel a a' args args' :
    entry_chain Σ Γ u u' s s' d.(decl_type) a a' ->
    args_chain Σ Γ u u' (a :: s) (a' :: s') tel args args' ->
    args_chain Σ Γ u u' s s' (d :: tel) (a :: args) (a' :: args').
Derive Signature for args_chain.

Definition ind_args_chain {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context)
    mdecl idecl u u' (args args' : list term) : Type :=
  args_chain Σ Γ u u' [] []
    (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) args args'.

(** The two compared types are the two nodes, each possibly under one
    stuck lift.  No sort is recorded: where the two types convert, their
    sorts agree by [conv_sorts_agree], and two nodes related by a chain
    only may lie at different sorts. *)
Inductive lift_pair (X Y : term) : term -> term -> Type :=
| lift_pair_here : lift_pair X Y X Y
| lift_pair_left sa s' : lift_pair X Y (tUp sa s' X) Y
| lift_pair_right sb s' : lift_pair X Y X (tUp sb s' Y)
| lift_pair_both sa s' sb s'' : lift_pair X Y (tUp sa s' X) (tUp sb s'' Y).

(** Constructor agreement for sorts, products, inductives, neutrals and
    stuck lifts.
    Product sorts are compared, and inductive arguments are compared along
    the declared telescope. *)
Inductive deep_type_ctor_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Γ : context)  : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> eq_sort Σ  s s' ->
    deep_type_ctor_agree Σ Γ  (tSort s) (tSort s')
(* The domain sorts, like the codomain sorts, only agree in relevance
   and the domains are related by a chain ([conv_up_dom], TO_REVIEW note
   37).  The codomain sorts only agree in relevance and the codomains are related by a chain under
   the left binder: a lift may sit on one codomain and not on the other
   ([conv_up_Prod]), as for [dna_app] (TO_REVIEW 1.12, notes 18 and 23). *)
| dtca_Prod na na' sA sA' sB sB' A A' B B' :
    eq_binder_annot na na' ->
    relevance_of_sort sA = relevance_of_sort sA' -> wf_sort Σ sA' ->
    relevance_of_sort sB = relevance_of_sort sB' -> wf_sort Σ sB' ->
    Chain Σ Γ A A' ->
    Chain  Σ (Γ ,, vass na sA A) B B' ->
    deep_type_ctor_agree Σ Γ
      (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| dtca_Ind i u u' args args' mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (eq_universe Σ ) u u' ->
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
    deep_type_ctor_agree Σ Γ  (tInd i u args) (tInd i u' args')
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    deep_type_ctor_agree Σ Γ  A B
(** Two stuck lifts: the sorts compare and the codes convert at the source
    sort.  A stuck lift is not neutral, so [dtca_ne] does not cover it. *)
| dtca_Up s s' t t' A A' :
    eq_sort Σ  s t -> wf_sort Σ t ->
    eq_sort Σ  s' t' -> wf_sort Σ t' ->
    sconv Σ Γ A A' s ->
    deep_type_ctor_agree Σ Γ  (tUp s s' A) (tUp t t' A')
(** Two instances of a block with a variance (TO_REVIEW notes 116.1, 118.4
    and 120.3): the instances agree outside the irrelevant positions, the
    arguments agree up to lifts ([args_chain]), and each side may sit under
    one stuck lift ([conv_up_Ind]).  Blocks with no variance have [dtca_Ind] only. *)
| dtca_Ind_irr i u u' args args' mdecl idecl v A B :
    declared_inductive Σ i mdecl idecl ->
    ind_var i mdecl idecl = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ind_args_chain Σ Γ mdecl idecl u u' args args' ->
    lift_pair (tInd i u args) (tInd i u' args') A B ->
    deep_type_ctor_agree Σ Γ A B.
Derive Signature for deep_type_ctor_agree.

(** Related sorted weak-head normal types have constructor agreement. *)
Definition DeepTypeCtorInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ  A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    convSpec0 typing Σ Γ  A B (tSort S) ->
    deep_type_ctor_agree Σ Γ  A B.

(** Convertible neutrals have equal certified forms when both inferred
    type sorts are relevant. The derivations may use different types.
    Relevance is read from their stored sorts; proof neutrals are excluded. *)
Definition DeepNeutralInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T n m Tx Ty sx sy,
    whne Σ Γ x -> whne Σ Γ y ->
    convSpec0 typing Σ Γ  x y T ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

(** Predicate and block agreement for neutral matches and fixpoints.  A
    match may store its return at a lifted sort ([conv_case_up]) and a
    block its types ([conv_fix_up], [conv_cofix_up]), so these compare the
    sorts by relevance and the returns and types by a [Chain], as [dna_app]
    compares the stored domains and codomains (TO_REVIEW note 37).  The other
    components keep the comparisons of [conv_predicate] and
    [conv_mfixpoint]. *)
Definition chain_predicate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (p p' : predicate term) ptel :=
  conv_ctx_inst (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
    Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices)) ptel ×
  Box (cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst)) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  Chain Σ (Γ ,,, inst_case_predicate_context p) p.(preturn) p'.(preturn).

Definition chain_mfixpoint {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ (mfix mfix' : mfixpoint) :=
  All2 (fun d d' =>
    Chain Σ Γ d.(dtype) d'.(dtype) ×
    convSpec0 typing Σ (Γ ,,, fix_context mfix)  d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))
  ) mfix mfix'.

(** Declarative injectivity for neutral applications compared at a universe.
    Both heads are ordinary neutral heads, rather than stuck fixpoint spines.
    The inferred product on the left supplies the types of the components.
    Arguments may inhabit SProp; conversion of proofs remains admissible. *)
Definition NeutralAppInjStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ na na' sa sa' sb sb' A A' B B' f g a b r,
    isFixApp f = false -> isFixApp g = false ->
    whne Σ Γ (tApp na sa sb A B f a) ->
    whne Σ Γ (tApp na' sa' sb' A' B' g b) ->
    convSpec0 typing Σ Γ
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) (tSort r) ->
    convSpec0 typing Σ Γ  f g (tProd na sa sb A B) ×
    convSpec0 typing Σ Γ  a b A.

(** Retyping of the quotient reducts.  [conv_quot_lift] and [conv_quot_ind]
    carry the reduct's typing as a premise, and the computational relation,
    whose step rules carry no typing, has to recover it from the redex's: the
    matched node is typed at a [Quot] application that the [Quot.mk] node's
    own type is convertible to, and reading the element's type off that
    conversion is the injectivity of the neutral [Quot] spine,
    [NeutralAppInjStatement], instantiated at the schema.  Stated once here in the form
    the residuals of [PCUICComputationalNormalSound] ask for; its reduction to
    [NeutralAppInjStatement] is open, see [TO_REVIEW.md]. *)
Definition QuotReductRetyping {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  (forall Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
    typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T)
  × (forall Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T,
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
    quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
    typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
    typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T).

(** Positive types exclude function and record eta, and exclude proof
    irrelevance. A universe is positive, including the universe of SProp. *)
Inductive declarative_positive_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| dpt_sort s : declarative_positive_type Σ Γ (tSort s)
| dpt_ind i u args mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    eta_record idecl = false ->
    isSortRel (idecl.(ind_sort)@[u]) Relevant ->
    declarative_positive_type Σ Γ (tInd i u args)
| dpt_neutral A s :
    whne Σ Γ A -> typing Σ Γ A (tSort s) ->
    isSortRel s Relevant -> declarative_positive_type Σ Γ A.
Derive Signature for declarative_positive_type.

(** Source-level head agreement. Applications and projections compare their
    neutral heads recursively; other components use declarative conversion.
    No normalization certificate or boolean normal-form comparison occurs in
    this relation. Applications include stuck
    fixpoint and cofixpoint spines, whose bare heads are covered by
    [dna_fix] and [dna_cofix]. *)
Inductive declarative_neutral_agree {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| dna_rel i : declarative_neutral_agree Σ Γ (tRel i) (tRel i)
| dna_const c u u' :
    cmp_universe_instance (eq_universe Σ ) u u' ->
    declarative_neutral_agree Σ Γ (tConst c u) (tConst c u')
| dna_app na na' sa sa' sb sb' A A' B B' f g a b :
    eq_binder_annot na na' ->
    (* The domains, like the codomains, are compared up to lifts: a product
       with a lifted domain converts with one without ([conv_up_dom]), so a
       head may be stored at either (TO_REVIEW note 37). *)
    relevance_of_sort sa = relevance_of_sort sa' ->
    (* The codomain sorts agree by relevance only and the codomains are
       related by a chain under the left binder: a head may be stored at a
       product whose codomain is lifted (TO_REVIEW 1.12, note 18 (b)). *)
    relevance_of_sort sb = relevance_of_sort sb' ->
    Chain Σ Γ A A' ->
    Chain Σ (Γ ,, vass na sa A) B B' ->
    convSpec0 typing Σ Γ  f g (tProd na sa sb A B) ->
    convSpec0 typing Σ Γ  a b A ->
    declarative_neutral_agree Σ Γ f g ->
    declarative_neutral_agree Σ Γ
      (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b)
| dna_case ci p p' c c' brs brs' typs indices mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ->
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
    convSpec0 typing Σ Γ  c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    conv_branches (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      Γ p brs brs' typs ->
    declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci p' c' brs')
| dna_proj p u u' args args' s s' c c' mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    eq_sort Σ  s s' ->
    cmp_universe_instance (eq_universe Σ ) u u' ->
    conv_ctx_inst (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ->
    convSpec0 typing Σ Γ  c c' (tInd p.(proj_ind) u args) ->
    declarative_neutral_agree Σ Γ c c' ->
    declarative_neutral_agree Σ Γ
      (tProj p u args s c) (tProj p u' args' s' c')
| dna_fix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tFix mfix idx) (tFix mfix' idx)
| dna_cofix mfix mfix' idx :
    chain_mfixpoint Σ Γ mfix mfix' ->
    declarative_neutral_agree Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx)
| dna_prim p p' :
    conv_prims (fun Δ t u A => convSpec0 typing Σ Δ  t u A)
      (eq_universe Σ ) Γ p p' ->
    declarative_neutral_agree Σ Γ (tPrim p) (tPrim p').
Derive Signature for declarative_neutral_agree.

(** Opaque heads include weak-head neutrals and cofixpoint spines. CoFix
    belongs here for comparison even though it is a value in normalization. *)
Inductive declarative_opaque_head {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| doh_neutral t : whne Σ Γ t -> declarative_opaque_head Σ Γ t
| doh_cofix defs idx args :
    declarative_opaque_head Σ Γ (mkApps (tCoFix defs idx) args)
| doh_prim p : declarative_opaque_head Σ Γ (tPrim p).

(** Declarative head injectivity and no-confusion at positive result types.
    The domain includes opaque cofixpoint heads as well as neutrals. This
    hypothesis supplies cofixpoint block and spine injectivity; it does not
    assert any equality of computed normal forms. *)
Definition DeclarativeNeutralInjectivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y T,
    declarative_positive_type Σ Γ T ->
    declarative_opaque_head Σ Γ x -> declarative_opaque_head Σ Γ y ->
    convSpec0 typing Σ Γ  x y T ->
    declarative_neutral_agree Σ Γ x y.

(** Restriction of opaque-head injectivity to computational neutrals. *)
Lemma declarative_neutral_injectivity {cf : checker_flags} {gc : GuardChecker}
    {Σ} (opaqueInjective : DeclarativeNeutralInjectivity Σ) Γ x y T :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  convSpec0 typing Σ Γ  x y T ->
  declarative_neutral_agree Σ Γ x y.
Proof.
  intros positive neutral neutral' converted.
  exact (opaqueInjective Γ x y T positive
    (doh_neutral Σ Γ x neutral) (doh_neutral Σ Γ y neutral') converted).
Qed.

Lemma declarative_neutral_rel_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ i y} :
  declarative_neutral_agree Σ Γ (tRel i) y -> y = tRel i.
Proof. intro h. dependent destruction h. reflexivity. Qed.

Lemma declarative_neutral_const_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ c u y} :
  declarative_neutral_agree Σ Γ (tConst c u) y ->
  ∑ u', (y = tConst c u') ×
    cmp_universe_instance (eq_universe Σ ) u u'.
Proof. intro h. dependent destruction h. exists u'. split; [reflexivity|assumption]. Qed.

Lemma declarative_neutral_app_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ na sa sb A B f a y} :
  declarative_neutral_agree Σ Γ (tApp na sa sb A B f a) y ->
  ∑ na' sa' sb' A' B' g b,
    (y = tApp na' sa' sb' A' B' g b) ×
    eq_binder_annot na na' ×
    relevance_of_sort sa = relevance_of_sort sa' ×
    relevance_of_sort sb = relevance_of_sort sb' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sa A) B B' ×
    convSpec0 typing Σ Γ  f g (tProd na sa sb A B) ×
    convSpec0 typing Σ Γ  a b A ×
    declarative_neutral_agree Σ Γ f g.
Proof.
  intro h. dependent destruction h.
  exists na', sa', sb', A', B', g, b.
  repeat first [assumption | reflexivity | split].
Qed.

(** Distinct neutral node constructors cannot agree. *)
Definition declarative_neutral_head (t : term) : nat :=
  match t with
  | tRel _ => 1
  | tConst _ _ => 2
  | tApp _ _ _ _ _ _ _ => 3
  | tCase _ _ _ _ => 4
  | tProj _ _ _ _ _ => 5
  | tFix _ _ => 6
  | tCoFix _ _ => 7
  | _ => 0
  end.

Lemma declarative_neutral_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof. intro h. destruct h; reflexivity. Qed.

(** Recursive application head agreement also distinguishes ordinary
    applications from stuck fixpoint spines. *)
Lemma declarative_neutral_fix_head_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ x y} :
  declarative_neutral_agree Σ Γ x y -> isFixApp x = isFixApp y.
Proof.
  intro h. induction h; try reflexivity.
  unfold isFixApp, head, decompose_app in *.
  cbn [decompose_app_rec]. rewrite !fst_decompose_app_rec. exact IHh.
Qed.

Lemma declarative_neutral_proj_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u args s c y} :
  declarative_neutral_agree Σ Γ (tProj p u args s c) y ->
  ∑ u' args' s' c' mdecl idecl cdecl pdecl,
    (y = tProj p u' args' s' c') ×
    declared_projection Σ p mdecl idecl cdecl pdecl ×
    eq_sort Σ  s s' ×
    cmp_universe_instance (eq_universe Σ ) u u' ×
    conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      Γ args args' (List.rev (subst_instance u (ind_params mdecl : context))) ×
    convSpec0 typing Σ Γ  c c' (tInd p.(proj_ind) u args).
Proof.
  intro h. dependent destruction h.
  exists u', args', s', c', mdecl, idecl, cdecl, pdecl.
  repeat first [assumption | reflexivity | split].
Qed.

(** Projection head agreement recurses through the neutral scrutinee,
    including when its record type admits eta expansion. *)
Lemma declarative_neutral_proj_head_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ p u u' args args' s s' c c'} :
  declarative_neutral_agree Σ Γ
    (tProj p u args s c) (tProj p u' args' s' c') ->
  declarative_neutral_agree Σ Γ c c'.
Proof. intro agreement. dependent destruction agreement. assumption. Qed.

Lemma declarative_neutral_case_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ ci p c brs y} :
  declarative_neutral_agree Σ Γ (tCase ci p c brs) y ->
  ∑ p' c' brs' typs indices mdecl idecl,
    (y = tCase ci p' c' brs') ×
    declared_inductive Σ ci.(ci_ind) mdecl idecl ×
    relevance_of_sort p.(psort) = relevance_of_sort p'.(psort) ×
    chain_predicate Σ Γ p p' (List.rev (ind_telescope mdecl idecl p.(puinst))) ×
    convSpec0 typing Σ Γ  c c'
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ×
    conv_branches (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      Γ p brs brs' typs.
Proof.
  intro h. dependent destruction h.
  exists p', c', brs', typs, indices, mdecl, idecl.
  repeat first [assumption | reflexivity | split].
Qed.

Lemma declarative_neutral_fix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tFix mfix idx) y ->
  ∑ mfix', (y = tFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

(** Cofixpoint agreement fixes the selected definition and compares the
    recursive block in the left context. *)
Lemma declarative_neutral_cofix_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ mfix idx y} :
  declarative_neutral_agree Σ Γ (tCoFix mfix idx) y ->
  ∑ mfix', (y = tCoFix mfix' idx) ×
    chain_mfixpoint Σ Γ mfix mfix'.
Proof.
  intro h. dependent destruction h.
  exists mfix'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_prim_left {cf : checker_flags} {gc : GuardChecker} {Σ Γ p y} :
  declarative_neutral_agree Σ Γ (tPrim p) y ->
  ∑ p', (y = tPrim p') ×
    conv_prims (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
      (eq_universe Σ ) Γ p p'.
Proof.
  intro h. dependent destruction h.
  exists p'. split; [reflexivity|assumption].
Qed.

Lemma declarative_neutral_injectivity_no_confusion {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ x y T} (injective : DeclarativeNeutralInjectivity Σ) :
  declarative_positive_type Σ Γ T ->
  whne Σ Γ x -> whne Σ Γ y ->
  convSpec0 typing Σ Γ  x y T ->
  declarative_neutral_head x = declarative_neutral_head y.
Proof.
  intros positive neutral neutral' converted.
  exact (declarative_neutral_head_agreement
    (declarative_neutral_injectivity injective Γ x y T positive neutral neutral' converted)).
Qed.

Lemma declarative_neutral_injectivity_application {cf : checker_flags} {gc : GuardChecker} Σ :
  DeclarativeNeutralInjectivity Σ -> NeutralAppInjStatement Σ.
Proof.
  intros injective Γ na na' sa sa' sb sb' A A' B B' f g a b r
    ordinary ordinary' neutral neutral' converted.
  pose proof (declarative_neutral_injectivity injective Γ _ _ (tSort r) (dpt_sort Σ Γ r)
    neutral neutral' converted) as agreement.
  dependent destruction agreement. split; assumption.
Qed.

(** Certified comparison of neutral application nodes at a universe.
    The two inferred types may differ, and both stored type sorts must be
    relevant. The comparison includes the heads, annotations, and argument
    forms, allowing a fresh neutral function to observe normalized arguments. *)
Definition CertifiedNeutralAppComparisonStatement {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ x y r n m Tx Ty sx sy,
    isApp x = true -> isApp y = true ->
    whne Σ Γ x -> whne Σ Γ y ->
    convSpec0 typing Σ Γ  x y (tSort r) ->
    deep_neutral Σ Γ x n Tx sx ->
    deep_neutral Σ Γ y m Ty sy ->
    isSortRel sx Relevant -> isSortRel sy Relevant ->
    normal_form_eqb Σ n m = true.

Definition CertifiedNeutralAppComparison {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  CertifiedNeutralAppComparisonStatement Σ.

Lemma deep_whne_not_sort {cf : checker_flags} {gc : GuardChecker} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_product {cf : checker_flags} {gc : GuardChecker} Σ Γ na sA sB A B :
  whne Σ Γ (tProd na sA sB A B) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_ind {cf : checker_flags} {gc : GuardChecker} Σ Γ i u args :
  whne Σ Γ (tInd i u args) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_up {cf : checker_flags} {gc : GuardChecker} Σ Γ s s' A :
  whne Σ Γ (tUp s s' A) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {gc : GuardChecker} {Σ Γ  s s'} :
  deep_type_ctor_agree Σ Γ  (tSort s) (tSort s') ->
  eq_sort Σ  s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - exfalso. now eapply deep_whne_not_sort.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

Lemma deep_product_agreement {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  na na' sA sA' sB sB' A A' B B'} :
  deep_type_ctor_agree Σ Γ
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    Chain  Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - repeat first [assumption | split].
  - exfalso. now eapply deep_whne_not_product.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  na sA sB A B Y} :
  deep_type_ctor_agree Σ Γ  (tProd na sA sB A B) Y ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      Chain  Σ (Γ ,, vass na sA A) B B'.
Proof.
  intro h. dependent destruction h.
  - exists na', sA', sB', A', B'.
    repeat first [assumption | split; try reflexivity].
  - exfalso. now eapply deep_whne_not_product.
  - match goal with H : lift_pair _ _ _ _ |- _ => dependent destruction H end.
Qed.

(** What an applied inductive agrees with: either the node of [dtca_Ind],
    or, for a block with a variance, a node at another instance, possibly
    under one stuck lift ([dtca_Ind_irr]). *)
Definition ind_agreement_eq {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ i u args Y : Type :=
  ∑ u' args' mdecl idecl,
    (Y = tInd i u' args') × declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).

Definition ind_agreement_irr {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ i u args Y : Type :=
  ∑ u' args' mdecl idecl v,
    declared_inductive Σ i mdecl idecl ×
      (ind_var i mdecl idecl = Some v) ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance_variance (eq_universe Σ) v u u' ×
      ind_args_chain Σ Γ mdecl idecl u u' args args' ×
      ((Y = tInd i u' args') +
       (∑ sb s', Y = tUp sb s' (tInd i u' args'))).

Lemma deep_ind_agreement_left {cf : checker_flags} {gc : GuardChecker}
    {Σ Γ  i u args Y} :
  deep_type_ctor_agree Σ Γ  (tInd i u args) Y ->
  ind_agreement_eq Σ Γ i u args Y + ind_agreement_irr Σ Γ i u args Y.
Proof.
  intro h. dependent destruction h.
  - left. exists u', args', mdecl, idecl.
    exact (eq_refl, (d, (c, (c0, (c1, c2))))).
  - exfalso. now eapply deep_whne_not_ind.
  - right. dependent destruction l.
    + exists u', args', mdecl, idecl, v.
      refine (_, (_, (_, (_, (_, (_, inl eq_refl)))))); assumption.
    + exists u', args', mdecl, idecl, v.
      refine (_, (_, (_, (_, (_, (_, inr _)))))); try assumption.
      exists sb, s'. reflexivity.
Qed.

Section TypeCtorInjectivityConsequences.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Context (hInj : DeepTypeCtorInjStatement Σ).

Lemma type_ctor_inj_sort Γ  s s' r r' S :
  whnf Σ Γ (tSort s) -> whnf Σ Γ (tSort s') ->
  typing Σ Γ (tSort s) (tSort r) ->
  typing Σ Γ (tSort s') (tSort r') ->
  convSpec0 typing Σ Γ  (tSort s) (tSort s') (tSort S) ->
  eq_sort Σ  s s'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_sort_agreement (hInj Γ  _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma type_ctor_inj_product_left Γ  na sA sB A B Y r r' S :
  whnf Σ Γ (tProd na sA sB A B) -> whnf Σ Γ Y ->
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  convSpec0 typing Σ Γ  (tProd na sA sB A B) Y (tSort S) ->
  ∑ na' sA' sB' A' B',
    (Y = tProd na' sA' sB' A' B') × eq_binder_annot na na' ×
      relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
      relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
      Chain Σ Γ A A' ×
      Chain  Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros w w' ht ht' hc.
  exact (deep_product_agreement_left
    (hInj Γ  _ _ r r' S w w' ht ht' hc)).
Qed.

Lemma type_ctor_inj_ind_left Γ  i u args Y r r' S :
  whnf Σ Γ (tInd i u args) -> whnf Σ Γ Y ->
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ Y (tSort r') ->
  convSpec0 typing Σ Γ  (tInd i u args) Y (tSort S) ->
  ind_agreement_eq Σ Γ i u args Y + ind_agreement_irr Σ Γ i u args Y.
Proof.
  intros w w' ht ht' hc.
  exact (deep_ind_agreement_left
    (hInj Γ  _ _ r r' S w w' ht ht' hc)).
Qed.
(** Product injectivity compares binder annotations; the domain sorts
    agree in relevance and the domains are chain related ([conv_up_dom]);
    the codomain sorts agree in relevance and the codomains
    are chain related in the domain context. *)
Lemma type_ctor_inj_product_injective Γ na na' sA sA' sB sB' A A' B B' r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort r') ->
  convSpec0 typing Σ Γ
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S) ->
  eq_binder_annot na na' ×
    relevance_of_sort sA = relevance_of_sort sA' × wf_sort Σ sA' ×
    relevance_of_sort sB = relevance_of_sort sB' × wf_sort Σ sB' ×
    Chain Σ Γ A A' ×
    Chain Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_product_left Γ na    sA sB A B
    (tProd na' sA' sB' A' B') r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [na0 [sA0 [sB0 [A0 [B0 [e [en [ca [wa [cb [wb [sa sb]]]]]]]]]]]].
  injection e as e1 e2 e3 e4 e5. subst na0 sA0 sB0 A0 B0.
  exact (en, (ca, (wa, (cb, (wb, (sa, id sb)))))).
Qed.

(** Inductive injectivity compares universe instances and argument lists
    along the declared telescope; for a block with a variance the instances
    may differ at the irrelevant positions and the arguments by lifts. *)
Definition ind_injective_eq Γ i u u' args args' : Type :=
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
        Γ args args' (List.rev (ind_telescope mdecl idecl u)).

Definition ind_injective_irr Γ i u u' args args' : Type :=
  ∑ mdecl idecl v,
    declared_inductive Σ i mdecl idecl ×
      (ind_var i mdecl idecl = Some v) ×
      consistent_instance_ext Σ mdecl.(ind_universes) u ×
      consistent_instance_ext Σ mdecl.(ind_universes) u' ×
      cmp_universe_instance_variance (eq_universe Σ) v u u' ×
      ind_args_chain Σ Γ mdecl idecl u u' args args'.

Lemma type_ctor_inj_ind_injective Γ i u u' args args' r r' S :
  typing Σ Γ (tInd i u args) (tSort r) ->
  typing Σ Γ (tInd i u' args') (tSort r') ->
  convSpec0 typing Σ Γ  (tInd i u args) (tInd i u' args') (tSort S) ->
  ind_injective_eq Γ i u u' args args' + ind_injective_irr Γ i u u' args args'.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u args (tInd i u' args') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [[u0 [args0 [md [id [e [hd [cu [cu' [ce cw]]]]]]]]]
       |[u0 [args0 [md [id [v [hd [hv [cu [cu' [ce [ca [e|[sb [s' e]]]]]]]]]]]]]]].
  - injection e as e1 e2. subst u0 args0.
    left. exists md, id. exact (hd, (cu, (cu', (ce, cw)))).
  - injection e as e1 e2. subst u0 args0.
    right. exists md, id, v. exact (hd, (hv, (cu, (cu', (ce, ca))))).
  - discriminate e.
Qed.

(** [DeepTypeCtorInjStatement] separates products from applied inductives in both
    orientations. *)
Lemma type_ctor_inj_prod_not_ind Γ na sA sB A B i u l r r' S :
  typing Σ Γ (tProd na sA sB A B) (tSort r) ->
  typing Σ Γ (tInd i u l) (tSort r') ->
  convSpec0 typing Σ Γ  (tProd na sA sB A B) (tInd i u l) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_product_left Γ na    sA sB A B (tInd i u l) r r' S
    (dn_whnf_prod _ _ _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [na' [sA' [sB' [A' [B' [e _]]]]]].
  discriminate e.
Qed.

Lemma type_ctor_inj_ind_not_prod Γ i u l na sA sB A B r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tProd na sA sB A B) (tSort r') ->
  convSpec0 typing Σ Γ  (tInd i u l) (tProd na sA sB A B) (tSort S) ->
  False.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u l (tProd na sA sB A B) r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_prod _ _ _ _ _ _ _) ht ht' hc)
    as [[u' [l' [md [id [e _]]]]]
       |[u' [l' [md [id [v [_ [_ [_ [_ [_ [_ [e|[sb [s' e]]]]]]]]]]]]]]];
    discriminate e.
Qed.

(** Convertible applied inductives have the same inductive identifier. *)
Lemma type_ctor_inj_ind_same Γ i j u u' l l' r r' S :
  typing Σ Γ (tInd i u l) (tSort r) ->
  typing Σ Γ (tInd j u' l') (tSort r') ->
  convSpec0 typing Σ Γ  (tInd i u l) (tInd j u' l') (tSort S) ->
  i = j.
Proof.
  intros ht ht' hc.
  destruct (type_ctor_inj_ind_left Γ i    u l (tInd j u' l') r r' S
    (dn_whnf_ind _ _ _ _ _) (dn_whnf_ind _ _ _ _ _) ht ht' hc)
    as [[u0 [l0 [md [id [e _]]]]]
       |[u0 [l0 [md [id [v [_ [_ [_ [_ [_ [_ [e|[sb [s' e]]]]]]]]]]]]]]].
  - now injection e as e1 e2.
  - now injection e as e1 e2.
  - discriminate e.
Qed.

End TypeCtorInjectivityConsequences.
