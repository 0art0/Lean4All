(* Distributed under the terms of the MIT license. *)
(** Information about canonical values obtained from declarative conversion.
    Result-type agreement determines the inductive and universe instance of
    a constructor and compares its parameters and result indices. It does
    not determine the constructor tag or its fields. Typed pattern matches
    recover field conversion and constructor no-confusion by case congruence,
    iota, and type injectivity. Coinductive and
    non-record scrutinees retain their elimination restrictions through
    arbitrary declarative conversion. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICWfUniverses PCUICWeakeningEnvTyp
  PCUICCases PCUICSigmaCalculus PCUICLiftSubst PCUICClosedTyp
  PCUICCaseInstantiation PCUICProjectionConversion.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound PCUICChainCollapse.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A branch returning one of its assumptions computes to the corresponding
    constructor field. Let-bound branch declarations are excluded here. *)
Lemma iota_red_field npar p args br n field :
  assumption_context br.(bcontext) -> br.(bbody) = tRel n ->
  nth_error (List.rev (List.skipn npar args)) n = Some field ->
  iota_red npar p args br = field.
Proof.
  intros assumptions body selected. unfold iota_red. rw body.
  rw expand_lets_assumption_context.
  - unfold inst_case_branch_context, inst_case_context.
    apply assumption_context_subst_ctx.
    now apply projection_assumption_context_instance.
  - rw (subst_rel_eq _ 0 n field n selected eq_refl).
    now rw lift0_id.
Qed.

Lemma iota_red_constant_branch npar p args br result :
  assumption_context br.(bcontext) ->
  br.(bbody) = lift0 (context_assumptions br.(bcontext)) result ->
  #|args| = (npar + context_assumptions br.(bcontext))%nat ->
  iota_red npar p args br = result.
Proof.
  intros assumptions body arity. unfold iota_red. rw body.
  rw expand_lets_assumption_context.
  - unfold inst_case_branch_context, inst_case_context.
    apply assumption_context_subst_ctx.
    now apply projection_assumption_context_instance.
  - apply simpl_subst_k. rw List.length_rev List.length_skipn. lia.
Qed.

Section ValueInjectivity.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (injective : DeepTypeCtorInjStatement Σ) (hNorm : DeepNormalizationIn Σ).

(** Conversion at any assigned type relates the types of the endpoints by
    a chain.  The conversion derivation is unrestricted, including
    transitivity, symmetry, and changes of type. *)
Lemma converted_types_chain {Γ t u T A B} :
  convSpec0 typing Σ Γ  t u T ->
  typing Σ Γ t A -> typing Σ Γ u B -> Chain Σ Γ A B.
Proof.
  intros converted left right.
  destruct (conv_typing wfΣ _  _ _ _ converted) as [leftAtT rightAtT].
  exact (chain_trans
    (typing_unique wfΣ Γ t A T left leftAtT)
    (typing_unique wfΣ Γ u T B rightAtT right)).
Qed.

(** The weak-head normal types of the endpoints agree up to lifts.  With
    lifts they need not have constructor agreement: a product type and the
    product with a lifted codomain both type a function (TO_REVIEW 1.12,
    note 18). *)
Lemma converted_types_agree {Γ t u T A B s} :
  convSpec0 typing Σ Γ  t u T ->
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) ->
  whnf Σ Γ A -> whnf Σ Γ B ->
  lagree (Σ := Σ) Γ A B.
Proof.
  intros converted left right sortedLeft normalLeft normalRight.
  exact (chain_lagree wfΣ hNorm injective sortedLeft normalLeft normalRight
    (converted_types_chain converted left right)).
Qed.

(** Lift-free non-product endpoint types keep constructor agreement. *)
Lemma converted_core_types_agree {Γ t u T A B s s'} :
  convSpec0 typing Σ Γ  t u T ->
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  whnf Σ Γ A -> whnf Σ Γ B ->
  is_prod A = false -> lift_core A = A -> lift_core B = B ->
  deep_type_ctor_agree Σ Γ  A B.
Proof.
  intros converted left right sortedLeft sortedRight normalLeft normalRight
    notProd coreA coreB.
  destruct (chain_core_collapse wfΣ hNorm injective sortedLeft normalLeft normalRight
      notProd coreA coreB (converted_types_chain converted left right))
    as [heads|lifted].
  - exact (injective Γ  A B s s' s normalLeft normalRight sortedLeft sortedRight heads).
  - destruct lifted as (i & v & v' & a & a' & md & id & vr & -> & -> & hd & hv & hc & hch).
    destruct (PCUICAlphaAdmissible.inversion_tInd sortedLeft)
      as (md1 & id1 & _ & hd1 & cu1 & _).
    destruct (PCUICAlphaAdmissible.inversion_tInd sortedRight)
      as (md2 & id2 & _ & hd2 & cu2 & _).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd1)) as [<- <-].
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd2)) as [<- <-].
    exact (dtca_Ind_irr _ _ _ _ _ _ _ _ _ _ _ _ hd hv cu1 cu2 hc hch
      (lift_pair_here _ _)).
Qed.

(** The head of what an applied inductive agrees with, when the other side
    is not under a lift. *)
Lemma deep_ind_agreement_head {Γ i u args Y} :
  deep_type_ctor_agree Σ Γ (tInd i u args) Y -> lift_core Y = Y ->
  ∑ v params, Y = tInd i v params.
Proof.
  intros agreement core.
  destruct (deep_ind_agreement_left agreement) as [same|irr].
  - destruct same as (v & params & md & id & same & _).
    exists v, params. exact same.
  - destruct irr as (v & params & md & id & vr & _ & _ & _ & _ & _ & _ & shape).
    destruct shape as [same|[sb [s' same]]].
    + exists v, params. exact same.
    + exfalso. subst Y. cbn in core. discriminate core.
Qed.

(** A positive comparison type stays separate from the types at which
    function eta and record eta are admissible, even after changes of type. *)
Lemma positive_type_whnf {Γ A} :
  declarative_positive_type Σ Γ A -> whnf Σ Γ A.
Proof.
  intro positive. destruct positive.
  - apply dn_whnf_sort.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.

Lemma positive_type_core {Γ A} :
  declarative_positive_type Σ Γ A -> lift_core A = A.
Proof.
  intro positive. destruct positive as [s0|i u args md id declared noeta relevant|
    A0 s0 neutral sorted relevant]; [reflexivity|reflexivity|].
  destruct A0; try reflexivity.
  exfalso. now eapply deep_whne_not_up.
Qed.

Lemma positive_type_not_product {Γ t A na sa sb X Y} :
  declarative_positive_type Σ Γ A ->
  typing Σ Γ t A -> typing Σ Γ t (tProd na sa sb X Y) -> False.
Proof.
  intros positive atPositive atProduct.
  destruct (annotated_typing_boundary atProduct) as [r sortedProduct].
  pose proof (converted_types_agree (@conv_Refl cf gc typing Σ Γ  t A atPositive)
    atProduct atPositive sortedProduct
    (dn_whnf_prod Σ Γ na sa sb X Y) (positive_type_whnf positive)) as agreement.
  depelim agreement; [|discriminate|].
  - depelim positive. now eapply deep_whne_not_product.
  - match goal with h : lift_core (tProd _ _ _ _ _) = tInd _ _ _ |- _ =>
      cbn in h; discriminate h end.
Qed.

Lemma positive_type_not_eta_record {Γ t A i u args md id} :
  declarative_positive_type Σ Γ A ->
  declared_inductive Σ i md id -> eta_record id = true ->
  typing Σ Γ t A -> typing Σ Γ t (tInd i u args) -> False.
Proof.
  intros positive declared eta atPositive atRecord.
  destruct (annotated_typing_boundary atPositive) as [s sortedPositive].
  destruct (annotated_typing_boundary atRecord) as [r sortedRecord].
  pose proof (converted_core_types_agree (@conv_Refl cf gc typing Σ Γ  t A atPositive)
    atRecord atPositive sortedRecord sortedPositive
    (dn_whnf_ind Σ Γ i u args) (positive_type_whnf positive)
    eq_refl eq_refl (positive_type_core positive)) as agreement.
  destruct (deep_ind_agreement_head agreement (positive_type_core positive))
    as [v [params same]].
  destruct positive as [s0|j v' params' md' id' declared' noeta relevant|
    A0 s0 neutral sorted relevant].
  - discriminate same.
  - injection same as sameInd sameInstance sameArgs. subst j.
    unshelve eapply declared_inductive_to_gen in declared; tea.
    unshelve eapply declared_inductive_to_gen in declared'; tea.
    destruct (declared_inductive_inj declared declared') as [sameMd sameId].
    congruence.
  - rw same in neutral. now eapply deep_whne_not_ind.
Qed.

Lemma positive_type_relevant {Γ A s} :
  declarative_positive_type Σ Γ A -> typing Σ Γ A (tSort s) ->
  is_relevant typing Σ Γ A.
Proof.
  intros positive sorted.
  destruct positive as [s0|i u args md id declared noeta relevant|
    A0 s0 neutral sorted0 relevant].
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal sorted)
      as [T [principal [atPrincipal path]]].
    pose proof (head_type_unique wfΣ principal (head_Sort Σ Γ s0)) as same.
    rw same in atPrincipal.
    exists (Sort.super s0). split; [exact atPrincipal|].
    constructor. apply relevance_super.
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal sorted)
      as [T [principal [atPrincipal path]]].
    pose proof (head_type_unique wfΣ principal
      (head_Ind Σ Γ i u args md id declared)) as same.
    rw same in atPrincipal.
    exists (id.(ind_sort)@[u]). exact (atPrincipal, box relevant).
  - exists s0. exact (sorted0, box relevant).
Qed.

Lemma positive_type_not_irrelevant (normalizes : DeepNormalizationIn Σ)
    {Γ t A B} :
  declarative_positive_type Σ Γ A ->
  typing Σ Γ t A -> typing Σ Γ t B ->
  is_irrelevant typing Σ Γ B -> False.
Proof.
  intros positive atPositive atIrrelevant irrelevant.
  destruct (annotated_typing_boundary atPositive) as [s sorted].
  exact (term_relevance_unique wfΣ normalizes injective atPositive atIrrelevant
    (positive_type_relevant positive sorted) irrelevant).
Qed.

(** A declared primitive projection belongs to an eta record. *)
Lemma declared_projection_eta_record {p md id cd pd} :
  declared_projection Σ p md id cd pd -> eta_record id = true.
Proof.
  intro declared.
  destruct (on_declared_projection declared) as [[_ ctors] [[[_ projections] _] _]].
  pose proof (on_projs_noidx _ _ _ _ _ _ projections) as noIndices.
  pose proof (on_projs_all _ _ _ _ _ _ projections) as allFields.
  destruct id.(ind_indices) eqn:indices; cbn in noIndices; [|discriminate].
  unfold eta_record. rw ctors indices allFields. apply Nat.eqb_refl.
Qed.

(** This exclusion does not require the family to be relevant: it follows
    from its non-record declaration and uniqueness of the scrutinee's type. *)
Lemma nonrecord_term_not_projection_scrutinee {Γ c i u args md id p v pars s T} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ c (tInd i u args) -> typing Σ Γ (tProj p v pars s c) T -> False.
Proof.
  intros declared nonrecord typed projected.
  destruct (annotated_projection_inversion projected)
    as [md' [id' [cd' [pd' [declared' [instance [scrutinee rest]]]]]]].
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (annotated_typing_boundary scrutinee) as [r' sorted'].
  pose proof (converted_core_types_agree
    (@conv_Refl cf gc typing Σ Γ  c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args) (dn_whnf_ind Σ Γ p.(proj_ind) v pars)
    eq_refl eq_refl eq_refl) as agreement.
  destruct (deep_ind_agreement_head agreement eq_refl)
    as [v' [pars' same]].
  injection same as sameInd sameInstance sameArgs.
  pose proof (declared_constructor_inductive' (declared_projection_constructor' declared'))
    as declaredInd'.
  pose proof (declared_projection_eta_record declared') as eta.
  cbn in declaredInd'. rw sameInd in declaredInd'.
  unshelve eapply declared_inductive_to_gen in declared; tea.
  unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
  destruct (declared_inductive_inj declared declaredInd') as [sameMd sameId].
  congruence.
Qed.

Lemma converted_nonrecord_term_not_projection_scrutinee
    {Γ c c' i u args md id p v pars s T U} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ c (tInd i u args) ->
  convSpec0 typing Σ Γ  c c' U ->
  typing Σ Γ (tProj p v pars s c') T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (nonrecord_term_not_projection_scrutinee declared nonrecord
    (conv_typing wfΣ _  _ _ _ atInductive).2 projected).
Qed.

(** [not_cofinite] rules out a case even when its scrutinee was assigned
    the coinductive type by conversion. *)
Lemma cofinite_term_not_case_scrutinee {Γ c i u args md id ci p brs T} :
  declared_inductive Σ i md id -> md.(ind_finite) = CoFinite ->
  typing Σ Γ c (tInd i u args) -> typing Σ Γ (tCase ci p c brs) T -> False.
Proof.
  intros declared cofinite typed eliminated.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts eliminated)
    as [ps [md' [id' [declared' [predicate [scrutinee [sides branches]]]]]]].
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (annotated_typing_boundary scrutinee) as [r' sorted'].
  pose proof (converted_core_types_agree
    (@conv_Refl cf gc typing Σ Γ  c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args)
    (dn_whnf_ind Σ Γ ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    eq_refl eq_refl eq_refl) as agreement.
  destruct (deep_ind_agreement_head agreement eq_refl)
    as [v [params same]].
  injection same as sameInd sameInstance sameArgs.
  rw sameInd in declared'.
  assert (notCoFinite : isCoFinite md'.(ind_finite) = false)
    by (destruct sides; assumption).
  unshelve eapply declared_inductive_to_gen in declared; tea.
  unshelve eapply declared_inductive_to_gen in declared'; tea.
  destruct (declared_inductive_inj declared declared') as [sameMd sameId].
  rw sameMd cofinite in notCoFinite. discriminate notCoFinite.
Qed.

Lemma converted_cofinite_term_not_case_scrutinee
    {Γ c c' i u args md id ci p brs T U} :
  declared_inductive Σ i md id -> md.(ind_finite) = CoFinite ->
  typing Σ Γ c (tInd i u args) ->
  convSpec0 typing Σ Γ  c c' U ->
  typing Σ Γ (tCase ci p c' brs) T -> False.
Proof.
  intros declared cofinite typed converted eliminated.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (cofinite_term_not_case_scrutinee declared cofinite
    (conv_typing wfΣ _  _ _ _ atInductive).2 eliminated).
Qed.

(** Preserve the declaration and the typing at the constructor's own type
    when stripping trailing changes of type. *)
Lemma constructor_principal_type {Γ i k u args T} :
  typing Σ Γ (tConstruct i k u args) T ->
  ∑ md id cd,
    declared_constructor Σ (i, k) md id cd ×
    typing Σ Γ (tConstruct i k u args) (cstr_node_type i md cd u args) ×
    Chain Σ Γ (cstr_node_type i md cd u args) T.
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [principal [atPrincipal path]]].
  dependent destruction principal.
  exists mdecl, idecl, cdecl. exact (d, (atPrincipal, path)).
Qed.

(** The arguments below belong to the result inductive: constructor fields
    occur only through the indices computed from them. *)
Definition constructor_result_arguments i md cd u args :=
  List.firstn (context_assumptions md.(ind_params)) args ++
    cstr_node_indices i md cd u args.

Theorem converted_constructor_results {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  ∑ md id cd cd',
    (i = i') ×
    declared_constructor Σ (i, k) md id cd ×
    declared_constructor Σ (i', k') md id cd' ×
    ((cmp_universe_instance (eq_universe Σ ) u u' ×
      conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A)
        Γ (constructor_result_arguments i md cd u args)
        (constructor_result_arguments i' md cd' u' args')
        (List.rev (ind_telescope md id u))) +
     (∑ v, (ind_var i md id = Some v) ×
        cmp_universe_instance_variance (eq_universe Σ) v u u' ×
        ind_args_chain Σ Γ md id u u'
          (constructor_result_arguments i md cd u args)
          (constructor_result_arguments i' md cd' u' args'))).
Proof.
  intro converted.
  destruct (conv_typing wfΣ _  _ _ _ converted) as [left right].
  destruct (constructor_principal_type left)
    as [md [id [cd [declared [leftPrincipal leftPath]]]]].
  destruct (constructor_principal_type right)
    as [md' [id' [cd' [declared' [rightPrincipal rightPath]]]]].
  destruct (annotated_typing_boundary leftPrincipal) as [s sortedLeft].
  destruct (annotated_typing_boundary rightPrincipal) as [s' sortedRight].
  pose proof (converted_core_types_agree converted leftPrincipal rightPrincipal
    sortedLeft sortedRight
    (dn_whnf_ind Σ Γ i u (constructor_result_arguments i md cd u args))
    (dn_whnf_ind Σ Γ i' u' (constructor_result_arguments i' md' cd' u' args'))
    eq_refl eq_refl eq_refl)
    as agreement.
  pose proof (declared_constructor_inductive' declared) as declaredInd.
  pose proof (declared_constructor_inductive' declared') as declaredInd'.
  unshelve eapply declared_inductive_to_gen in declaredInd; tea.
  destruct (deep_ind_agreement_left agreement) as [eq|irr].
  - destruct eq
      as [v [resultArgs [md0 [id0 [same [declared0 [instance [instance' [instances arguments]]]]]]]]].
    unfold cstr_node_type in same.
    injection same as sameInd sameInstance sameArgs.
    subst i' v resultArgs.
    unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
    unshelve eapply declared_inductive_to_gen in declared0; tea.
    destruct (declared_inductive_inj declaredInd declaredInd') as [<- <-].
    destruct (declared_inductive_inj declaredInd declared0) as [<- <-].
    exists md0, id0, cd, cd'.
    exact (eq_refl, (declared, (declared', inl (instances, arguments)))).
  - destruct irr
      as (v & resultArgs & md0 & id0 & vr & declared0 & variance & instance & instance'
        & instances & arguments & shape).
    destruct shape as [same|[sb [sb' same]]]; [|discriminate same].
    unfold cstr_node_type in same.
    injection same as sameInd sameInstance sameArgs.
    subst i' v resultArgs.
    unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
    unshelve eapply declared_inductive_to_gen in declared0; tea.
    destruct (declared_inductive_inj declaredInd declaredInd') as [<- <-].
    destruct (declared_inductive_inj declaredInd declared0) as [<- <-].
    exists md0, id0, cd, cd'.
    refine (eq_refl, (declared, (declared', inr _))).
    exists vr. exact (variance, (instances, arguments)).
Qed.

Corollary converted_constructor_inductives {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T -> i = i'.
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same rest]]]]].
  exact same.
Qed.

Corollary converted_constructor_instances {Γ i i' k k' u u' args args' T} :
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  cmp_universe_instance (eq_universe Σ ) u u' +
  (∑ md id v, declared_inductive Σ i md id × (ind_var i md id = Some v) ×
     cmp_universe_instance_variance (eq_universe Σ) v u u').
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same [declared [declared' [[instances arguments]|irr]]]]]]]].
  - left. exact instances.
  - right. destruct irr as [v [variance [instances _]]].
    exists md, id, v.
    exact (declared_constructor_inductive' declared, (variance, instances)).
Qed.

(** A cofixpoint application can inhabit only a coinductive family. This
    remains true when its applications and assigned type use conversions. *)
Theorem cofix_inductive_type_cofinite {Γ defs idx spine i u args md id} :
  declared_inductive Σ i md id ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  md.(ind_finite) = CoFinite.
Proof.
  intros declared typed.
  destruct (annotated_mkApps_head typed) as [U headTyped].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_CoFix_decl headTyped)
    as [decl [lookup checked]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal headTyped)
    as [A [principal [atPrincipal path]]].
  pose proof (head_type_unique wfΣ principal
    (head_CoFix Σ Γ defs idx decl lookup)) as same.
  rw same in atPrincipal.
  destruct (annotated_typing_boundary atPrincipal) as [r sorted].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.wf_cofixpoint_arity
    checked lookup) as [kn [n [mib [arity [lookupBlock finite]]]]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.mkApps_arity_concl
    wfΣ hNorm injective spine Γ (tCoFix defs idx) _ decl.(dtype) n r
    typed atPrincipal sorted arity) as [m [B [s [arityB [sortedB converted]]]]].
  destruct (annotated_typing_boundary typed) as [s' sortedInd].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.arity_concl_ind_head
    wfΣ hNorm injective m Γ B i u args s s' arityB sortedB sortedInd converted) as sameBlock.
  pose proof (proj1 declared) as declaredBlock.
  unshelve eapply declared_minductive_to_gen in declaredBlock; tea.
  unfold declared_minductive_gen in declaredBlock.
  rw sameBlock lookupBlock in declaredBlock.
  injection declaredBlock as sameBody. now subst mib.
Qed.

(** No convertible scrutinee of a cofixpoint can make case elimination
    well typed. A non-record cofixpoint also has no projection eliminator. *)
Corollary converted_cofix_not_case_scrutinee
    {Γ defs idx spine c i u args md id ci p brs T U} :
  declared_inductive Σ i md id ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  convSpec0 typing Σ Γ  (mkApps (tCoFix defs idx) spine) c U ->
  typing Σ Γ (tCase ci p c brs) T -> False.
Proof.
  intros declared typed converted eliminated.
  exact (converted_cofinite_term_not_case_scrutinee declared
    (cofix_inductive_type_cofinite declared typed) typed converted eliminated).
Qed.

Corollary converted_nonrecord_cofix_not_projection_scrutinee
    {Γ defs idx spine c i u args md id p v pars s T U} :
  declared_inductive Σ i md id -> eta_record id = false ->
  typing Σ Γ (mkApps (tCoFix defs idx) spine) (tInd i u args) ->
  convSpec0 typing Σ Γ  (mkApps (tCoFix defs idx) spine) c U ->
  typing Σ Γ (tProj p v pars s c) T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  exact (converted_nonrecord_term_not_projection_scrutinee
    declared nonrecord typed converted projected).
Qed.

Theorem converted_constructor_cofix_cofinite
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T ->
  md.(ind_finite) = CoFinite.
Proof.
  intros declared converted.
  pose proof (conv_typing wfΣ _  _ _ _ converted).1 as typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [principal [atPrincipal path]]].
  pose proof (head_type_unique wfΣ principal
    (head_Construct Σ Γ i k u args md id cd declared)) as same.
  rw same in atPrincipal.
  assert (atConstructor : convSpec0 typing Σ Γ
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine)
    (cstr_node_type i md cd u args)).
  { exact (conversion_retype wfΣ converted atPrincipal). }
  exact (cofix_inductive_type_cofinite (declared_constructor_inductive' declared)
    (conv_typing wfΣ _  _ _ _ atConstructor).2).
Qed.

Corollary finite_constructor_not_cofix
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  isCoFinite md.(ind_finite) = false ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T -> False.
Proof.
  intros declared finite converted.
  rw (converted_constructor_cofix_cofinite declared converted) in finite.
  discriminate finite.
Qed.

(** Iota's universe check is recovered from typing; it is not an extra
    premise of the eliminator argument. *)
Lemma constructor_case_iota {Γ ci p k u args brs br md id T} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant -> nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros declared relevant selected arity typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md' & id' & declared' & motive & scrutinee & side & branches).
  eapply PCUICComputationalNormalSound.ComputationalSoundness.iota_step_comparison_injective;
    [exact wfΣ|exact hNorm|exact injective|exact declared|exact relevant|exact selected|exact arity
    |exact typed].
Qed.

(** Pattern matching preserves conversion of constructor scrutinees.
    Computing both matches therefore compares the selected branch results.
    Only the left match needs an explicit typing: congruence types the right
    match at the same assigned type, including for dependent motives. *)
Theorem converted_constructor_case_results
    {Γ ci p k k' u u' args args' brs br br' md id T U} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br -> nth_error brs k' = Some br' ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  #|args'| = (ci.(ci_npar) + context_assumptions br'.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  convSpec0 typing Σ Γ
    (iota_red ci.(ci_npar) p args br) (iota_red ci.(ci_npar) p args' br') T.
Proof.
  intros declared relevant selected selected' arity arity' typed converted.
  assert (matches : convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k' u' args') brs) T).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  pose proof (constructor_case_iota declared relevant selected arity typed) as left.
  pose proof (constructor_case_iota declared relevant selected' arity'
    (conv_typing wfΣ _  _ _ _ matches).2) as right.
  eapply conv_Trans; [exact (typing_closed_context typed)|now apply conv_Sym|].
  eapply conv_Trans; [exact (typing_closed_context typed)|exact matches|exact right].
Qed.

(** A predecessor-style match recovers conversion of a selected field of
    equal constructors. This uses case congruence and iota directly, with
    no normal-form comparison or neutral-head injectivity premise. *)
Corollary constructor_eliminator_field_conversion
    {Γ ci p k u u' args args' brs br md id T U n field field'} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  #|args'| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k u' args') U ->
  assumption_context br.(bcontext) -> br.(bbody) = tRel n ->
  nth_error (List.rev (List.skipn ci.(ci_npar) args)) n = Some field ->
  nth_error (List.rev (List.skipn ci.(ci_npar) args')) n = Some field' ->
  convSpec0 typing Σ Γ  field field' T.
Proof.
  intros declared relevant selected arity arity' typed converted assumptions body fieldAt fieldAt'.
  pose proof (converted_constructor_case_results declared relevant selected selected
    arity arity' typed converted) as results.
  rw (iota_red_field _ _ _ _ _ _ assumptions body fieldAt)
    (iota_red_field _ _ _ _ _ _ assumptions body fieldAt') in results.
  exact results.
Qed.

(** A match returning a sort for one constructor and a product type for
    another distinguishes those constructors by [DeepTypeCtorInjStatement]. The branch
    results are computed here, rather than supplied as reduction witnesses. *)
Theorem constructor_eliminator_sort_product_no_confusion
    {Γ ci p k k' u u' args args' brs br br' md id R U Q na sa sb A B} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br -> nth_error brs k' = Some br' ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  #|args'| = (ci.(ci_npar) + context_assumptions br'.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) (tSort R) ->
  convSpec0 typing Σ Γ
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  assumption_context br.(bcontext) -> assumption_context br'.(bcontext) ->
  br.(bbody) = lift0 (context_assumptions br.(bcontext)) (tSort Q) ->
  br'.(bbody) = lift0 (context_assumptions br'.(bcontext)) (tProd na sa sb A B) ->
  False.
Proof.
  intros declared relevant selected selected' arity arity' typed converted
    assumptions assumptions' body body'.
  pose proof (converted_constructor_case_results declared relevant selected selected'
    arity arity' typed converted) as results.
  rw (iota_red_constant_branch _ _ _ _ _ assumptions body arity)
    (iota_red_constant_branch _ _ _ _ _ assumptions' body' arity') in results.
  destruct (conv_typing wfΣ _  _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ  _ _ R R R
    (dn_whnf_sort Σ Γ Q) (dn_whnf_prod Σ Γ na sa sb A B)
    sorted sorted' results) as agreement.
  dependent destruction agreement.
  - now eapply deep_whne_not_sort.
  - match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
Qed.

(** On a constructor the discriminator computes to a sort; on a neutral
    scrutinee it remains a neutral case. Type injectivity separates these
    results, supplying constructor/neutral no-confusion by the same match. *)
Theorem constructor_eliminator_neutral_no_confusion
    {Γ ci p k u args brs br md id R U Q neutral} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) (tSort R) ->
  convSpec0 typing Σ Γ  (tConstruct ci.(ci_ind) k u args) neutral U ->
  whne Σ Γ neutral -> assumption_context br.(bcontext) ->
  br.(bbody) = lift0 (context_assumptions br.(bcontext)) (tSort Q) ->
  False.
Proof.
  intros declared relevant selected arity typed converted neutralHead assumptions body.
  assert (matches : convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p neutral brs) (tSort R)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  pose proof (constructor_case_iota declared relevant selected arity typed) as reduced.
  rw (iota_red_constant_branch _ _ _ _ _ assumptions body arity) in reduced.
  assert (results : convSpec0 typing Σ Γ  (tSort Q)
    (tCase ci p neutral brs) (tSort R)).
  { eapply conv_Trans;
      [exact (typing_closed_context typed)|now apply conv_Sym|exact matches]. }
  assert (stuck : whne Σ Γ (tCase ci p neutral brs)).
  { eapply dn_whne_case;
      [exact declared|exact relevant|exact (conv_typing wfΣ _  _ _ _ converted).2
      |exact neutralHead]. }
  destruct (conv_typing wfΣ _  _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ  _ _ R R R
    (dn_whnf_sort Σ Γ Q) (dn_whnf_ne Σ Γ _ stuck) sorted sorted' results) as agreement.
  dependent destruction agreement.
  - now eapply deep_whne_not_sort.
  - match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
Qed.

End ValueInjectivity.

End AbstractPositivity.

Set Default Goal Selector "!".
