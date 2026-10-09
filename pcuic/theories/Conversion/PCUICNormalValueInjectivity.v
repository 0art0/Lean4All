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
  PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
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
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (injective : Property1 Σ).

(** Conversion at any assigned type connects the principal types of the
    endpoints. The conversion derivation is unrestricted, including
    transitivity, symmetry, and changes of type. *)
Lemma converted_types_agree {Γ t u T A B s s'} :
  cumulSpec0 typing Σ Γ Conv t u T ->
  typing Σ Γ t A -> typing Σ Γ u B ->
  typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  whnf Σ Γ A -> whnf Σ Γ B ->
  deep_type_ctor_agree Σ Γ Conv A B.
Proof.
  intros converted left right sortedLeft sortedRight normalLeft normalRight.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [leftAtT rightAtT].
  pose proof (chain_trans
    (typing_unique wfΣ Γ t A T left leftAtT)
    (typing_unique wfΣ Γ u T B rightAtT right)) as types.
  exact (injective Γ Conv A B s s' s normalLeft normalRight sortedLeft sortedRight
    (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
      wfΣ types sortedLeft)).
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

Lemma positive_type_not_product {Γ t A na sa sb X Y} :
  declarative_positive_type Σ Γ A ->
  typing Σ Γ t A -> typing Σ Γ t (tProd na sa sb X Y) -> False.
Proof.
  intros positive atPositive atProduct.
  destruct (annotated_typing_boundary atPositive) as [s sortedPositive].
  destruct (annotated_typing_boundary atProduct) as [r sortedProduct].
  pose proof (converted_types_agree (@cumul_Refl cf typing Σ Γ Conv t A atPositive)
    atProduct atPositive sortedProduct sortedPositive
    (dn_whnf_prod Σ Γ na sa sb X Y) (positive_type_whnf positive)) as agreement.
  destruct (deep_product_agreement_left agreement)
    as [na' [sa' [sb' [X' [Y' [same rest]]]]]].
  destruct positive as [s0|i u args md id declared noeta relevant|
    A0 s0 neutral sorted relevant].
  - discriminate same.
  - discriminate same.
  - rw same in neutral. now eapply deep_whne_not_product.
Qed.

Lemma positive_type_not_eta_record {Γ t A i u args md id} :
  declarative_positive_type Σ Γ A ->
  declared_inductive Σ i md id -> eta_record id = true ->
  typing Σ Γ t A -> typing Σ Γ t (tInd i u args) -> False.
Proof.
  intros positive declared eta atPositive atRecord.
  destruct (annotated_typing_boundary atPositive) as [s sortedPositive].
  destruct (annotated_typing_boundary atRecord) as [r sortedRecord].
  pose proof (converted_types_agree (@cumul_Refl cf typing Σ Γ Conv t A atPositive)
    atRecord atPositive sortedRecord sortedPositive
    (dn_whnf_ind Σ Γ i u args) (positive_type_whnf positive)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [params [md0 [id0 [same rest]]]]].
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
    apply relevance_super.
  - destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal sorted)
      as [T [principal [atPrincipal path]]].
    pose proof (head_type_unique wfΣ principal
      (head_Ind Σ Γ i u args md id declared)) as same.
    rw same in atPrincipal.
    exists (id.(ind_sort)@[u]). exact (atPrincipal, relevant).
  - exists s0. exact (sorted0, relevant).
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

Lemma positive_term_not_projection_scrutinee {Γ c A p u pars s T} :
  declarative_positive_type Σ Γ A -> typing Σ Γ c A ->
  typing Σ Γ (tProj p u pars s c) T -> False.
Proof.
  intros positive typed projected.
  destruct (annotated_projection_inversion projected)
    as [md [id [cd [pd [declared [instance [scrutinee rest]]]]]]].
  exact (positive_type_not_eta_record positive
    (declared_constructor_inductive' (declared_projection_constructor' declared))
    (declared_projection_eta_record declared) typed scrutinee).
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
  pose proof (converted_types_agree
    (@cumul_Refl cf typing Σ Γ Conv c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args) (dn_whnf_ind Σ Γ p.(proj_ind) v pars)) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v' [pars' [md0 [id0 [same rest0]]]]].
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
  cumulSpec0 typing Σ Γ Conv c c' U ->
  typing Σ Γ (tProj p v pars s c') T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (nonrecord_term_not_projection_scrutinee declared nonrecord
    (cumul_typing wfΣ _ _ _ _ _ atInductive).2 projected).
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
  pose proof (converted_types_agree
    (@cumul_Refl cf typing Σ Γ Conv c (tInd i u args) typed)
    typed scrutinee sorted sorted'
    (dn_whnf_ind Σ Γ i u args)
    (dn_whnf_ind Σ Γ ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [params [md0 [id0 [same rest]]]]].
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
  cumulSpec0 typing Σ Γ Conv c c' U ->
  typing Σ Γ (tCase ci p c' brs) T -> False.
Proof.
  intros declared cofinite typed converted eliminated.
  pose proof (conversion_retype wfΣ converted typed) as atInductive.
  exact (cofinite_term_not_case_scrutinee declared cofinite
    (cumul_typing wfΣ _ _ _ _ _ atInductive).2 eliminated).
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
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  ∑ md id cd cd',
    (i = i') ×
    declared_constructor Σ (i, k) md id cd ×
    declared_constructor Σ (i', k') md id cd' ×
    cmp_universe_instance (compare_universe Σ Conv) u u' ×
    cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ (constructor_result_arguments i md cd u args)
      (constructor_result_arguments i' md cd' u' args')
      (List.rev (ind_telescope md id u)).
Proof.
  intro converted.
  destruct (cumul_typing wfΣ _ _ _ _ _ converted) as [left right].
  destruct (constructor_principal_type left)
    as [md [id [cd [declared [leftPrincipal leftPath]]]]].
  destruct (constructor_principal_type right)
    as [md' [id' [cd' [declared' [rightPrincipal rightPath]]]]].
  destruct (annotated_typing_boundary leftPrincipal) as [s sortedLeft].
  destruct (annotated_typing_boundary rightPrincipal) as [s' sortedRight].
  pose proof (converted_types_agree converted leftPrincipal rightPrincipal
    sortedLeft sortedRight
    (dn_whnf_ind Σ Γ i u (constructor_result_arguments i md cd u args))
    (dn_whnf_ind Σ Γ i' u' (constructor_result_arguments i' md' cd' u' args')))
    as agreement.
  destruct (deep_ind_agreement_left agreement)
    as [v [resultArgs [md0 [id0 [same [declared0 [instance [instance' [instances arguments]]]]]]]]].
  unfold cstr_node_type in same.
  injection same as sameInd sameInstance sameArgs.
  subst i' v resultArgs.
  pose proof (declared_constructor_inductive' declared) as declaredInd.
  pose proof (declared_constructor_inductive' declared') as declaredInd'.
  unshelve eapply declared_inductive_to_gen in declaredInd; tea.
  unshelve eapply declared_inductive_to_gen in declaredInd'; tea.
  unshelve eapply declared_inductive_to_gen in declared0; tea.
  destruct (declared_inductive_inj declaredInd declaredInd') as [<- <-].
  destruct (declared_inductive_inj declaredInd declared0) as [<- <-].
  exists md0, id0, cd, cd'.
  exact (eq_refl, (declared, (declared', (instances, arguments)))).
Qed.

Corollary converted_constructor_inductives {Γ i i' k k' u u' args args' T} :
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T -> i = i'.
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same rest]]]]].
  exact same.
Qed.

Corollary converted_constructor_instances {Γ i i' k k' u u' args args' T} :
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i' k' u' args') T ->
  cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof.
  intro converted.
  destruct (converted_constructor_results converted)
    as [md [id [cd [cd' [same [declared [declared' [instances arguments]]]]]]]].
  exact instances.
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
    wfΣ injective spine Γ (tCoFix defs idx) _ decl.(dtype) n r
    typed atPrincipal sorted arity) as [m [B [s [arityB [sortedB converted]]]]].
  destruct (annotated_typing_boundary typed) as [s' sortedInd].
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.arity_concl_ind_head
    wfΣ injective m Γ B i u args s s' s arityB sortedB sortedInd converted) as sameBlock.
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
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) spine) c U ->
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
  cumulSpec0 typing Σ Γ Conv (mkApps (tCoFix defs idx) spine) c U ->
  typing Σ Γ (tProj p v pars s c) T -> False.
Proof.
  intros declared nonrecord typed converted projected.
  exact (converted_nonrecord_term_not_projection_scrutinee
    declared nonrecord typed converted projected).
Qed.

Theorem converted_constructor_cofix_cofinite
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T ->
  md.(ind_finite) = CoFinite.
Proof.
  intros declared converted.
  pose proof (cumul_typing wfΣ _ _ _ _ _ converted).1 as typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [principal [atPrincipal path]]].
  pose proof (head_type_unique wfΣ principal
    (head_Construct Σ Γ i k u args md id cd declared)) as same.
  rw same in atPrincipal.
  assert (atConstructor : cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine)
    (cstr_node_type i md cd u args)).
  { exact (conversion_retype wfΣ converted atPrincipal). }
  exact (cofix_inductive_type_cofinite (declared_constructor_inductive' declared)
    (cumul_typing wfΣ _ _ _ _ _ atConstructor).2).
Qed.

Corollary finite_constructor_not_cofix
    {Γ i k u args defs idx spine T md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  isCoFinite md.(ind_finite) = false ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (mkApps (tCoFix defs idx) spine) T -> False.
Proof.
  intros declared finite converted.
  rw (converted_constructor_cofix_cofinite declared converted) in finite.
  discriminate finite.
Qed.

(** Typing a constructor at an inductive instance compares that instance
    with the constructor's own instance. This supplies the universe check
    needed by iota from declarative type injectivity. *)
Lemma typed_constructor_inductive_instances {Γ i k u args v params} :
  typing Σ Γ (tConstruct i k u args) (tInd i v params) ->
  cmp_universe_instance (compare_universe Σ Conv) u v.
Proof.
  intro typed.
  destruct (constructor_principal_type typed)
    as (md & id & cd & declared & principal & path).
  destruct (annotated_typing_boundary principal) as [s sorted].
  destruct (annotated_typing_boundary typed) as [r sorted'].
  pose proof
    (PCUICComputationalNormalSound.ComputationalSoundness.chain_comparison_at_sort
      wfΣ path sorted) as converted.
  unfold cstr_node_type in sorted, converted.
  destruct (property1_ind_injective injective Γ i u v _ _ s r s
    sorted sorted' converted)
    as (md' & id' & declaration & consistent & consistent' & instances & arguments).
  exact instances.
Qed.

(** Iota's universe check is recovered from typing; it is not an extra
    premise of the eliminator argument. *)
Lemma constructor_case_iota {Γ ci p k u args brs br md id T} :
  declared_inductive Σ ci.(ci_ind) md id ->
  id.(ind_relevance) = Relevant -> nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros declared relevant selected arity typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts typed)
    as (ps & md' & id' & declared' & motive & scrutinee & side & branches).
  pose proof (typed_constructor_inductive_instances scrutinee) as instances.
  eapply PCUICComputationalNormalSound.ComputationalSoundness.iota_step_comparison_injective;
    [exact wfΣ|exact injective|exact declared|exact relevant|exact selected|exact arity
    |now apply normal_instance_eqb_spec|exact typed].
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
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  cumulSpec0 typing Σ Γ Conv
    (iota_red ci.(ci_npar) p args br) (iota_red ci.(ci_npar) p args' br') T.
Proof.
  intros declared relevant selected selected' arity arity' typed converted.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p (tConstruct ci.(ci_ind) k' u' args') brs) T).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  pose proof (constructor_case_iota declared relevant selected arity typed) as left.
  pose proof (constructor_case_iota declared relevant selected' arity'
    (cumul_typing wfΣ _ _ _ _ _ matches).2) as right.
  eapply cumul_Trans; [exact (typing_closed_context typed)|now apply cumul_Sym|].
  eapply cumul_Trans; [exact (typing_closed_context typed)|exact matches|exact right].
Qed.

(** A type-valued discriminator reduces constructor no-confusion to type
    injectivity. It does not need injectivity for neutral term heads. *)
Corollary constructor_eliminator_type_agreement
    {Γ ci p k k' u u' args args' brs br br' md id R U} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br -> nth_error brs k' = Some br' ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  #|args'| = (ci.(ci_npar) + context_assumptions br'.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) (tSort R) ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  whnf Σ Γ (iota_red ci.(ci_npar) p args br) ->
  whnf Σ Γ (iota_red ci.(ci_npar) p args' br') ->
  deep_type_ctor_agree Σ Γ Conv
    (iota_red ci.(ci_npar) p args br) (iota_red ci.(ci_npar) p args' br').
Proof.
  intros declared relevant selected selected' arity arity' typed converted normal normal'.
  pose proof (converted_constructor_case_results declared relevant selected selected'
    arity arity' typed converted) as results.
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  exact (injective Γ Conv _ _ R R R normal normal' sorted sorted' results).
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
  cumulSpec0 typing Σ Γ Conv
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k u' args') U ->
  assumption_context br.(bcontext) -> br.(bbody) = tRel n ->
  nth_error (List.rev (List.skipn ci.(ci_npar) args)) n = Some field ->
  nth_error (List.rev (List.skipn ci.(ci_npar) args')) n = Some field' ->
  cumulSpec0 typing Σ Γ Conv field field' T.
Proof.
  intros declared relevant selected arity arity' typed converted assumptions body fieldAt fieldAt'.
  pose proof (converted_constructor_case_results declared relevant selected selected
    arity arity' typed converted) as results.
  rw (iota_red_field _ _ _ _ _ _ assumptions body fieldAt)
    (iota_red_field _ _ _ _ _ _ assumptions body fieldAt') in results.
  exact results.
Qed.

(** A match returning a sort for one constructor and a product type for
    another distinguishes those constructors by [Property1]. The branch
    results are computed here, rather than supplied as reduction witnesses. *)
Theorem constructor_eliminator_sort_product_no_confusion
    {Γ ci p k k' u u' args args' brs br br' md id R U Q na sa sb A B} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  nth_error brs k = Some br -> nth_error brs k' = Some br' ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  #|args'| = (ci.(ci_npar) + context_assumptions br'.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) (tSort R) ->
  cumulSpec0 typing Σ Γ Conv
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
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ R R R
    (dn_whnf_sort Σ Γ Q) (dn_whnf_prod Σ Γ na sa sb A B)
    sorted sorted' results) as agreement.
  dependent destruction agreement.
  now eapply deep_whne_not_sort.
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
  cumulSpec0 typing Σ Γ Conv (tConstruct ci.(ci_ind) k u args) neutral U ->
  whne Σ Γ neutral -> assumption_context br.(bcontext) ->
  br.(bbody) = lift0 (context_assumptions br.(bcontext)) (tSort Q) ->
  False.
Proof.
  intros declared relevant selected arity typed converted neutralHead assumptions body.
  assert (matches : cumulSpec0 typing Σ Γ Conv
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (tCase ci p neutral brs) (tSort R)).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ typed).
    intros A atA. exact (conversion_retype wfΣ converted atA). }
  pose proof (constructor_case_iota declared relevant selected arity typed) as reduced.
  rw (iota_red_constant_branch _ _ _ _ _ assumptions body arity) in reduced.
  assert (results : cumulSpec0 typing Σ Γ Conv (tSort Q)
    (tCase ci p neutral brs) (tSort R)).
  { eapply cumul_Trans;
      [exact (typing_closed_context typed)|now apply cumul_Sym|exact matches]. }
  assert (stuck : whne Σ Γ (tCase ci p neutral brs)).
  { eapply dn_whne_case;
      [exact declared|exact relevant|exact (cumul_typing wfΣ _ _ _ _ _ converted).2
      |exact neutralHead]. }
  destruct (cumul_typing wfΣ _ _ _ _ _ results) as [sorted sorted'].
  pose proof (injective Γ Conv _ _ R R R
    (dn_whnf_sort Σ Γ Q) (dn_whnf_ne Σ Γ _ stuck) sorted sorted' results) as agreement.
  dependent destruction agreement.
  now eapply deep_whne_not_sort.
Qed.

End ValueInjectivity.
