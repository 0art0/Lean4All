(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalComparison PCUICComputationalNormalCertification PCUICNormalForms PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICClosedTyp PCUICConversionChain PCUICCtxInst PCUICGlobalEnv PCUICAnnotatedProjection PCUICEquality PCUICCases PCUICCumulativitySpec PCUICAstUtils PCUICAnnotatedSpine PCUICConversionBoundary PCUICSize PCUICContextSubst PCUICAnnotatedBeta PCUICLiftSubst PCUICAlphaAdmissible PCUICCaseInstantiation PCUICSubslet PCUICSubstitution PCUICGuardSpecification PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp PCUICContextConversionTyp PCUICRenameTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete TemplateBidirectional TemplateAnnotationSearch PCUICSafeConversionView TemplateIndCheck.
From MetaRocq.PCUIC Require PCUICTelescopeType PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.SafeChecker Require TemplateBlockReadback TemplateConstructorReadback.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require PCUICCaseParameters TemplateCaseTyping TemplateRecursiveTyping PCUICSafeConversion.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia Logic.Eqdep_dec.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From Equations.Prop Require DepElim.

(** * TemplateAnnotationCompleteness *)
Import PCUICNormalComparisonInduction.
(** * Typing and head-exposure lemmas shared by direct checking *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICClosedTyp PCUICConversionChain PCUICCtxInst.
Import PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalComparison PCUICComputationalNormalCertification.
Import PCUICSafeConversionComplete TemplateBidirectional TemplateAnnotationSearch.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse.
Local Abbreviation whnf := PCUICDeepNormal.whnf.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SortCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (normalize : annotated_head_exposure (Σ)).

(** The exposure certificate of a type that is already weak-head normal. *)
Lemma exposure_refl Γ A :
  forall s, typing Σ Γ A (tSort s) ->
    typing Σ Γ A (tSort s) * convSpec0 typing Σ Γ  A A (tSort s).
Proof. intros s hA. exact (hA, conv_Refl typing Σ Γ  A (tSort s) hA). Qed.

(** Retype a term along an exposure of its type. *)
Lemma exposed_transport_cert {Γ t A X} (ht : typing Σ Γ t A)
    (convs : forall s, typing Σ Γ A (tSort s) ->
      typing Σ Γ X (tSort s) * convSpec0 typing Σ Γ  A X (tSort s)) :
    typing Σ Γ t X.
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [s hA].
  destruct (convs s hA) as [hX conv].
  eapply type_Conv; [exact ht|exact hX|exact conv].
Qed.
End SortCompleteness.

Section HeadAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (normalize : annotated_head_exposure (Σ)).

(** Uniqueness relates the two assigned types by a chain of conversions and
    lifts.  When neither weak-head form is a lift, the chain collapses to an
    agreement of their weak-head constructors.  (Without that premise the
    statement is false: [t : nat] and [t : tUp Set Type1 nat].) *)
Lemma inferred_type_head_agreement {Γ t I E X}
    (inferred : typing Σ Γ t I) (assigned : typing Σ Γ t E)
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * convSpec0 typing Σ Γ  I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X)
    (expected_normal : TypingCertificates.whnf Σ Γ E)
    (core : PCUICChainCollapse.lift_core X = X)
    (expected_core : PCUICChainCollapse.lift_core E = E) : deep_type_ctor_agree Σ Γ  E X.
Proof.
  pose proof (hX := exposed_transport_cert wfΣ inferred convs).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) assigned) as [s hE].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hX) as [sX hXs].
  exact (PCUICChainCollapse.chain_ctor_agree wfΣ hNorm hInj hE hXs expected_normal normal
    expected_core core (typing_unique wfΣ Γ t E X assigned hX)).
Qed.

(** A function's inferred head is a product even if its initially inferred
    type differs from the product supplied by declarative typing. *)
Lemma inferred_product_head {Γ t I na sA sB A B X}
    (inferred : typing Σ Γ t I)
    (assigned : typing Σ Γ t (tProd na sA sB A B))
    (convs : forall s, typing Σ Γ I (tSort s) ->
      typing Σ Γ X (tSort s) * convSpec0 typing Σ Γ  I X (tSort s))
    (normal : TypingCertificates.whnf Σ Γ X)
    (core : PCUICChainCollapse.lift_core X = X) :
    {na' & {sA' & {sB' & {A' & {B' & X = tProd na' sA' sB' A' B'}}}}}.
Proof.
  pose proof (agreement := inferred_type_head_agreement inferred assigned convs normal
    (TypingCertificates.dn_whnf_prod Σ Γ na sA sB A B) core eq_refl).
  destruct (deep_product_agreement_left agreement) as [na' [sA' [sB' [A' [B' [shape rest]]]]]].
  now exists na', sA', sB', A', B'.
Qed.
End HeadAgreement.

(** * TemplateMetadataCompleteness *)
Set Default Goal Selector "1".
Import PCUICNormalComparisonInduction.
(** * Typing and universe lemmas for annotated metadata *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedProjection PCUICWfUniverses PCUICEquality PCUICCases PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalForms.
Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record validation_settings {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  validation_environment : wf Σ;
  validation_injectivity : DeepTypeCtorInjStatement Σ;
  validation_normalization : TypingCertificates.DeepNormalizationIn Σ;
  validation_comparison_injectivity : DeclarativeComparisonInjectivity Σ;
  validation_normalizer : annotated_head_exposure (Σ);
  validation_guard : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}
}.

Arguments validation_environment {cf gc pc pst Σ} _.
Arguments validation_injectivity {cf gc pc pst Σ} _.
Arguments validation_normalization {cf gc pc pst Σ} _.
Arguments validation_comparison_injectivity {cf gc pc pst Σ} _.
Arguments validation_normalizer {cf gc pc pst Σ} _.
Arguments validation_guard {cf gc pc pst Σ} _ _ _ _.

(** * TemplateConstructorSortCompleteness *)
Set Default Goal Selector "1".
(** Elimination permissions and universe bounds survive recovery of fields. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICContextConversionTyp.
Import TemplateIndCheck PCUICTelescopeType PCUICEnvUniverses TemplateBidirectional TemplateEnvWalk TemplateBlockReadback TemplateConstructorReadback.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma constructor_context_sorts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) Γ Δ us
    (typed : sorts_local_ctx (lift_typing typing) Σ Γ Δ us) :
  assumption_sorts Δ = us.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in us, typed |- *; cbn in *.
  - destruct us; [reflexivity|contradiction].
  - exact (ih _ typed.1).
  - destruct us as [|u us]; [contradiction|].
    destruct typed as [tail [_ [equal]]]. now rw (ih _ tail) equal.
Qed.

Lemma source_constructor_sorts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    kn m i body indices cds us
    (typed : All2 (on_constructor (lift_typing typing) Σ kn m i body indices) cds us) :
  map (fun cd => assumption_sorts cd.(cstr_args)) cds = us.
Proof.
  induction typed as [|cd universes cds us constructor tail ih]; cbn; [reflexivity|].
  now rw (constructor_context_sorts _ _ _ _ constructor.(on_cargs)) ih.
Qed.

(** * TemplateProjectionFieldCompleteness *)
Set Default Goal Selector "1".
(** Projection metadata reconstructed from recovered constructor fields. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICToTemplate.
Import TemplateBidirectional TemplateEnvWalk TemplateIndCheck PCUICIndProjCheck TemplateBlockReadback.
Import DepElim.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma mapi_indices {A B} (f : nat -> B) (xs : list A) k :
  mapi_rec (fun i _ => f i) xs k = map f (seq k #|xs|).
Proof. induction xs in k |- *; cbn; [reflexivity|now rw IHxs]. Qed.

Lemma generated_projection_sorts kn i u params args npars raws :
  map proj_sort (proj_bodies kn i u params args npars raws) =
  proj_sorts params args #|raws|.
Proof.
  unfold proj_bodies, proj_sorts. rw map_mapi.
  transitivity (mapi (fun k (_ : Ast.Env.projection_body) =>
    match nth_error (field_decls params args) (context_assumptions args - S k) with
    | Some d => d.(decl_sort) | None => Sort.type0 end) raws).
  - apply mapi_ext. intros k rp. unfold proj_body_of.
    destruct nth_error; reflexivity.
  - exact (mapi_indices _ raws 0).
Qed.

Section Metadata.
Context {cf : checker_flags} {gc : GuardChecker}.

(** The only condition on the raw projection here is its field name. Types,
    sorts and relevance are reconstructed from the recovered field itself. *)
Theorem generated_projection_fields m body cd kn i raws
    (projections : body.(ind_projs) = proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) raws)
    (names : forall k rp, nth_error raws k = Some rp ->
      {d & (nth_error (field_decls m.(ind_params) cd.(cstr_args))
        (context_assumptions cd.(cstr_args) - S k) = Some d) *
        (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}) :
  Alli (fun k p => Box (on_projection m body kn i cd k p)) 0 body.(ind_projs).
Proof.
  rw projections. apply forall_nth_error_Alli. intros k p lookup. constructor.
  unfold proj_bodies in lookup. rw nth_error_mapi in lookup.
  destruct (nth_error raws k) as [rp|] eqn:raw_lookup; cbn in lookup;
    [|discriminate lookup]. injection lookup as <-.
  destruct (names k rp raw_lookup) as [d [field_lookup field_name]].
  unfold on_projection, field_decls in field_lookup |- *.
  rw field_lookup. unfold proj_body_of. rw field_lookup.
  constructor; cbn.
  - exact field_name.
  - rw projections generated_projection_sorts. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem generated_projections_correct m body cd kn i indices raws
    (single_constructor : #|body.(ind_ctors)| = 1)
    (no_indices : #|indices| = 0)
    (elimination : body.(ind_kelim) = Some IntoAny)
    (finite : m.(ind_finite) = BiFinite)
    (count : #|raws| = context_assumptions cd.(cstr_args))
    (projections : body.(ind_projs) = proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) raws)
    (names : forall k rp, nth_error raws k = Some rp ->
      {d & (nth_error (field_decls m.(ind_params) cd.(cstr_args))
        (context_assumptions cd.(cstr_args) - S k) = Some d) *
        (binder_name d.(decl_name) = nNamed rp.(Ast.Env.proj_name))}) :
  on_projections m kn i body indices cd.
Proof.
  constructor; try assumption.
  - rw projections /proj_bodies mapi_length. exact count.
  - exact (generated_projection_fields m body cd kn i raws projections names).
Qed.
End Metadata.

(** * TemplateElaborationCompleteness *)
Set Default Goal Selector "1".
Import PCUICNormalComparisonInduction.
(** * Conversion agreement for executable annotation recovery

    The reference judgment is [annotation_derivation]. Its reconstructions
    need not have identical annotations or inferred types: casts can change
    the assigned type, and product exposure can choose convertible caches.
    These lemmas compare reconstructions using PCUIC conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionChain PCUICConversionBoundary PCUICWfUniverses PCUICEquality PCUICGlobalEnv PCUICCtxInst PCUICSize.
Import PCUICContextConversionTyp.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComplete.
Import TemplateBidirectional TemplateAnnotationSearch PCUICSafeConversionComplete.
Import Equations.
Import ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICChainCollapse PCUICNormalForms PCUICQuotReductRetyping.
From MetaRocq.PCUIC Require Import PCUICTelescopeWf PCUICClosedTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AssignmentAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma reconstructed_subject_retype {Γ t t' A B}
    (subjects : convSpec0 typing Σ Γ  t t' A)
    (assigned : typing Σ Γ t B) : convSpec0 typing Σ Γ  t t' B.
Proof.
  exact (conversion_retype wfΣ subjects assigned).
Qed.
End AssignmentAgreement.

Section ApplicationAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** A reconstruction typed at an inductive type agrees with the reference
    one: chains between inductive types collapse to conversions. *)
Lemma reconstructed_inductive_conversion {Γ t t' i u l i' u' l'}
    (subjects : convSpec0 typing Σ Γ  t t' (tInd i u l))
    (assigned : typing Σ Γ t' (tInd i' u' l')) :
  {s & convSpec0 typing Σ Γ  (tInd i u l) (tInd i' u' l') (tSort s)} +
  var_nodes (Σ := Σ) Γ (tInd i u l) (tInd i' u' l').
Proof.
  pose proof (endpoints := conv_typing wfΣ Γ  t t' _ subjects).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) endpoints.1) as [s sorted].
  destruct (chain_ind_collapse wfΣ hNorm hInj sorted
    (typing_unique wfΣ Γ t' _ _ endpoints.2 assigned)) as [converted|nodes].
  - left. exists s. exact converted.
  - right. exact nodes.
Qed.

(** Product injectivity recovers every cache comparison needed by application
    congruence from the two typings of the reconstructed function. *)
Lemma reconstructed_application_conversion
    {Γ na na' sA sA' sB sB' A A' B B' f f' a a'}
    (heads : convSpec0 typing Σ Γ  f f' (tProd na sA sB A B))
    (arguments : convSpec0 typing Σ Γ  a a' A)
    (new_head : typing Σ Γ f' (tProd na' sA' sB' A' B')) :
  convSpec0 typing Σ Γ
    (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (subst0 [a] B).
Proof.
  pose proof (hf' := (conv_typing wfΣ _  _ _ _ heads).2).
  pose proof (hc := typing_unique wfΣ Γ f' _ _ hf' new_head).
  destruct (conv_typing wfΣ _  _ _ _ heads) as [hf hf'L].
  destruct (conv_typing wfΣ _  _ _ _ arguments) as [ha ha'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_head) as [r' hp'].
  pose proof (annotated_prod_decl hp) as hj.
  pose proof (annotated_prod_decl hp') as hj'.
  pose proof (inversion_Prod_codom hp) as hB.
  pose proof (inversion_Prod_codom hp') as hB'.
  destruct (chain_product_collapse wfΣ hNorm hInj hp hc) as [chA _].
  pose proof (chain_product_codomains wfΣ hNorm hInj hp hc) as chB.
  pose proof (unlift_TypUniv hj) as hAs.
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (normal_ctx_bridge_vass_chain wfΣ (normal_ctx_bridge_refl wfΓ)
    (typing_wf_local hB) (typing_wf_local hB') chA) as bridge.
  pose proof (conv_App typing Σ Γ  na na f f' a a' A A B B sA sA sB sB
    eq_refl (eq_sort_refl sA)
    (typing_wf_sort wfΣ hAs)
    (eq_sort_refl sB) (typing_wf_sort wfΣ hB)
    hj (conv_Refl typing Σ Γ  A (tSort sA) hAs)
    (conv_Refl typing Σ _  B (tSort sB) hB) heads arguments) as c1.
  pose proof (normal_app_codomain_transport wfΣ Γ Γ na na' sA sA' sB sB' A A' B B' f' a'
    (normal_ctx_bridge_refl wfΓ) bridge hj hB hj' hB' hf'L new_head ha' (chain_sym chB)) as c2.
  pose proof (conversion_retype wfΣ c2 (conv_typing wfΣ _  _ _ _ c1).2) as c2'.
  exact (conv_Trans typing Σ Γ  _ _ _ _ (typing_closed_context ha) c1 c2').
Qed.
End ApplicationAgreement.

Section ContextAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A related domain extends context conversion. The right-hand typing
    decoration is obtained from conversion itself. *)
Lemma reconstruction_context_assumption {Γ Γ' na na' s s' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (domains : convSpec0 typing Σ Γ  A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vass na s A) (Γ' ,, vass na' s' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vass; [exact names|exact sorts|].
  split; [exact domains|exact (conv_typing wfΣ Γ  A A' (tSort s) domains).2].
Qed.

Lemma reconstruction_context_definition {Γ Γ' na na' s s' b b' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (values : convSpec0 typing Σ Γ  b b' A)
    (domains : convSpec0 typing Σ Γ  A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vdef na s b A) (Γ' ,, vdef na' s' b' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vdef; [exact names|exact sorts| |].
  - split; [exact values|exact (conv_typing wfΣ Γ  b b' A values).2].
  - split; [exact domains|exact (conv_typing wfΣ Γ  A A' (tSort s) domains).2].
Qed.
End ContextAgreement.

Section BinderAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The two reconstructed domains determine convertible binder sorts and
    therefore the same relevance. *)
Lemma reconstructed_domain_sort {Γ A A' s s'}
    (domains : convSpec0 typing Σ Γ  A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) : compare_sort Σ Conv s s'.
Proof.
  exact (sort_of_type_unique wfΣ hNorm hInj
    (conv_typing wfΣ Γ  A A' (tSort s) domains).2 sorted).
Qed.

Lemma reconstructed_product_conversion
    {Γ na sA sA' sB sB' A A' B B'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : convSpec0 typing Σ Γ  A A' (tSort sA))
    (new_codom : typing Σ (Γ ,, vass na sA' A') B' (tSort sB'))
    (codomains : convSpec0 typing Σ (Γ ,, vass na sA A)  B B' (tSort sB)) :
  convSpec0 typing Σ Γ
    (tProd na sA sB A B) (tProd na sA' sB' A' B') (tSort (Sort.sort_of_product sA sB)).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains new_domain).
  pose proof (old_decl := recovered_assumption old_domain relevance).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_abs wfΓ old_decl).
  pose proof (contexts := reconstruction_context_assumption wfΣ
    (conv_ctx_refl wfΓ) (eq_binder_annot_refl na) sorts domains).
  pose proof (new_codom_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_codom).
  pose proof (codom_sorts := reconstructed_domain_sort codomains new_codom_old).
  eapply conv_Prod; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ new_domain).
  - exact (typing_wf_sort wfΣ new_codom).
Qed.
End BinderAgreement.

Section DefinitionAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma reconstructed_let_conversion
    {Γ na sA sA' sB A A' B B' value value' body body'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : convSpec0 typing Σ Γ  A A' (tSort sA))
    (values : convSpec0 typing Σ Γ  value value' A)
    (old_codom : typing Σ (Γ ,, vdef na sA value A) B (tSort sB) )
    (bodies : convSpec0 typing Σ (Γ ,, vdef na sA value A)  body body' B)
    (new_body : typing Σ (Γ ,, vdef na sA' value' A') body' B') :
  convSpec0 typing Σ Γ
    (tLetIn na sA value A body B) (tLetIn na sA' value' A' body' B') (subst0 [value] B).
Proof.
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm domains new_domain).
  pose proof (old_value := (conv_typing wfΣ Γ  value value' A values).1).
  pose proof (old_decl := recovered_definition old_domain relevance old_value).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_def wfΓ old_decl).
  pose proof (contexts := reconstruction_context_definition wfΣ
    (conv_ctx_refl wfΓ) (eq_binder_annot_refl na) sorts values domains).
  pose proof (new_body_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_body).
  pose proof (wf_new := typing_wf_local new_body).
  pose proof (new_decl := (All_local_env_tip wf_new).2). cbn in new_decl.
  pose proof (back := conv_ctx_sym (wfΣ := wfΣ) wf_old wf_new contexts).
  pose proof (body_new := context_conversion_typing (wfΣ := wfΣ) back wf_new
    (conv_typing wfΣ _  body body' B bodies).2).
  pose proof (codom_new := context_conversion_typing (wfΣ := wfΣ) back wf_new old_codom).
  pose proof (c1 := conv_LetIn typing Σ Γ  na na value value' A A' B B sA sA' sB body body'
    (eq_binder_annot_refl na) sorts (typing_wf_sort wfΣ new_domain) old_decl values domains
    (conv_Refl typing Σ _  B (tSort sB) old_codom) bodies).
  pose proof (c2 := conv_zeta typing Σ Γ  na A' body' value' B sA' sB
    new_decl body_new codom_new).
  pose proof (c2' := conversion_retype wfΣ c2 (conv_typing wfΣ _  _ _ _ c1).2).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_body) as [sB' hB'].
  pose proof (c3 := conv_zeta typing Σ Γ  na A' body' value' B' sA' sB'
    new_decl new_body hB').
  pose proof (c3' := conv_Sym typing Σ Γ  _ _ _ c3).
  pose proof (c3'' := conversion_retype wfΣ c3' (conv_typing wfΣ _  _ _ _ c2').2).
  pose proof (closed := typing_closed_context old_value).
  exact (conv_Trans typing Σ Γ  _ _ _ _ closed c1
    (conv_Trans typing Σ Γ  _ _ _ _ closed c2' c3'')).
Qed.
End DefinitionAgreement.

Section ExecutableCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Application nodes produced by the derivation have a head outside an
    application node and a nonempty argument list. *)
Definition application_shape (raw : Ast.term) : Type :=
  match raw with
  | Ast.tApp f args => (Ast.isApp f = false) * (0 < #|args|)
  | _ => unit
  end.
End ExecutableCompleteness.

(** * TemplateGlobalApplicationCompleteness *)
Set Default Goal Selector "1".
Import PCUICNormalComparisonInduction.
(** * Completeness of applications with inductive and constructor heads *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICConversionBoundary PCUICGlobalEnv PCUICCases PCUICEquality PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICSafeConversionComplete TemplateBidirectional TemplateAnnotationSearch.
Import PCUICContextConversionTyp.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint application_head (raw : Ast.term) : Ast.term :=
  match raw with Ast.tApp head _ => application_head head | _ => raw end.

Lemma application_head_mkApps raw args : application_head (Ast.mkApps raw args) = application_head raw.
Proof. destruct raw, args; reflexivity. Qed.

Section ApplicationOrigin.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ)).

Lemma sort_assigned_not_product {Γ t s na sA sB A B}
    (typed : typing Σ Γ t (tSort s)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj hNorm typed function
    (exposure_refl Γ (tSort s)) (TypingCertificates.dn_whnf_sort Σ Γ s) eq_refl)
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.

Lemma inductive_assigned_not_product {Γ t ind u args na sA sB A B}
    (typed : typing Σ Γ t (tInd ind u args)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj hNorm typed function
    (exposure_refl Γ (tInd ind u args)) (TypingCertificates.dn_whnf_ind Σ Γ ind u args) eq_refl)
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.
End ApplicationOrigin.

Section ApplicationCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma application_head_nonapp raw (canonical : Ast.isApp raw = false) : application_head raw = raw.
Proof. destruct raw; try reflexivity; discriminate canonical. Qed.
End ApplicationCompleteness.

(** * TemplateCaseCompleteness *)
Set Default Goal Selector "1".
Import PCUICIndProjCheck.
Import PCUICNormalComparisonInduction.
(** * Completeness of case annotation recovery components *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
Import PCUICUnivSubstitutionConv.
Import PCUICCaseParameters PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch TemplateCaseTyping.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BranchCertificateChecking.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ)).

(** Once the canonical constructor has the declaration's instantiated
    conclusion, the motive argument walk is obtained from that conclusion's
    inductive argument walk. No typing of the generated branch result type
    is required. *)
Lemma reconstructed_branch_spine {Γ ci md id p Δ indices c}
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (shape : wf_predicate md id p)
    (instance : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
    (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    (hwPredicate : wf_local Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p))
    (hwΔ : wf_local Σ (Γ ,,, Δ))
    (conclusion : typing Σ (Γ ,,, Δ)
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))
      (tSort id.(ind_sort)@[p.(puinst)]))
    (constructor : typing Σ (Γ ,,, Δ) c
      (tInd ci.(ci_ind) p.(puinst) (map (lift0 #|Δ|) p.(pparams) ++ indices))) :
    ctx_inst (typing Σ) (Γ ,,, Δ) (indices ++ [c])
      (List.rev (lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p))).
Proof.
  pose (lifted := {| puinst := p.(puinst); pparams := map (lift0 #|Δ|) p.(pparams);
    pcontext := p.(pcontext); preturn := tRel 0; psort := p.(psort); pindices := indices |}).
  assert (lifted_shape : wf_predicate md id lifted).
  { destruct shape as [parameters names]. split; [now cbn; rw length_map|exact names]. }
  assert (context : case_predicate_context ci.(ci_ind) md id lifted =
    lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p)).
  { symmetry. exact (lift_recovered_predicate_context wfΣ #|Δ| declared shape). }
  assert (hwLifted : wf_local Σ ((Γ ,,, Δ) ,,, case_predicate_context ci.(ci_ind) md id lifted)).
  { rw context. exact (weakening_wf_local (wfΣ := wfΣ) hwPredicate hwΔ). }
  rw -context.
  exact (predicate_ctx_inst (wfΣ := wfΣ) (p := lifted) hwΔ declared lifted_shape instance
    hwLifted cache (typed_inductive_arguments wfΣ declared conclusion) constructor).
Qed.
End BranchCertificateChecking.

Section EventualBranches.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (infer : nat -> forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).

End EventualBranches.

(** * TemplateFixpointCompleteness *)
Set Default Goal Selector "1".
Import PCUICNormalComparisonInduction.
(** * Completeness of recursive definition reconstruction *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICLiftSubst PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICAlphaAdmissible PCUICGuardSpecification PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
Import PCUICSafeConversionView TemplateBidirectional TemplateRecursiveTyping TemplateAnnotationSearch.
Import PCUICToTemplate.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition recursive_wellformed kind ds : bool :=
  match kind with Fix => wf_fixpoint Σ ds | CoFix => wf_cofixpoint Σ ds end.

(** These hypotheses concern the kernel's abstract guard and its syntactic
    recursive-block checks. They supply neither typing nor search success.
    This readback-only premise is too strong for general guarded recursion:
    [TemplateRecursiveCompatibilityTests] proves that it excludes guarded
    cofix blocks with a saturated, nonempty inductive result. Equal erasures
    also admit an unsaturated application, rejected by [check_one_cofix].
    The completeness results below remain
    conditional on this premise; they do not establish its realizability. *)
Definition annotation_recursive_compatibility : Type :=
  forall kind Γ Γ' raw ds out,
    conv_ctx Σ Γ' Γ ->
    All2 definition_readback raw (map translate_definition ds) ->
    All2 definition_readback raw (map translate_definition out) ->
    guard kind Σ Γ ds -> recursive_wellformed kind ds ->
    guard kind Σ Γ' out * recursive_wellformed kind out.

End Completeness.

(** * TemplateProjectionCompleteness *)
Set Default Goal Selector "1".
Import PCUICIndProjCheck.
Import PCUICNormalComparisonInduction.
(** * Completeness of projection annotation recovery *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICAlphaCase PCUICUnivSubstitutionConv.
Import PCUICContextConversionTyp.
Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch.
Import PCUICToTemplate.
Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotated_head_exposure (Σ))

  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Records with projections have no indices: their saturated inductive
    telescope consists precisely of their parameters. *)
Lemma projection_parameter_telescope {p md id cd pd}
    (declared : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection declared) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.
End ProjectionCompleteness.

(** * TemplateTypingCompleteness *)
Set Default Goal Selector "1".
(** Typing inversion and erased application-shape lemmas for direct checking. *)
Import PCUICNormalComparisonInduction.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICEquality PCUICCtxInst PCUICConversionBoundary PCUICCases PCUICLiftSubst PCUICSubstitution.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import PCUICSafeConversion PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch.
Import Equations.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma erased_application_shape t : application_shape (trans t).
Proof.
  revert t. fix ih 1. intro t. destruct t as [n|i|n args|s|S S' A|na sA sB A B|na sA sB A B b|
    na s b A body B|na sA sB A B f a|c u|ind u args|ind k u args|
    ci p c brs|pr u args s c|ds n|ds n|p|T s' f];
    ci p c brs|pr u args s c|ds n|ds n|p | ind value ];
    cbn [trans application_shape]; try exact tt.
  - exact (ih A).
  - pose proof (ih f) as shape.
    destruct (trans f); cbn [Ast.mkApps application_shape] in *;
      try (split; [reflexivity|cbn; lia]).
    destruct shape as [head arguments]. split; [exact head|].
    rw List.length_app. cbn. lia.
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct (map trans args); cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct p as [tag value]. destruct value; exact tt.
  - exact (ih f).
Qed.
