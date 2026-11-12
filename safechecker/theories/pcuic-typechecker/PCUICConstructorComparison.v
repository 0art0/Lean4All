(* Distributed under the terms of the MIT license. *)
(** Constructor conversion read back as a typed argument comparison.

    Finite families use the generated case observers, including elimination
    restricted to Prop. Nonrecord coinductive families use the coinductive
    component of the existing comparison-injectivity hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary
  PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete PCUICNormalSound
  PCUICNormalComparisonSteps PCUICNormalComparisonInduction PCUICComputationalNormalSound
  PCUICConstructorObserver.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Transparent relevance_of_family.

Section ConstructorComparison.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma construct_arguments_conversion_inverse
    {Γ ind ind' k k' inst inst' args args' md id cd A s}
    (family : ind' = ind) (index : k' = k)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (nonrecord : eta_record id = false) (nonproof : Sort.is_sprop s = false)
    (instances : PCUICEquality.cmp_universe_instance (eq_universe Σ) inst inst')
    (hl : ∥ typing Σ Γ (tConstruct ind k inst args) A ∥)
    (hr : ∥ typing Σ Γ (tConstruct ind' k' inst' args') A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (converted : ∥ convSpec0 typing Σ Γ
      (tConstruct ind k inst args) (tConstruct ind' k' inst' args')
      A ∥) :
    ∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args'
      (List.rev (cstr_telescope ind md cd inst)) ∥.
Proof.
  subst ind' k'.
  destruct wfΣ as [wellformed]. destruct hInj as [injective]. destruct hHeads as [quotRetyping].
  destruct hNorm as [normalizes]. destruct hComparison as [comparison].
  destruct hl as [hl]. destruct hr as [hr]. destruct sorted as [sorted].
  destruct converted as [converted].
  assert (source_relevant : is_relevant typing Σ Γ A).
  { exists s. split; [exact sorted|]. constructor.
    destruct s; cbn in nonproof |- *; congruence. }
  assert (relevant : id.(ind_relevance) = Relevant).
  { destruct id.(ind_relevance) eqn:relevance; [reflexivity|].
    exfalso.
    destruct (constructor_at_parameterized_family (wfΣ := wellformed) declared hl)
      as [_ [_ principal]].
    destruct (annotated_typing_boundary (wfΣ := wellformed) principal) as [sp typed_family].
    exact (term_relevance_unique wellformed normalizes injective hl principal source_relevant
      (ComputationalSoundness.annotated_ind_is_irrelevant wellformed
        (proj1 declared) relevance typed_family)). }
  assert (pairs : All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T) args args').
  { destruct (isCoFinite md.(ind_finite)) eqn:finite.
    - refine (coinductive_constructor_arguments Σ
        (comparison_coinductive_constructor_injectivity comparison)
        Γ ind k k inst inst' args args' md id cd _ declared finite nonrecord _ converted).2.
      exact source_relevant.
    - pose proof (declared_finite_relevant_constructor_observer_ready wellformed
        declared relevant finite) as ready.
      destruct (constructor_observer_ready_spec md id ready) as [_ [_ allowed]].
      (* fields by the observers; parameters by the two declared conclusions,
         whose instances agree (TO_REVIEW note 139) *)
      assert (fields : All2 (fun a b => ∑ T, convSpec0 typing Σ Γ  a b T)
        (List.skipn md.(ind_npars) args) (List.skipn md.(ind_npars) args')).
      { destruct allowed as [allowed|prop].
        - exact (parameterized_constructor_fields_convert_with_lets wellformed normalizes injective
            (comparison_neutral_injectivity comparison) declared relevant finite nonrecord allowed converted).
        - exact (prop_constructor_fields_convert_with_lets wellformed normalizes injective
            (comparison_neutral_injectivity comparison) declared relevant prop finite nonrecord
            (declared_prop_constructor_elimination wellformed declared prop) converted). }
      destruct (constructor_at_parameterized_family (wfΣ := wellformed) declared hl)
        as [consistent [count principal]].
      destruct (constructor_at_parameterized_family (wfΣ := wellformed) declared hr)
        as [consistent' [count' principal']].
      destruct (annotated_typing_boundary (wfΣ := wellformed) principal) as [sp sorted0].
      destruct (annotated_typing_boundary (wfΣ := wellformed) principal') as [sp' sorted0'].
      pose proof (ComputationalSoundness.annotated_ind_node_sort wellformed (proj1 declared) sorted0) as nodeL.
      pose proof (ComputationalSoundness.annotated_ind_node_sort wellformed (proj1 declared) sorted0') as nodeR.
      pose proof (PCUICConversionChain.chain_trans
        (PCUICAnnotatedTypingUnique.typing_unique wellformed Γ _ _ _ principal hl)
        (PCUICAnnotatedTypingUnique.typing_unique wellformed Γ _ _ _ hr principal')) as chain.
      pose proof (chain_conversion_at_sort wellformed normalizes injective comparison chain nodeL nodeR
        (proj2 (normal_sort_eqb_spec Σ _ _)
          (PCUICUnivSubstitutionConv.eq_sort_SubstUnivPreserving _ _ inst inst' instances))) as nodes.
      pose proof (conv_ctx_inst_All2 (PCUICSafeConversionElChains.ind_nodes_eq_walk wellformed normalizes injective
        comparison (proj1 declared) instances nodeL nodeR nodes)) as arguments.
      pose proof (All2_firstn _ _ _ _ _ md.(ind_npars) arguments) as parameters.
      rewrite (firstn_app_left _ _ _ (eq_sym count)),
        (firstn_app_left _ _ _ (eq_sym count')) in parameters.
      rewrite <- (firstn_skipn md.(ind_npars) args), <- (firstn_skipn md.(ind_npars) args').
      apply All2_app; [exact parameters|exact fields]. }
  apply sq. eapply conv_ctx_inst_of_conv_pairs; [exact wellformed| |].
  - exact (ComputationalSoundness.constructor_telescope_typing wellformed declared hl).
  - eapply All2_impl; [exact pairs|].
    intros a b [T ab] B typed. exact (conversion_retype wellformed ab typed).
Qed.
End ConstructorComparison.
