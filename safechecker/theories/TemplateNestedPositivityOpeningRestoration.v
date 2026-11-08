(* Distributed under the terms of the MIT license. *)
(** Opening a declared container preserves a typed computational representative
    through any older restoration stack, up to lift erasure. Actual arguments may contain older
    markers, and the input representative's annotation caches may differ.
    The new symbolic field is never assigned a typing judgment. Its restored
    representative is typed in either sort mode. Existing Prop-mode kernel resources yield
    hereditary source accessibility. This establishes the invariant at one
    opening, not a well-founded order on repeated openings. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICSubslet
 PCUICSubstitution PCUICWeakeningTyp PCUICUnivSubstitutionTyp PCUICGlobalEnv PCUICSigmaCalculus PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv PCUICNormalInjectivity
 PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityTypedAbstraction PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationAccessibility PCUICNestedPositivityRestorationStack
 PCUICNestedPositivityRestorationSubstitution PCUICNestedPositivityFreshness
 PCUICNestedPositivitySourceAnnotations PCUICNestedPositivitySourceNormalization
 TemplateNestedPositivityNormalization PCUICPositivitySkeleton
 TemplateNestedPositivityInstantiatedNormalization TemplateDirectKernelEnvironment
 PCUICNestedPositivityTypeNormalization PCUICNestedPositivityTypeRestoration
 PCUICNestedPositivitySourceTyping PCUICNestedPositivitySortedSourceTyping PCUICPositivityStaged
 PCUICNestedPositivityRestorationComputation PCUICPositivityPreservation TemplateNestedPositivityInstantiation
 TemplateNestedPositivityTypedFieldReadback.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp PCUICLiftSubst PCUICInduction.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restore_marker_fresh_instance_erasure marker owner parameters u actual t
 (free:no_ind_occ marker.(inductive_mind)t):
 lift_erasure(nested_restore_marker marker owner parameters(nested_constructor_instance u actual t))
  (nested_constructor_instance u(map(nested_restore_marker marker owner parameters)actual)t).
Proof.
 unfold nested_constructor_instance.
 pose proof(nested_restore_marker_substitution_erasure marker owner(subst_instance u t)
   (List.rev actual)0 parameters)as erased.
 rw map_lift0 in erased. cbn in erased.
 rw (nested_restore_marker_absent marker owner(subst_instance u t))in erased;
 [now rw no_ind_occ_subst_instance|].
 first[exact erased|rw map_rev in erased;exact erased|rw -map_rev;exact erased].
Qed.
Theorem nested_restore_markers_fresh_instance_erasure entries u actual t
 (free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)t)entries):
 lift_erasure(nested_restore_markers entries(nested_constructor_instance u actual t))
  (nested_constructor_instance u(map(nested_restore_markers entries)actual)t).
Proof.
 induction free.
 - cbn[nested_restore_markers]. rw map_id. apply lift_erasure_refl.
 - cbn[nested_restore_markers].
   eapply lift_erasure_trans;[eapply nested_restore_marker_erasure;exact IHfree|].
   eapply lift_erasure_trans;[apply nested_restore_marker_fresh_instance_erasure;exact p|].
   unfold nested_constructor_instance. rw map_map. apply lift_erasure_refl.
Qed.
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(source_wf:wf_ext_wk Σ)(injectivity:Property1 Σ)(neutral_heads:DeclarativeNeutralInjectivity Σ)
 (source_norm:TypingCertificates.DeepNormalizationIn Σ)
 (universes:universes_decl)(instance:Instance.t)
 (consistent:consistent_instance_ext (Σ.1,universes)Σ.2 instance).
Let target := (Σ.1,universes).
Let wfΣ : wf Σ := wf_ext_wk_wf _ source_wf.
Lemma nested_restoration_instantiated_typing Γ parameters actual t T
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev actual)(subst_instance instance parameters))
 (typed:typing Σ parameters t T):
 typing target Γ(nested_constructor_instance instance actual t)(nested_constructor_instance instance actual T).
Proof.
 pose proof(typing_subst_instance (wfΣ:=source_wf)consistent typed)as instantiated.
 pose proof(weaken_ctx (Σ:=target)(wfΣ:=wfΣ)Γ local instantiated)as weakened.
 exact(substitution (Σ:=target)(wfΣ:=wfΣ)(Δ:=[])valid weakened).
Qed.
Theorem nested_opening_restored_representative_from_typing entries owner marker nrec parameters Γ actual restored_actual output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (restored:typing Σ(smash_context [] parameters)
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output)T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 exists(nested_constructor_instance instance restored_actual
   (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output)).
 split.
 - eapply nested_restoration_instantiated_typing;eassumption.
 - rw(nested_restore_marker_actual_instance marker owner parameters output instance actual nrec count marker_free).
   assert(free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)
     (nested_restore_marker marker owner(firstn nrec(to_extended_list(smash_context [] parameters)))output))entries).
   { eapply All_impl;[exact older|]. intros entry missing.
     eapply typing_undeclared_inductive_absent;[exact wfΣ|exact missing|exact restored]. }
   eapply lift_erasure_trans;[exact(nested_restore_markers_fresh_instance_erasure entries instance actual _ free)|].
   unfold nested_constructor_instance. apply lift_erasure_subst;[|apply lift_erasure_refl].
   now apply All2_rev.
Qed.
Theorem nested_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 eapply nested_opening_restored_representative_from_typing;try eassumption.
 eapply nested_fresh_abstraction_restoration_typing;[exact wfΣ|exact injectivity|exact neutral_heads|exact source_norm|exact fresh|exact abstraction|exact param_instance|exact typed].
Qed.
Theorem nested_typed_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:typed_abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative,typing target Γ representative (nested_constructor_instance instance restored_actual T) *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 eapply nested_opening_restored_representative_from_typing;try eassumption.
 eapply nested_fresh_typed_abstraction_restoration_typing;[exact wfΣ|exact injectivity|exact neutral_heads|exact source_norm|exact fresh|exact abstraction|exact typed].
Qed.
Theorem nested_opening_restored_representative entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 ∑ representative U,typing target Γ representative U *
 lift_erasure(nested_restore_markers entries
   (nested_restore_marker marker owner(firstn nrec actual)(nested_constructor_instance instance actual output)))
  representative.
Proof.
 destruct(nested_opening_restored_representative_at entries owner marker owner_instance nrec parameters Γ actual restored_actual
   source output T older fresh count marker_free abstraction param_instance typed same_actual local valid)as[representative[typed' same]].
 exists representative,(nested_constructor_instance instance restored_actual T). now split.
Qed.
Context(target_injectivity:Property1 target)(normalization:TypingCertificates.DeepNormalizationIn target)
 (comparison:DeclarativeComparisonInjectivity target)(prop_mode:use_sprop=false).
Theorem nested_opening_symbolic_source_accessible entries owner marker owner_instance nrec parameters Γ actual restored_actual source output T
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (count:#|actual|=context_assumptions parameters)
 (marker_free:All(no_ind_occ marker.(inductive_mind))actual)
 (abstraction:abstract_nested_constructor Σ owner marker owner_instance nrec
    (firstn nrec(to_extended_list(smash_context [] parameters)))
    (smash_context [] parameters)source output)
 (param_instance:nested_parameter_instance (Σ:=Σ) owner owner_instance(smash_context [] parameters)
    (firstn nrec(to_extended_list(smash_context [] parameters))))
 (typed:typing Σ(smash_context [] parameters)source T)
 (same_actual:All2 lift_erasure(map(nested_restore_markers entries)actual)restored_actual)
 (local:wf_local target Γ)
 (valid:subslet target Γ(List.rev restored_actual)
    (subst_instance instance(smash_context [] parameters))):
 Acc(nested_source_descent target)(Γ,nested_constructor_instance instance actual output).
Proof.
 destruct(nested_opening_restored_representative entries owner marker owner_instance nrec parameters Γ actual restored_actual
    source output T older fresh count marker_free abstraction param_instance typed same_actual local valid)
  as[representative[U[well_typed same]]].
 eapply nested_restoration_accessibility with(marker:=marker)(owner:=owner)(parameters:=firstn nrec actual);
 [exact wfΣ|exact fresh|].
 eapply nested_restorations_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible (Σ:=target) wfΣ target_injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ well_typed).
Qed.
End Opening.
Section DeclaredOpening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Lemma nested_declared_restoration_heads entries ind md body
 (declared:declared_inductive Σ ind md body)
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries):
 All(fun entry=>ind<>entry.(restoration_marker_head))entries.
Proof.
 destruct(declared_inductive_to_gen (wfΣ:=wfΣ)declared)as[found selected].
 eapply All_impl;[exact fresh|]. intros entry missing same. subst ind.
 unfold declared_minductive_gen in found. rw missing in found. discriminate.
Qed.
End DeclaredOpening.
Section DeclaredOpeningResult.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Theorem nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field s,typing Σ Γ field (tSort s) *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct Σ as[global universes].
 rw(nested_restore_markers_inductive entries(mkInd name 0)u args
   (nested_declared_restoration_heads wfΣ entries _ _ _ (proj1 declared)older))in represents.
 destruct(lift_erasure_ind_inv _ _ _ _ represents)as[represented[head same]]. subst representative.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared)typed)
   as[consistent valid].
 assert(prefix_same:All2 lift_erasure(map(nested_restore_markers entries)(firstn md.(ind_npars)args))
   (firstn md.(ind_npars)represented)).
 { rw -firstn_map. now apply All2_firstn. }
 assert(count:#|firstn md.(ind_npars)args|=context_assumptions md.(ind_params)).
 { pose proof(subslet_length valid)as count.
   rw List.length_rev subst_instance_length smash_context_length in count.
   pose proof(All2_length prefix_same)as lengths.
   rw !length_map in lengths. cbn in count. exact(eq_trans lengths count). }
 destruct(kernel_injectivity assumptions (global,md.(ind_universes))wfΣ)as[source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes))wfΣ)as[source_comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ(proj1(proj1 declared)))as source_wf.
 destruct(nested_declared_constructor_source_sorted (Σ:=(global,universes))(wfΣ:=wfΣ)name md body cd c declared)
   as[S source_typed].
 destruct(kernel_normalization assumptions (global,md.(ind_universes))wfΣ)as[source_norm].
 assert(source_abstraction:abstract_nested_constructor (global,md.(ind_universes))
   (mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output).
 { eapply abstract_nested_constructor_red_impl;[|exact abstraction].
   intros Δ a b reduced. exact(nested_positivity_reduction_universes global universes md.(ind_universes)Δ a b reduced). }
 pose proof(onNpars (on_declared_inductive (proj1 declared)).1)as npars_count.
 assert(param_instance:nested_parameter_instance (Σ:=(global,md.(ind_universes)))(mkInd name 0)(abstract_ind_instance md)
   (smash_context [] md.(ind_params))(firstn nrec(to_extended_list(smash_context [] md.(ind_params))))).
 { rw(nested_constructor_formal_parameters _ _ nrec npars_count).
   exact(nested_formal_parameter_instance (Σ:=(global,universes)) wfΣ name md (mkInd name 0) body nrec
     (proj1 declared) eq_refl npars_count (typing_wf_local source_typed)). }
 destruct(nested_opening_restored_representative_at source_wf source_injectivity (comparison_neutral_injectivity source_comparison) source_norm universes u consistent
     entries (mkInd name 0)marker(abstract_ind_instance md)nrec md.(ind_params)Γ
     (firstn md.(ind_npars)args)(firstn md.(ind_npars)represented)
     (nested_constructor_source name md body cd)output (tSort S) older fresh count
     (All_firstn (n:=md.(ind_npars))marker_free)source_abstraction param_instance source_typed prefix_same
     (typing_wf_local typed)valid)as[field[well_typed same_field]].
 apply sq. exists field,(subst_instance u S). split;[exact well_typed|exact same_field].
Qed.

Theorem nested_declared_typed_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field s,typing Σ Γ field (tSort s) *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct Σ as[global universes].
 rw(nested_restore_markers_inductive entries(mkInd name 0)u args
   (nested_declared_restoration_heads wfΣ entries _ _ _ (proj1 declared)older))in represents.
 destruct(lift_erasure_ind_inv _ _ _ _ represents)as[represented[head same]]. subst representative.
 destruct(nested_typed_inductive_parameters wfΣ _ _ _ _ _ _ _ (proj1 declared)typed)
   as[consistent valid].
 assert(prefix_same:All2 lift_erasure(map(nested_restore_markers entries)(firstn md.(ind_npars)args))
   (firstn md.(ind_npars)represented)).
 { rw -firstn_map. now apply All2_firstn. }
 assert(count:#|firstn md.(ind_npars)args|=context_assumptions md.(ind_params)).
 { pose proof(subslet_length valid)as count.
   rw List.length_rev subst_instance_length smash_context_length in count.
   pose proof(All2_length prefix_same)as lengths.
   rw !length_map in lengths. cbn in count. exact(eq_trans lengths count). }
 destruct(kernel_injectivity assumptions (global,md.(ind_universes))wfΣ)as[source_injectivity].
 destruct(kernel_comparison assumptions (global,md.(ind_universes))wfΣ)as[source_comparison].
 pose proof(declared_inductive_wf_ext_wk global md name wfΣ(proj1(proj1 declared)))as source_wf.
 destruct(nested_declared_constructor_source_sorted (Σ:=(global,universes))(wfΣ:=wfΣ)name md body cd c declared)
   as[S source_typed].
 destruct(kernel_normalization assumptions (global,md.(ind_universes))wfΣ)as[source_norm].
 destruct(nested_typed_opening_restored_representative_at source_wf source_injectivity (comparison_neutral_injectivity source_comparison) source_norm universes u consistent
     entries (mkInd name 0)marker(abstract_ind_instance md)nrec md.(ind_params)Γ
     (firstn md.(ind_npars)args)(firstn md.(ind_npars)represented)
     (nested_constructor_source name md body cd)output (tSort S) older fresh count
     (All_firstn (n:=md.(ind_npars))marker_free)abstraction source_typed prefix_same
     (typing_wf_local typed)valid)as[field[well_typed same_field]].
 apply sq. exists field,(subst_instance u S). split;[exact well_typed|exact same_field].
Qed.

Theorem nested_declared_opening_represented entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 ∥∑ field U,typing Σ Γ field U *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥.
Proof.
 destruct(nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 apply sq. exists field,(tSort s). now split.
Qed.

Theorem nested_declared_opening_type_accessible entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 Acc(nested_type_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct(nested_declared_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_type_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_type_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_type_accessibility_erasure;[|exact same].
 exact(nested_sorted_type_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ sorted).
Qed.

Theorem nested_declared_typed_opening_type_accessible entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:typed_abstract_nested_constructor (Σ.1,md.(ind_universes))(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 Acc(nested_type_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct(nested_declared_typed_opening_sorted entries name c md body cd marker nrec Γ u args representative T output
   older fresh marker_free declared typed represents abstraction)as[[field[s[sorted same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_type_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_type_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_type_accessibility_erasure;[|exact same].
 exact(nested_sorted_type_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ sorted).
Qed.

Context(prop_mode:use_sprop=false).
Theorem nested_declared_opening_restoration entries name c md body cd marker nrec Γ u args representative T output
 (older:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (typed:typing Σ Γ representative T)
 (represents:lift_erasure(nested_restore_markers entries(tInd(mkInd name 0)u args))representative)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
    (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
    (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output):
 (∥∑ field U,typing Σ Γ field U *
  lift_erasure(nested_restore_markers entries
    (nested_restore_marker marker(mkInd name 0)(firstn nrec(firstn md.(ind_npars)args))
      (nested_constructor_instance u(firstn md.(ind_npars)args)output)))field∥) /\
 Acc(nested_source_descent Σ)
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 pose proof(nested_declared_opening_represented entries name c md body cd marker nrec Γ u args
   representative T output older fresh marker_free declared typed represents abstraction)as represented.
 split;[exact represented|].
 destruct represented as[[field[U[well_typed same]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 eapply nested_restoration_accessibility with(marker:=marker)(owner:=mkInd name 0)
   (parameters:=firstn nrec(firstn md.(ind_npars)args));[exact wfΣ|exact fresh|].
 eapply nested_restorations_accessibility with(entries:=entries);[exact wfΣ|exact older|].
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ well_typed).
Qed.
End DeclaredOpeningResult.

