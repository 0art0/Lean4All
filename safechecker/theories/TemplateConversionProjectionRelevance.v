(* Distributed under the terms of the MIT license. *)
(** Relevance of record scrutinees retained by primitive projections. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICIrrelevantFields.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase
  PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionSingleton TemplateConversionComparison TemplateSyntaxEquality.


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape
 TemplateConversionCaseSimulation.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.


Fixpoint template_assumption_sorts (ctx : context) : list sort :=
 match ctx with
 | [] => []
 | d :: tail => match d.(decl_body) with
   | None => d.(decl_sort) :: template_assumption_sorts tail
   | Some _ => template_assumption_sorts tail end
 end.

Lemma template_subst_context_sorts values k ctx :
 map decl_sort (subst_context values k ctx) = map decl_sort ctx.
Proof.
 induction ctx as [|d ctx ih]; [reflexivity|].
 rw subst_context_snoc /= ih. reflexivity.
Qed.

Lemma template_smash_context_sorts acc ctx :
 map decl_sort (smash_context acc ctx) = map decl_sort acc ++ template_assumption_sorts ctx.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in acc |- *.
 - now rw app_nil_r.
 - cbn [smash_context template_assumption_sorts]. rw ih template_subst_context_sorts. reflexivity.
 - cbn [smash_context template_assumption_sorts]. rw ih map_app /= -app_assoc. reflexivity.
Qed.

Lemma template_assumption_sorts_app ctx tail :
 template_assumption_sorts (ctx ++ tail) = template_assumption_sorts ctx ++ template_assumption_sorts tail.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_assumption_sorts_length ctx :
 #|template_assumption_sorts ctx| = context_assumptions ctx.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_sorts_local_ctx_assumptions {cf : checker_flags}
 (Σ : global_env_ext) Γ ctx us :
 sorts_local_ctx (lift_typing typing) Σ Γ ctx us -> template_assumption_sorts ctx = us.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in us |- *; destruct us as [|u us]; cbn; try contradiction.
 - reflexivity.
 - intros [tail typed]. now apply ih.
 - intros [tail typed]. apply ih in tail. exact tail.
 - intros [tail [typed ->]]. f_equal. now apply ih.
Qed.

Lemma template_sprop_projection_field {cf : checker_flags} (Σ : global_env_ext) Γ params args us k d
 (sorted : sorts_local_ctx (lift_typing typing) Σ Γ args us)
 (proofs : forallb Sort.is_sprop us = true)
 (bound : k < context_assumptions args)
 (selected : nth_error (smash_context [] (args ++ params)) k = Some d) :
 Sort.is_sprop d.(decl_sort) = true.
Proof.
 pose proof (named := template_sorts_local_ctx_assumptions Σ Γ args us sorted).
 pose proof (mapped := f_equal (option_map decl_sort) selected).
 rw -nth_error_map template_smash_context_sorts /= template_assumption_sorts_app in mapped.
 rw nth_error_app1 in mapped; [now rw template_assumption_sorts_length|].
 rw named in mapped. cbn in mapped.
 apply forallb_All in proofs. exact (nth_error_all mapped proofs).
Qed.

Section ProjectionRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_sprop_record_projection_sort {p md id cd pd}
 (declared : declared_projection Σ p md id cd pd)
 (irrelevant : id.(ind_sort) = sSProp) : Sort.is_sprop pd.(proj_sort) = true.
Proof.
 destruct (on_declared_projection (wfΣ := wfΣ) declared)
   as [[block ctors] [[[cargs projections] bound] field]].
 pose (body := (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 declared))).2).
 pose proof (constructors := body.(onConstructors)).
 pose proof (size := All2_length constructors).
 rw ctors in size constructors.
 destruct body.(ind_cunivs) as [|cs [|cs' css]] eqn:universes; cbn in size; try lia.
 depelim constructors.
 pose proof (args_sorted := on_cargs o).
 assert (proof_relevance : id.(ind_relevance) = Irrelevant).
 { pose proof (compat := body.(ind_relevance_compat)). rw irrelevant in compat. now symmetry. }
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (on_projs_elim _ _ _ _ _ _ projections). reflexivity. }
 assert (noindices : id.(ind_indices) = []).
 { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ projections). }
 pose proof (proof_fields := irrelevant_constructor_fields_no_indices (wfΣ := wfΣ)
   (proj1 (proj1 declared)) proof_relevance allowed (proj2 (proj1 declared)) noindices).
 pose proof (proofs := assumptions_prop_sorts args_sorted proof_fields).
 unfold on_projection in field.
 destruct (nth_error (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))
   (context_assumptions cd.(cstr_args) - S p.(proj_arg))) as [d|] eqn:selected; [|contradiction].
 rw (on_proj_sort _ _ _ _ _ _ _ field).
 eapply template_sprop_projection_field; [exact args_sorted|exact proofs| |exact selected].
 lia.
Qed.

Lemma template_relevant_projection_scrutinee (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) {Γ p u pars s c T source_sort md id cd pd}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_projection Σ p md id cd pd) :
 Sort.is_sprop id.(ind_sort)@[u] = false.
Proof.
 destruct id.(ind_sort) eqn:ind_sort; try reflexivity.
 exfalso.
 pose proof (field := template_sprop_record_projection_sort declared ind_sort).
 destruct (inversion_tProj typed)
   as [md' [id' [cd' [pd' [declared' [cu [scrutinee [count [walk [canonical sorts]]]]]]]]]].
 destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared') as [-> [-> [-> ->]]].
 assert (proof_field : Sort.is_sprop pd'.(proj_sort)@[u] = true).
 { destruct pd'.(proj_sort); try discriminate field; reflexivity. }
 change (Sort.is_sprop (subst_instance_sort u pd'.(proj_sort)) = true) in proof_field.
 pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ sorts).
 assert (proof_sort : Sort.is_sprop s = true) by congruence.
 pose proof (principal := template_source_head_typing wfΣ typed
   (head_Proj Σ Γ p u pars s c md' id' cd' pd' declared')).
 eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
 - exists source_sort. split; [exact sorted|].
   destruct source_sort; try discriminate nonproof; reflexivity.
 - exists s. split; [exact canonical|].
   destruct s; try discriminate proof_sort; reflexivity.
Qed.
End ProjectionRelevance.
