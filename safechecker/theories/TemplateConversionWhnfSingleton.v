(* Distributed under the terms of the MIT license. *)
(** Weak-head certification of singleton case evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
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
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionSingleton TemplateConversionComparison TemplateSyntaxEquality.


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfCaseGuard TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

From MetaRocq.SafeChecker Require Import TemplateConversionSingletonPreparation TemplateConversionWhnfSimulation
 PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalComparison.

Lemma template_certified_step_conversion {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) {Γ t u T}
 (step : C.whred1 Σ Γ t u) (typed : typing Σ Γ t T) : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 pose (computed := certified_head_derivation_computation wfΣ hNorm hInj bridge _ step T typed).
 pose (red := D.dn_red_step Σ Γ t u u computed (D.dn_red_refl Σ Γ u)).
 exact (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red typed).2.
Qed.

Section SingletonHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_singleton_whnf_origin_step {Γ ci p c brs T source_sort raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (template_singleton_prepare declarations head sort_of infer compare (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) as [reduct|] eqn:prepared.
 - pose proof (not_fixed := template_singleton_preparation_no_fixed_point wfΣ hInj hNorm hComparison
     translated universes n heads readers sorts comparisons d typed sorted nonproof prepared).
   rw template_whnf_case_next in read.
   rw (template_singleton_prepared_evaluation _ _ _ _ _ _ _ _ _ _ _ _ prepared) not_fixed in read.
   destruct (template_singleton_preparation_progress wfΣ hInj hNorm hComparison translated universes n
     heads readers sorts comparisons d typed prepared) as [[result [[step typed_result] erased]]].
   rw -erased in read.
   pose proof (converted := template_certified_step_conversion wfΣ hNorm hInj hComparison step typed).
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof converted read).
 -
 pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
   d.(D.ic_declared) d.(D.ic_constraints) typed).
 destruct parts as [returned [scrutinee [side rest]]].
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 rw template_whnf_case_next in read. fold trans in read.
 unfold template_case_step in read.
 unfold template_singleton_prepare in prepared.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance) in read, prepared.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
   (f_equal (map template_erased_branch) d.(D.ic_one_branch))
   (template_singleton_permission d rawid body) in read, prepared.
 cbn [map] in read, prepared.
 destruct (infer (trans_local Γ) (trans c)) as [rawtype|] eqn:read_c; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [rawhead|] eqn:exposed; [|discriminate].
 destruct (AstUtils.decompose_app rawhead) as [h args] eqn:decomposed.
 destruct h; try discriminate.
 destruct (eqb ind ci.(ci_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 destruct (template_exposed_reader_origin wfΣ universes n heads readers scrutinee read_c exposed)
   as [[H [erased inferred]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sH sortedH].
 assert (source_head : AstUtils.decompose_app (trans H) = (Ast.tInd ci.(ci_ind) u, args)).
 { now rw erased. }
 destruct (template_trans_inductive_inv wfΣ hInj sortedH source_head)
   as [values [shape values_erased]]. subst H args.
 destruct (template_singleton_motive_from_exposed_head wfΣ d hInj hNorm typed inferred block body)
   as [R [motive left]].
 rw skipn_map motive in read, prepared.
 pose proof (parameters := template_case_parameters wfΣ d.(D.ic_declared) side).
 pose proof (consistent := D.ncc_instance _ _ _ _ _ _ d.(D.ic_constraints)).
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters d.(D.ic_branch_context))
   -(template_singleton_branch_context d) in read, prepared.
 cbn [template_erased_branch] in read, prepared.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in read, prepared.
 fold trans in read, prepared.
 change (Ast.bbody (template_erased_branch d.(D.ic_branch))) with (trans d.(D.ic_branch).(bbody)) in read, prepared.
 destruct (infer (trans_local (D.ic_context d)) (trans d.(D.ic_branch).(bbody)))
   as [rawB|] eqn:read_body; [|discriminate].
 pose proof (old_body := template_singleton_body_typing wfΣ d typed).
 destruct (readers _ _ _ _ old_body read_body) as [[B [erasedB inferredB]]].
 rw -erasedB in read, prepared.
 set (Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 destruct (sort_of (trans_local (D.ic_context d)) (trans (lift0 #|Δ| R)))
   as [read_sort|] eqn:read_sorting; [|discriminate].
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
     (trans (lift0 #|Δ| R)) (trans B)) as [accepted|] eqn:compared; [|discriminate].

   destruct accepted.
   + destruct (template_singleton_reduct_trans d) as [substitution [computed reduct]].
     rw trans_local_length in computed. rw computed /= reduct in prepared. discriminate.
   + pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     cbn [map] in raw_branches. rw -raw_branches in read. injection read as <-.
     pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
     destruct (sorts _ _ _ _ Ltyped read_sorting) as [Lread].
     destruct (template_singleton_runtime_rejection_whnf wfΣ hNorm hInj hComparison compare complete
       d typed left inferredB Lread compared) as [normal].
     exact (template_whnf_origin_self typed normal eq_refl).
Qed.


Theorem template_irrelevant_case_whnf_origin_step {Γ ci p c brs T source_sort raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (template_relevant_irrelevant_case_shape wfΣ hNorm typed sorted nonproof declared irrelevant)
   as [[constructors branches]|[d]].
 - subst brs.
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw template_whnf_case_next /template_case_step in read. fold trans in read.
   rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) irrelevant
     (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in read.
   change (Some (trans (tCase ci p c [])) = Some raw) in read. injection read as <-.
   eapply template_whnf_origin_self; [exact typed| |reflexivity].
   apply D.dn_whnf_ne. eapply D.dn_whne_case_empty; eassumption || reflexivity.
 - exact (template_singleton_whnf_origin_step d typed sorted nonproof read).
Qed.
End SingletonHead.
