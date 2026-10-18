(* Distributed under the terms of the MIT license. *)
(** Conversion preserved by every returned record-field comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICConstructorObserver PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive TemplateConversionRecord.

From MetaRocq.PCUIC Require Import PCUICProjectionConversion PCUICSubslet.


Section RecordFieldAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variables (infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Lemma template_record_field_agrees {Γ ind md inst params t u k pd answer}
 (converted : ∥ ∑ A, cumulSpec0 typing Σ Γ Conv
   (template_record_projection ind md inst params t k pd)
   (template_record_projection ind md inst params u k pd) A ∥)
 (computed : template_record_field_operation infer sort_of compare (trans_local Γ)
   ind md.(ind_npars) (trans t) (trans u) k = Some answer) : answer = true.
Proof.
 destruct converted as [[A converted]].
 pose proof (left := (cumul_typing wfΣ _ Conv _ _ _ converted).1).
 unfold template_record_field_operation in computed.
 change (infer (trans_local Γ) (Ast.tProj (mkProjection ind md.(ind_npars) k) (trans t))) with
   (infer (trans_local Γ) (trans (template_record_projection ind md inst params t k pd))) in computed.
 destruct (infer (trans_local Γ) (trans (template_record_projection ind md inst params t k pd)))
   as [rawF|] eqn:read; [|discriminate].
 destruct (readers _ _ _ _ left read) as [[F [erasedF typedF]]].
 pose proof (atF := conv_retarget (wfΣ := wfΣ) converted typedF).
 rw -erasedF in computed.
 destruct (sort_of (trans_local Γ) (trans F)) as [s|] eqn:read_sort; [|discriminate].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedF) as [sf sortedF].
 destruct (sorts _ _ _ _ sortedF read_sort) as [readF].
 change (compare (trans_local Γ) (trans F) s
   (trans (template_record_projection ind md inst params t k pd))
   (trans (template_record_projection ind md inst params u k pd)) = Some answer) in computed.
 exact (complete _ _ _ _ _ _ readF typedF (cumul_typing wfΣ _ Conv _ _ _ atF).2 atF computed).
Qed.
End RecordFieldAgreement.

Lemma template_compare_fields_agree {X} (check : nat -> option bool) k (fields : list X) answer
 (components : forall j x b, nth_error fields j = Some x -> check (k + j)%nat = Some b -> b = true)
 (computed : template_compare_fields check k fields = Some answer) : answer = true.
Proof.
 induction fields as [|x fields ih] in k, answer, components, computed |- *.
 - now injection computed.
 - cbn [template_compare_fields] in computed.
   destruct (check k) as [b|] eqn:checked; [|discriminate].
   pose proof (yes := components 0 x b eq_refl ltac:(now rw Nat.add_0_r)). subst b.
   eapply ih; [|exact computed]. intros j y verdict selected read.
   apply (components (S j) y verdict selected). now rw Nat.add_succ_r.
Qed.

Section RecordLoopAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {Γ ind md id cd inst params t u}
 (declared : declared_constructor Σ (ind, 0) md id cd) (record : eta_record id = true)
 (left : typing Σ Γ t (tInd ind inst params)) (right : typing Σ Γ u (tInd ind inst params)).
Variables (infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_record_loop_agrees answer
 (converted : cumulSpec0 typing Σ Γ Conv t u (tInd ind inst params))
 (computed : template_compare_fields
   (template_record_field_operation infer sort_of compare (trans_local Γ)
     ind md.(ind_npars) (trans t) (trans u)) 0 id.(ind_projs) = Some answer) : answer = true.
Proof.
 eapply template_compare_fields_agree; [|exact computed]. intros k pd b selected checked.
 cbn in checked.
 eapply template_record_field_agrees; [exact wfΣ|exact readers|exact sorts|exact complete| |exact checked].
 exact ((proj1 (template_record_conversion_fields_iff wfΣ declared record left right)) (sq converted) k pd selected).
Qed.
End RecordLoopAgreement.
