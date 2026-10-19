(* Distributed under the terms of the MIT license. *)
(** Successful neutral comparison respects declarative head agreement. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionPositive TemplateConversionReadiness
 TemplateConversionGlobalPositive TemplateConversionRecursivePositive TemplateConversionCasePositive.

From MetaRocq.PCUIC Require Import PCUICEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionAgreement TemplateConversionCaseAgreement TemplateConversionRecursiveAgreement.

Lemma template_neutral_constants_agree {cf : checker_flags} {Σ : global_env_ext}
 declarations n Γ kn u v answer
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) (S n) Γ
   (Ast.tConst kn u) (Ast.tConst kn v) = Some answer) : answer = true.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst kn u) (Ast.tConst kn v) then Some true else
   if eqb kn kn then (template_constraint_universes Σ).(template_instance_compare) u v
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tConst kn u) (Ast.tConst kn v));
   [now injection computed|].
 rw template_constraint_instance_eqb in computed.
 assert (equal : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true)
   by (now apply normal_instance_eqb_spec).
 rw equal in computed. now injection computed.
Qed.

Section NeutralAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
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
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis terms_sound : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types_sound : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 declarative_neutral_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 pose proof agreement as original. depelim agreement.
 - rw template_compare_neutral_rels Nat.eqb_refl in computed. now injection computed.
 - eapply template_neutral_constants_agree; eassumption.
 - exact (template_neutral_source_applications_agree wfΣ hInj declarations universes n
     heads readers complete neutral_sound neutral_complete left right eq_refl eq_refl
     left_ready right_ready original computed).
 - exact (template_neutral_cases_agree wfΣ translated n complete left right original computed).
 - exact (template_neutral_projections_agree wfΣ declarations universes n neutral_complete
     left right left_ready right_ready original computed).
 - exact (template_neutral_recursive_agree wfΣ hInj hNorm declarations universes n terms_sound types_sound complete
     false left right original computed).
 - exact (template_neutral_recursive_agree wfΣ hInj hNorm declarations universes n terms_sound types_sound complete
     true left right original computed).
Qed.
End NeutralAgreement.
