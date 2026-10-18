(* Distributed under the terms of the MIT license. *)
(** Head agreement shared by direct Template comparison proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.


From MetaRocq.SafeChecker Require Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionReadiness.


From MetaRocq.SafeChecker Require Import TemplateConversionGlobalPositive.
From MetaRocq.PCUIC Require Import PCUICSubstCongr.

Inductive template_declarative_head_agree {cf : checker_flags} (Σ : global_env_ext) Γ : term -> term -> Type :=
| tdha_neutral t u : declarative_neutral_agree Σ Γ t u -> template_declarative_head_agree Σ Γ t u
| tdha_ind ind u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tInd ind u args) (tInd ind v other)
| tdha_constructor ind k u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tConstruct ind k u args) (tConstruct ind k v other).
Derive Signature for template_declarative_head_agree.

From MetaRocq.SafeChecker Require Import TemplateConversionNeutralAgreement TemplateConversionGlobalAgreement.
Section AllHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Let compare_at := template_compare_typed n infer sort_of compare.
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
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis head_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.
Hypothesis typed_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis typed_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.


Theorem template_head_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : template_declarative_head_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 assert (neutral_complete : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B -> template_head_ready (trans t) -> template_head_ready (trans u) ->
   declarative_neutral_agree Σ Γ t u ->
   template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true).
 { intros Γ' t' u' A' B' b typed_t typed_u ready_t ready_u related read.
   exact (head_complete _ _ _ _ _ _ typed_t typed_u ready_t ready_u (tdha_neutral Σ Γ' t' u' related) read). }
 depelim agreement.
 - exact (template_neutral_agreement_step wfΣ hInj hNorm translated n heads readers sorts complete
     neutral_sound neutral_complete typed_sound typed_complete left right left_ready right_ready d computed).
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   exact (template_neutral_inductives_agree wfΣ hInj translated n heads sorts complete
     left right declared c a computed).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   exact (template_neutral_constructors_agree wfΣ hInj translated n heads sorts complete
     left right declared c a computed).
Qed.
End AllHeadAgreement.
