(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for direct neutral comparison. *)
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
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionPositive TemplateConversionReadiness
 TemplateConversionGlobalPositive TemplateConversionRecursivePositive TemplateConversionCasePositive.

Section NeutralAcceptance.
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
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis typed_accepts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 compare_at (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_accepts_step {Γ t u A B}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - pose proof (origins := template_neutral_ready_application_origin _ _ _ _ _ _ left_ready right_ready computed).
   rw (template_source_application_origin wfΣ hInj left)
     (template_source_application_origin wfΣ hInj right) in origins.
   destruct (isApp t) eqn:left_app.
   + assert (right_app : isApp u = true) by congruence.
     exact (template_neutral_source_applications_accepts wfΣ hInj declarations universes n
       heads readers sorts terms neutrals shortcuts left right left_app right_app left_ready right_ready computed).
   + assert (right_app : isApp u = false) by congruence.
     pose proof (supported_left := template_source_supported left).
     pose proof (supported_right := template_source_supported right).
     pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _ left_ready right_ready computed).
     destruct t; try discriminate left_app; try contradiction.
     all: destruct u; try discriminate right_app; try contradiction.
     all: try solve [eapply (template_neutral_projections_accepts wfΣ hInj declarations universes n neutrals shortcuts); eassumption].
     all: try solve [eapply (template_neutral_inductives_accepts wfΣ hInj translated n heads sorts terms shortcuts); eassumption].
     all: try solve [eapply (template_neutral_constructors_accepts wfΣ hInj translated n heads sorts terms shortcuts); eassumption].
     all: try solve [eapply (template_neutral_constants_accepts wfΣ declarations n shortcuts); eassumption].
     all: try solve [eapply (template_neutral_recursive_accepts wfΣ hInj hNorm declarations universes n typed_accepts shortcuts false); eassumption].
     all: try solve [eapply (template_neutral_recursive_accepts wfΣ hInj hNorm declarations universes n typed_accepts shortcuts true); eassumption].
     all: try solve [eapply (template_neutral_cases_accepts wfΣ hInj hNorm translated n typed_accepts shortcuts); eassumption].
     all: try discriminate left_ready; try discriminate right_ready.
     all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
     all: try solve [rw template_compare_neutral_rels in computed; injection computed as same;
       apply Nat.eqb_eq in same; subst; sq; now apply cumul_Refl].
     all: try solve [
       lazymatch type of left with typing _ _ ?x _ =>
       lazymatch type of right with typing _ _ ?y _ =>
         destruct (template_neutral_global_spine_trace declarations n (trans_local Γ)
           (template_origin_head x) (template_origin_head y)
           (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
           eq_refl eq_refl shortcut computed) as [impossible _]; contradiction impossible
       end end].
     all: repeat match type of tags with
       | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
       end.
     all: try discriminate tags.
     all: cbn [template_compare_neutral] in computed; rw shortcut in computed; discriminate.
Qed.
End NeutralAcceptance.
