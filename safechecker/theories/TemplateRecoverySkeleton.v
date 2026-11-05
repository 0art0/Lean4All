(* Distributed under the terms of the MIT license. *)
(** Structural facts about erased PCUIC terms used by direct checking. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICSize
  PCUICLiftSubst PCUICClosed PCUICTyping PCUICAnnotatedSpine PCUICCtxInst
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness  TemplateGlobalApplicationCompleteness
  TemplateFixpointCompleteness   PCUICPositivityAnnotations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition ordinary_template_head (raw : Ast.term) :=
  match raw with Ast.tInd _ _ | Ast.tConstruct _ _ _ => false | _ => true end.

Lemma typed_function_ordinary_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ t T} (typed : typing Σ Γ t T) :
  forall na sA sB A B, typing Σ Γ t (tProd na sA sB A B) ->
    ordinary_template_head (application_head (trans t)).
Proof.
  depind typed; cbn [trans application_head ordinary_template_head];
    try (intros; reflexivity).
  - intros. rw application_head_mkApps. eapply IHtyped2; eauto.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply (sort_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Ind; eassumption.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply (inductive_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Construct; eassumption.
  - intros. destruct p as [tag [i|f|st|arr]]; reflexivity.
  - intros. eapply IHtyped1; eauto.
  - intros. exfalso. eapply (sort_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Up; eassumption.
  - intros. eapply IHtyped1; eauto.
  - intros. eapply IHtyped1; eauto.
Qed.

Section Subjects.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation hInj := settings.(validation_injectivity).

Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).
End Subjects.

Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation hInj := settings.(validation_injectivity).

End Recovery.
