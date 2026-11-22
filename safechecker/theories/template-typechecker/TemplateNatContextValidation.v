(* Distributed under the terms of the MIT license. *)

(** Validate the original context with a supplied certified, acyclic backend. *)

From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatArithmeticBackend TemplateCertifiedStrategy.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

Definition arithmetic_context_with_backend declarations universes
 (backend : template_split_driver declarations universes) valid_sort valid_instance context :=
 direct_bind (@direct_context declarations universes (completed_direct_signatures declarations) backend
  valid_sort valid_instance (fun _ _ _ => false) [] context) (fun _ =>
 p_ret (if arithmetic_context_same (direct_context_view declarations valid_instance context) context
        then Some tt else None)).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Context `{backend : template_split_backend declarations (template_universes Σ)}
 (conversion : direct_conversion_contract Σ declarations backend).
Lemma arithmetic_context_with_backend_correct raw :
 exists result, arithmetic_context_with_backend declarations (template_universes Σ) backend
    valid_sort valid_instance raw ↦ result /\
  match result with
  | Some _ => ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥
  | None => True
  end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.

 assert (guard_valid : direct_recursive_guard_spec (Σ := Σ) (fun _ _ _ => false)).
 { unfold direct_recursive_guard_spec. intros a b c d e f impossible. discriminate impossible. }
 assert (correct : exists result,
  direct_context declarations (template_universes Σ) (backend := backend) valid_sort valid_instance
   (fun _ _ _ => false) [] raw ↦ result /\
  match result with
  | None => True
  | Some ss => ∥ ∑ Δ, wf_local Σ ([] ,,, Δ) *
       (trans_local Δ = direct_context_view declarations valid_instance raw) * (map decl_sort Δ = ss) ∥
  end).
 { exact (direct_context_correct wfΣ hInj hNorm hComparison environment conversion
    valid_sort valid_instance sorts instances _ guard_valid [] localenv_nil raw). }
 destruct correct as [[ss|] [executed sound]].
 - destruct sound as [[Γ [[local erased] sizes]]].
   unfold arithmetic_context_with_backend.
   destruct (arithmetic_context_same (direct_context_view declarations valid_instance raw) raw) eqn:same.
   + exists (Some tt). split.
     * eapply direct_bind_some; [exact executed|]. apply hasdef_ret.
     * apply sq. exists Γ. split; [now rewrite app_context_nil_l in local|].
       rewrite erased. now apply arithmetic_context_same_sound.
   + exists None. split; [|exact I].
     eapply direct_bind_some; [exact executed|]. apply hasdef_ret.
 - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Lemma arithmetic_context_with_backend_validated raw :
 arithmetic_context_with_backend declarations (template_universes Σ) backend valid_sort valid_instance raw ↦ Some tt ->
 ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥.
Proof.
 intros observed. destruct (arithmetic_context_with_backend_correct raw) as [result [computed sound]].
 destruct computed as [defined get]. destruct observed as [defined' get'].
 assert (same : result = Some tt).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 now subst result.
Qed.

End Correctness.
