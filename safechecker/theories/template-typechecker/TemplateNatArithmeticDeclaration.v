(* Distributed under the terms of the MIT license. *)
(** Constant checking with equation-validated arithmetic. Registration and
    equation checks always use the reference runner, including when constant
    checking itself uses the accelerated runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes PCUICSafeConversionView TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.
From Partial Require Import Partial Util.
Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.

Definition direct_arithmetic_constant_check declarations universes valid_sort valid_instance
 guard retro kn raw :=
 p_bind (direct_constant_declaration declarations universes
  (backend := arithmetic_worker_driver declarations universes valid_sort valid_instance)
  valid_sort valid_instance guard retro kn raw) (fun primary => match primary with
 | Some _ => p_ret (Some (direct_constant_view declarations valid_instance raw))
 | None => p_bind (direct_constant_eta declarations universes
    (backend := arithmetic_worker_driver declarations universes valid_sort valid_instance)
    valid_sort valid_instance guard raw) (fun accelerated => match accelerated with
    | None => p_ret None
    | Some _ => direct_bind (direct_constant_eta declarations universes
        (backend := template_completed_backend declarations universes)
        valid_sort valid_instance guard raw)
       (fun b => p_ret (Some (direct_constant_eta_view declarations valid_instance raw b)))
    end)
 end).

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
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Local Instance certified_backend : template_split_backend declarations (template_universes Σ) :=
 arithmetic_worker_certified_backend wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances.
Local Instance certified_source_reader : template_split_source_reader Σ declarations
 (template_universes Σ) certified_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Let environment := template_completed_environment_view wfΣ declarations translated.
Let head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
 wfΣ hInj hHeads hNorm hComparison translated
 (model := template_split_local_model declarations (template_universes Σ) (backend := certified_backend))
 (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let leaves := template_split_completed_leaves wfΣ translated.

Lemma arithmetic_backend_values Γ t u A s
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer, @template_backend_run declarations (template_universes Σ) certified_backend
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
 (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
Qed.

Definition arithmetic_direct_conversion_contract : direct_conversion_contract Σ declarations certified_backend.
Proof.
 constructor.
 - intros Γ A s typed.
   destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
    as [H [[converted normal] computed]].
   exists H. split.
   + exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
   + apply sq. split; [split; [exact (conv_typing wfΣ _ _ _ _ converted).2|exact converted]|exact normal].
 - intros Γ t u A s left right sorted.
   eapply (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves);
    eauto using arithmetic_backend_values.
 - intros Γ X Y a b hX hY.
   eapply (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison environment head_rule leaves);
    eauto using arithmetic_backend_values.
 - intros Γ X A sX sA hX hA raises.
   eapply (template_backend_conv_complete wfΣ hInj hHeads hNorm hComparison environment head_rule); eauto.
 - intros Γ X A sX sA hX hA.
   eapply (template_backend_conv_total wfΣ hInj hHeads hNorm hComparison environment head_rule); eauto.
 - intros Γ B A sB sA plan hB hA ran.
   eapply (template_backend_conv_sound wfΣ hInj hHeads hNorm hComparison environment head_rule); eauto.
Defined.

Definition arithmetic_direct_check_model : direct_check_model Σ := {|
 direct_model_environment := wfΣ;
 direct_model_injectivity := hInj;
 direct_model_retro := retro;
 direct_model_normalization := hNorm;
 direct_model_comparison := hComparison;
 direct_model_declarations := declarations;
 direct_model_signatures := completed_direct_signatures declarations;
 direct_model_backend := certified_backend;
 direct_model_translation := completed_direct_environment_contract wfΣ declarations translated;
 direct_model_conversion := arithmetic_direct_conversion_contract
|}.

Lemma direct_arithmetic_constant_check_correct
 (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn raw :
 exists result, direct_arithmetic_constant_check declarations (template_universes Σ)
   valid_sort valid_instance guard Σ.1.(retroknowledge) kn raw ↦ result /\
 match result with
 | None => True
 | Some c => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d * (trans_constant_body d = c) ∥ /\
    (c = direct_constant_view declarations valid_instance raw \/
     exists b plan, raw.(Ast.Env.cst_body) = Some b /\
      c = direct_constant_eta_view declarations valid_instance raw
       (template_cumul_elaborate plan (direct_cast_view declarations valid_instance b)))
 end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as translated_environment.
 pose proof arithmetic_direct_conversion_contract as comparison.
 destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
   translated_environment comparison valid_sort valid_instance sorts instances _ guard_valid eq_surface kn raw)
   as [[s|] [computed sound]].
 - exists (Some (direct_constant_view declarations valid_instance raw)). split.
   + unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|apply hasdef_ret].
   + split; [exact sound|now left].
 - destruct (direct_constant_eta_correct wfΣ hInj hNorm hComparison
    translated_environment comparison valid_sort valid_instance sorts instances _ guard_valid kn raw)
    as [[fast|] [fast_run fast_spec]].
   2: { exists None. split; [|exact I]. unfold direct_arithmetic_constant_check.
        eapply hasdef_bind; [exact computed|]. eapply hasdef_bind; [exact fast_run|apply hasdef_ret]. }
   destruct (direct_constant_eta_correct wfΣ hInj hNorm hComparison
    translated_environment (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort valid_instance sorts instances _ guard_valid kn raw) as [[b'|] [ran spec]].
   + exists (Some (direct_constant_eta_view declarations valid_instance raw b')). split.
     * unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|].
       eapply hasdef_bind; [exact fast_run|]. eapply direct_bind_some; [exact ran|apply hasdef_ret].
     * destruct spec as [b [plan [eb [-> d]]]]. split; [exact d|]. right. now exists b, plan.
   + exists None. split; [|exact I]. unfold direct_arithmetic_constant_check.
     eapply hasdef_bind; [exact computed|]. eapply hasdef_bind; [exact fast_run|].
     now apply direct_bind_none.

Qed.
End Correctness.

Definition arithmetic_complete_settings {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations)) :
 direct_complete_settings Σ := {|
 direct_complete_model := arithmetic_direct_check_model
  (retro := settings.(direct_complete_model).(direct_model_retro))
  settings.(direct_complete_model).(direct_model_environment)
  settings.(direct_complete_model).(direct_model_injectivity)
  (direct_model_heads settings.(direct_complete_model))
  settings.(direct_complete_model).(direct_model_normalization)
  settings.(direct_complete_model).(direct_model_comparison)
  settings.(direct_complete_declarations) translated
  settings.(direct_complete_sort) settings.(direct_complete_instance)
  settings.(direct_complete_sorts) settings.(direct_complete_instances);
 direct_complete_sort := settings.(direct_complete_sort);
 direct_complete_instance := settings.(direct_complete_instance);
 direct_complete_sorts := settings.(direct_complete_sorts);
 direct_complete_instances := settings.(direct_complete_instances);
 direct_complete_guard := settings.(direct_complete_guard);
 direct_complete_guard_sound := settings.(direct_complete_guard_sound);
 direct_complete_guard_total := settings.(direct_complete_guard_total)
|}.

Lemma direct_arithmetic_constant_check_complete
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations))
 (forward : direct_forward_translation settings) kn d
 (typed : on_constant_decl (lift_typing typing) Σ kn d) :
 direct_arithmetic_constant_check settings.(direct_complete_declarations) (template_universes Σ)
   settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
   Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
 pose (accelerated := arithmetic_complete_settings settings translated).
 destruct (direct_constant_declaration_complete accelerated forward kn d typed) as [view [s computed]].
 unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|]. cbn beta iota.
 change (direct_constant_view settings.(direct_complete_declarations) settings.(direct_complete_instance)
   (trans_constant_body d) = trans_constant_body d) in view.
 rewrite view. apply hasdef_ret.
Qed.
