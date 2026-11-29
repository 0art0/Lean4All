(** Frozen Boolean-only stage for checked numeral validation. Keep this
    independent of worker and character reification. *)
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPrimitiveFree
 PCUICNatBoolean PCUICNatBooleanInjectivity PCUICNatLiteralShape PCUICNatLiteralSyntax
 PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionTwoContexts
 TemplateConversionSplitNeutrals TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanEvaluator TemplateNatBooleanBackend TemplateCertifiedStrategy.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHead TemplateNatBooleanFrameValidation
 TemplateConversionHeadRanks TemplateConversionPartial.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From MetaRocq.TemplatePCUIC Require Import TemplateNatBooleanType.

Definition arithmetic_basic_head_boolean_hint (key : kername) :=
 String.prefix "[""Bool""]@" key.2 || eqb key.2 "Bool" || String.prefix "Bool@" key.2.

Fixpoint arithmetic_basic_head_boolean_family all (available : Ast.Env.global_declarations) : option kername :=
 match available with
 | [] => None
 | (key,Ast.Env.InductiveDecl _) :: tail =>
    if arithmetic_basic_head_boolean_hint key then match template_boolean_literal_type all (mkInd key 0) with
    | Some _ => Some key | None => arithmetic_basic_head_boolean_family all tail end
    else arithmetic_basic_head_boolean_family all tail
 | _ :: tail => arithmetic_basic_head_boolean_family all tail
 end.
Lemma arithmetic_basic_head_boolean_family_checked all available key :
 arithmetic_basic_head_boolean_family all available = Some key ->
 exists A, template_boolean_literal_type all (mkInd key 0) = Some A.
Proof.
 induction available as [|[name declaration] tail ih]; [discriminate|].
 destruct declaration; [exact ih|].
 change ((if arithmetic_basic_head_boolean_hint name then
   match template_boolean_literal_type all (mkInd name 0) with
   | Some _ => Some name | None => arithmetic_basic_head_boolean_family all tail end
   else arithmetic_basic_head_boolean_family all tail) = Some key ->
   exists A, template_boolean_literal_type all (mkInd key 0) = Some A).
 destruct (arithmetic_basic_head_boolean_hint name); [|exact ih].
 destruct (template_boolean_literal_type all (mkInd name 0)) as [A|] eqn:checked.
 - intro same. injection same as <-. eauto.
 - exact ih.
Qed.
Definition arithmetic_basic_boolean_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match arithmetic_boolean_reify raw, arithmetic_basic_head_boolean_family declarations declarations with
   | Some expression, Some boolean =>
     if arithmetic_boolean_is_call expression then
      direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
      direct_bind (arithmetic_boolean_evaluate declarations universes valid_sort valid_instance (mkInd boolean 0) expression)
        (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit)))))
     else p_ret None
   | _, _ => p_ret None end
 | _ => p_ret None
 end.
Definition arithmetic_basic_boolean_head_selected declarations q :=
 match q with
 | split_local (request_whnf _ raw) =>
   match arithmetic_boolean_reify raw with Some e => arithmetic_boolean_is_call e && arithmetic_boolean_scalar_candidates_ready declarations e | None => false end
 | _ => false
 end.

Section Refinement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).


Lemma arithmetic_basic_boolean_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_basic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
   cbn [arithmetic_basic_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct request; cbn [arithmetic_basic_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct (arithmetic_boolean_reify t) as [expression|] eqn:parsed;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_basic_head_boolean_family declarations declarations) as [boolean|] eqn:family;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct arithmetic_boolean_is_call; [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
   [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[bit|] [evaluated returned]];
   [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 destruct (arithmetic_basic_head_boolean_family_checked _ _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
   as [[source [[typed erased] converted]]].
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context source bit local typed converted)
   as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit; head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context source task (literal_nat_type boolean) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|].
   constructor;reflexivity. }
 specialize (run relevant).
 rewrite (arithmetic_boolean_reify_exact t expression parsed) in erased.
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans source)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,erased in run. exact run.
Qed.

Lemma arithmetic_basic_boolean_head_proposal_total :
 proposal_total (arithmetic_basic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_basic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_basic_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct request; cbn [arithmetic_basic_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct (arithmetic_boolean_reify t) as [expression|]; [|eexists;apply hasdef_ret].
   destruct (arithmetic_basic_head_boolean_family declarations declarations) as [boolean|] eqn:family; [|eexists;apply hasdef_ret].
   destruct arithmetic_boolean_is_call; [|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [run accepted]].
   destruct result as [unit|]; [destruct unit|exists None;now apply direct_bind_none].
   destruct (arithmetic_basic_head_boolean_family_checked _ _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression) as [answer evaluated].
   destruct answer as [bit|].
   - exists (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))).
     eapply direct_bind_some;[exact run|]. eapply direct_bind_some;[exact evaluated|apply hasdef_ret].
   - exists None;eapply direct_bind_some;[exact run|now apply direct_bind_none]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End Refinement.
