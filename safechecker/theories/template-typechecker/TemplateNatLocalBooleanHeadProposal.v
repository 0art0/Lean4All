(* Distributed under the terms of the MIT license. *)
(** Closed local data may hide an otherwise literal Boolean computation.
    Expansion is only candidate discovery: the original term is independently
    typed and compared to the candidate by the completed, non-arithmetic
    backend. No local proof body is reduced and no conversion verdict cached. *)
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal
 TemplateNatCheckedNumeral TemplateNatBooleanEvaluator TemplateNatWorkerBooleanEvaluator
 TemplateDirectConversionModel TemplateNatBooleanFrameValidation.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Utils Require Import utils CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatBoolean PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionSplitTotality
 TemplateDirectCheck TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanHead TemplateCertifiedStrategy TemplateNatArithmeticValidation
 TemplateConversionSplitNeutrals TemplateConversionHeadRanks PCUICSafeConversionView.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

Definition arithmetic_local_data_entry (n : nat) (d : TemplateBasicAst.context_decl Ast.term) :=
 match d.(TemplateBasicAst.decl_name).(binder_relevance), d.(TemplateBasicAst.decl_body) with
 | Relevant, Some body => if Ast.closedn 0 body then body else Ast.tRel n
 | _, _ => Ast.tRel n
 end.
Definition arithmetic_local_data_candidate (context : Ast.Env.context) raw :=
 TemplateSyntaxSharing.shared_subst0 (mapi arithmetic_local_data_entry context) raw.

(** Discovery is only useful at a Boolean-operation head. Reject other local
    requests before examining contexts or performing substitution. *)
Definition arithmetic_local_boolean_surface raw :=
 match raw with Ast.tApp function _ =>
   match arithmetic_boolean_hint function with Some _ => true | None => false end
 | _ => false end.

Definition arithmetic_local_boolean_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   if negb (arithmetic_local_boolean_surface raw) || Ast.closedn 0 raw then p_ret None else
   let candidate := arithmetic_local_data_candidate context raw in
   if negb (Ast.closedn 0 candidate) || eqb_template_term raw candidate then p_ret None else
   match arithmetic_worker_boolean_reify declarations candidate,
         arithmetic_head_boolean_family declarations declarations with
   | Some expression, Some boolean =>
     if arithmetic_worker_boolean_is_call expression then
     direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
     direct_bind (arithmetic_worker_boolean_evaluate declarations universes valid_sort valid_instance (mkInd boolean 0) expression) (fun bit =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance (mkInd boolean 0) context raw) (fun _ =>
     p_bind (@infer_template_backend_conversion declarations universes
       (template_completed_backend declarations universes) context raw candidate)
       (fun converted => p_ret (match converted with
        | Some true => Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))
        | _ => None end)))))
     else p_ret None
   | _, _ => p_ret None end
 | _ => p_ret None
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

Lemma arithmetic_local_boolean_check_correct boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ raw :
 wf_local Σ Γ ->
 exists answer, arithmetic_numeral_term_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd boolean 0) (trans_local Γ) raw ↦ answer /\
 match answer with None => True | Some _ =>
  ∥ ∑ source, typing Σ Γ source (literal_nat_type boolean) * (trans source = raw) ∥ end.
Proof.
 intro local. unfold arithmetic_numeral_term_check.
 change (Ast.tInd (mkInd boolean 0) []) with (trans (literal_nat_type boolean)).
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type boolean) (s := Sort.type1); eauto.
 - exact (arithmetic_boolean_type_typing view found Γ local).
 - eapply arithmetic_frame_infer_correct; eauto.
Qed.
Lemma arithmetic_local_boolean_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
   cbn [arithmetic_local_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct request; cbn [arithmetic_local_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct (negb (arithmetic_local_boolean_surface t) || Ast.closedn 0 t); [apply arithmetic_validation_return_inv in observed;discriminate|].
 set (candidate := arithmetic_local_data_candidate Γ t) in *.
 destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);
   [apply arithmetic_validation_return_inv in observed;discriminate|].
 destruct (arithmetic_worker_boolean_reify declarations candidate) as [expression|] eqn:parsed;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_head_boolean_family declarations declarations) as [boolean|] eqn:family;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct arithmetic_worker_boolean_is_call; [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
   [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[bit|] [evaluated rest2]];
   [|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[unit|] [original_checked rest3]];
   [destruct unit|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[[]|] [compared returned]];
   try (apply arithmetic_validation_return_inv in returned;discriminate).
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 destruct (arithmetic_head_boolean_family_checked _ _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 pose proof (arithmetic_worker_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
 destruct (@arithmetic_worker_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
   as [[source [[typed erased] converted]]].
 rewrite (arithmetic_worker_boolean_reify_exact declarations candidate expression parsed) in erased.
 destruct (arithmetic_local_boolean_check_correct boolean bmd bview bfound context t local)
   as [accepted [ran sound]].
 rewrite erased_context in ran.
 pose proof (direct_hasdef_unique _ _ _ ran original_checked) as same. subst accepted.
 destruct sound as [[original [original_typed original_erased]]].
 rewrite <- erased_context, <- original_erased, <- erased in compared.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (between : ∥ convSpec0 typing Σ context original source (literal_nat_type boolean) ∥).
 { eapply (proj1 (direct_model_conversion_iff comparison (sq original_typed) (sq typed)
     (sq (arithmetic_boolean_type_typing bview bfound context local)))); exact compared. }
 destruct between as [between].
 assert (to_bit : convSpec0 typing Σ context original (arithmetic_boolean boolean bit) (literal_nat_type boolean)).
 { eapply conv_Trans; [exact (typing_closed_context original_typed)|exact between|exact converted]. }
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context original bit local original_typed to_bit)
   as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit; head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context original task (literal_nat_type boolean) original_typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|]. constructor;reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans original)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,original_erased in run. exact run.
Qed.

Lemma arithmetic_local_boolean_head_proposal_total :
 proposal_total (arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_local_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct request; cbn [arithmetic_local_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct (negb (arithmetic_local_boolean_surface t) || Ast.closedn 0 t); [eexists;apply hasdef_ret|].
   set (candidate := arithmetic_local_data_candidate Γ t).
   destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate); [eexists;apply hasdef_ret|].
   destruct (arithmetic_worker_boolean_reify declarations candidate) as [expression|] eqn:parsed; [|eexists;apply hasdef_ret].
   destruct (arithmetic_head_boolean_family declarations declarations) as [boolean|] eqn:family; [|eexists;apply hasdef_ret].
   destruct arithmetic_worker_boolean_is_call; [|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [run accepted]].
   destruct result as [unit|]; [destruct unit|exists None;now apply direct_bind_none].
   destruct accepted as [[context [local erased_context]]].
   destruct (arithmetic_head_boolean_family_checked _ _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression) as [answer evaluated].
   destruct answer as [bit|]; [|exists None;eapply direct_bind_some;[exact run|now apply direct_bind_none]].
   destruct (arithmetic_local_boolean_check_correct boolean bmd bview bfound context t local)
     as [result [original_checked original_sound]].
   rewrite erased_context in original_checked.
   destruct result as [unit|]; [destruct unit|exists None;eapply direct_bind_some;[exact run|];
     eapply direct_bind_some;[exact evaluated|now apply direct_bind_none]].
   destruct original_sound as [[original [original_typed original_erased]]].
   pose proof (arithmetic_worker_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
   destruct (@arithmetic_worker_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
     as [[source [[typed erased] converted]]].
   rewrite (arithmetic_worker_boolean_reify_exact declarations candidate expression parsed) in erased.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   destruct (@direct_model_conversion_total cf gc pc pst Σ declarations _ comparison
     context original source (literal_nat_type boolean) Sort.type1
     (sq original_typed) (sq typed) (sq (arithmetic_boolean_type_typing bview bfound context local)))
     as [answer [compared agrees]].
   rewrite erased_context,original_erased,erased in compared.
   eexists. eapply direct_bind_some;[exact run|].
   eapply direct_bind_some;[exact evaluated|]. eapply direct_bind_some;[exact original_checked|].
   eapply hasdef_bind;[exact compared|apply hasdef_ret]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.

End Refinement.
