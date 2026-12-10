(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateNatZeroHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

(** Only the closed projected multiplication shape used by these cancellation
    certificates is eligible. Reject unrelated heads before traversing operands.
    Nominations only schedule independently checked source typing/evaluation. *)
Definition oracle_zero_product_family raw : option inductive :=
 match raw with
 | Ast.tApp (Ast.tProj p _) [lhs; rhs] =>
   if eqb p.(proj_ind).(inductive_mind).2 "[""HMul""]@7" then
     if arithmetic_power_hint rhs && Ast.closedn 0 raw then
       match arithmetic_zero_operand_candidate lhs with
       | Some (ind, value) => if NatLit.eqb value (NatLit.of_N 0) then Some ind else None
       | _ => None end
     else None
   else None
 | _ => None
 end.
Definition oracle_zero_head_selected q :=
 match q with
 | split_local (request_whnf _ raw) =>
   match oracle_zero_product_family raw with Some _ => true | _ => false end
 | _ => false end.

Definition oracle_zero_head_run (validate : Ast.Env.context -> partial (option unit))
 (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
 declarations universes valid_sort valid_instance fuel ind context raw : partial (option NatLit.natlit) :=
 match template_nat_literal_type declarations ind,
       template_boolean_literal_type declarations (oracle_boolean ind) with
 | Some _, Some _ =>
   direct_bind (validate context) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
     guard ind context raw) (fun _ =>
   p_bind (oracle_registration_share valid_sort valid_instance declarations universes ind (oracle_boolean ind)
    (oracle_registration declarations universes valid_sort valid_instance ind (oracle_boolean ind)))
    (fun flags => p_ret (oracle_rule_scope ind flags
      (fun _ => eval_literal ind fuel
       (oracle_eval declarations universes ind flags fuel) context raw)))))
 | _, _ => p_ret None end.
Definition oracle_zero_head_proposal validate guard declarations universes valid_sort valid_instance fuel
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match oracle_zero_product_family raw with
   | Some ind => direct_bind
     (oracle_zero_head_run validate guard declarations universes valid_sort valid_instance fuel ind context raw)
     (fun value => if NatLit.eqb value (NatLit.of_N 0) then
       p_ret (Some (Some (Ast.tConstruct ind 0 []))) else p_ret None)
   | None => p_ret None end
 | _ => p_ret None end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (validate : Ast.Env.context -> partial (option unit))
  (validated : forall raw, validate raw ↦ Some tt ->
    ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
  (validate_total : forall raw, exists result, validate raw ↦ result)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Lemma oracle_zero_head_proposal_sound fuel :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (oracle_zero_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
Proof.
 intros q result observed. destruct q as [request| | ];
  cbn [oracle_zero_head_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct request; cbn [oracle_zero_head_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (oracle_zero_product_family t) as [ind|];
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[value|] [evaluated returned]];
  [|apply arithmetic_validation_return_inv in returned; discriminate returned].
 destruct (NatLit.eqb value (NatLit.of_N 0)) eqn:zero;
  [|apply arithmetic_validation_return_inv in returned; discriminate returned].
 apply NatLit.eqb_eq in zero. subst value.
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 unfold oracle_zero_head_run in evaluated.
 destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
  [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
 destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
  [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
 apply arithmetic_validation_bind_inv in evaluated as [[checked|] [context_checked evaluated]];
  [destruct checked|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
 apply arithmetic_validation_bind_inv in evaluated as [[source_checked|] [raw_checked evaluated]];
  [|apply arithmetic_validation_return_inv in evaluated; discriminate evaluated].
 apply arithmetic_validation_bind_inv in evaluated as [flags [registered evaluated]].
 apply arithmetic_validation_return_inv in evaluated.
 unfold oracle_registration_share in registered. unfold oracle_rule_scope in evaluated.
 destruct (validated Γ context_checked) as [[context [local erased_context]]]. subst Γ.
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations context ind (NatLit.of_N 0) nat_type
  translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ context (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
  as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
  bview bfound valid_sort valid_instance sorts instances flags registered) as ops_sound.
 pose proof (evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
  (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ fuel ops_sound) fuel)
  as eval_sound.
 destruct (arithmetic_guarded_term_accepted wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid context t source_checked local raw_checked)
   as [[source [typed erased]]]. subst t.
 destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound fuel
   context source (NatLit.of_N 0) typed evaluated) as [converted].
 pose proof (literal_rule_conversion wfΣ context key md view (NatLit.of_N 0) local found) as exposed.
 assert (ctor_converted : Σ ⨾ context ⊢ source ≡ literal_nat_zero key : literal_nat_type key).
 { eapply conv_Trans; [exact (typing_closed_context typed)|exact converted|exact exposed]. }
 destruct (natural_zero_conversion_reduction wfΣ view found hNorm hInj hComparison
   context source local typed ctor_converted) as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := literal_nat_zero key;
                  head_task_red := red; head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated
   context source task (literal_nat_type key) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type key)).
 { eexists; split; [exact (literal_rule_type_typing context key md view local found)|].
   constructor; reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans source)))
   (Some (trans (literal_nat_zero key)))) in run.
 exact run.
Qed.

Lemma oracle_zero_head_proposal_total fuel :
 proposal_total (oracle_zero_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
Proof.
 intro q. assert (runs : exists result,
  oracle_zero_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel q ↦ result).
 { destruct q as [request| | ]; cbn [oracle_zero_head_proposal]; try (eexists; apply hasdef_ret).
   destruct request; cbn [oracle_zero_head_proposal]; try (eexists; apply hasdef_ret).
   destruct (oracle_zero_product_family t) as [ind|]; [|eexists; apply hasdef_ret].
   assert (evaluates : exists result, oracle_zero_head_run validate guard declarations (template_universes Σ)
    valid_sort valid_instance fuel ind Γ t ↦ result).
   { unfold oracle_zero_head_run.
     destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
      [|eexists; apply hasdef_ret].
     destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
      [|eexists; apply hasdef_ret].
     destruct (validate_total Γ) as [[[]|] run_context].
     2: { exists None. now apply direct_bind_none. }
     destruct (validated Γ run_context) as [[context [local erased_context]]]. subst Γ.
     destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations context ind (NatLit.of_N 0) nat_type
      translated local nat_checked) as [[typed_native _]].
     destruct (literal_typed_metadata Σ context (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
      as [md [[view found] member]].
     destruct ind as [key index]; cbn in member; subst index.
     destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
     destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
       valid_sort valid_instance sorts instances view found guard guard_valid context t local)
       as [[checked|] [run_check accepted]].
     2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
     destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
      bview bfound valid_sort valid_instance sorts instances) as [flags run_flags].
     eexists. eapply direct_bind_some; [exact run_context|].
     eapply direct_bind_some; [exact run_check|]. unfold oracle_registration_share.
     eapply hasdef_bind; [exact run_flags|]. apply hasdef_ret. }
   destruct evaluates as [[value|] evaluated].
   - exists (if NatLit.eqb value (NatLit.of_N 0) then Some (Some (Ast.tConstruct ind 0 [])) else None).
     eapply direct_bind_some; [exact evaluated|].
     destruct (NatLit.eqb value (NatLit.of_N 0)); apply hasdef_ret.
   - exists None. now apply direct_bind_none. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End Correctness.
