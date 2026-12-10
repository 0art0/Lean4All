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

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

(** A closed integer decision nominates an ordinary Boolean computation.
    Names and closedness only schedule independent typing/evaluation checks.
    The exact nullary Boolean head avoids replacing lazy positive Nat fields. *)
(** Omega normalization tests a closed coefficient gcd against zero and one.
    The list/fold wrapper is deliberately not a worker-arithmetic recipe.
    Nominate only these two decisions; the independently checked Boolean
    evaluator below establishes their result, including the actual types and
    definitions of every named declaration. *)
Definition oracle_coefficient_gcd_family raw : option inductive :=
 match raw with
 | Ast.tApp (Ast.tConst name _) [lhs; rhs] =>
   if eqb name.2 "[""Nat"",""beq""]@0" then
    match fst (AstUtils.decompose_app lhs), arithmetic_scalar_numeral rhs with
    | Ast.tConst coefficient_gcd _, Some (_, value) =>
      if eqb coefficient_gcd.2 "[""Lean"",""Omega"",""Coeffs"",""gcd""]@0" &&
         NatLit.leb value (NatLit.of_N 1) && Ast.closedn 0 raw
      then Some (oracle_natural (mkInd name 0)) else None
    | _, _ => None end
   else None
 | _ => None end.

Definition oracle_integer_decision_family raw : option inductive :=
 match raw with
 | Ast.tApp (Ast.tConst name _) [_; decision] =>
   match AstUtils.decompose_app decision with
   | (Ast.tConst decider _, [lhs; rhs]) =>
     if eqb name.2 "[""Decidable"",""decide""]@0" &&
        eqb decider.2 "[""Int"",""decLe""]@0" &&
        (match arithmetic_scalar_numeral lhs, arithmetic_scalar_numeral rhs with
         | Some (_, a), Some (_, b) =>
           NatLit.leb (NatLit.of_N 65536) a && NatLit.leb (NatLit.of_N 65536) b
         | _, _ => false end) && Ast.closedn 0 raw
     then Some (oracle_natural (mkInd name 0)) else None
   | _ => None end
 | _ => None end.

(** A natural-number equality test with an operand that projects a field out
    of an explicit constructor, such as [Nat.beq (k, v).2 bound].  The
    arithmetic parser does not read such an operand, so ordinary reduction
    would compare the numbers in unary.  The term may mention local variables:
    the Boolean evaluator below validates the context and types the term in
    it.  As for the other families, this only nominates. *)
Fixpoint oracle_constructor_projection (raw : Ast.term) : bool :=
 match raw with
 | Ast.tProj projection value =>
   match AstUtils.decompose_app value with
   | (Ast.tConstruct _ _ _, args) =>
     match nth_error args (projection.(proj_npars) + projection.(proj_arg)) with
     | Some _ => true | None => false end
   | _ => oracle_constructor_projection value end
 | _ => false end.

Definition oracle_projected_equality_family raw : option inductive :=
 match raw with
 | Ast.tApp (Ast.tConst name _) [lhs; rhs] =>
   if eqb name.2 "[""Nat"",""beq""]@0" &&
      (oracle_constructor_projection lhs || oracle_constructor_projection rhs)
   then Some (oracle_natural (mkInd name 0)) else None
 | _ => None end.

Definition oracle_closed_decision_family raw : option inductive :=
 match oracle_coefficient_gcd_family raw with
 | Some ind => Some ind
 | None =>
   match oracle_integer_decision_family raw with
   | Some ind => Some ind
   | None => oracle_projected_equality_family raw
   end
 end.
Definition oracle_boolean_head_selected q :=
 match q with
 | split_local (request_whnf _ raw) =>
   match oracle_closed_decision_family raw with Some _ => true | _ => false end
 | _ => false end.

Definition oracle_boolean_head_run (validate : Ast.Env.context -> partial (option unit))
 (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
 declarations universes valid_sort valid_instance fuel ind context raw : partial (option bool) :=
 match template_nat_literal_type declarations ind,
       template_boolean_literal_type declarations (oracle_boolean ind) with
 | Some _, Some _ =>
   direct_bind (validate context) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
     guard (oracle_boolean ind) context raw) (fun _ =>
   p_bind (oracle_registration_share valid_sort valid_instance declarations universes ind (oracle_boolean ind)
    (oracle_registration declarations universes valid_sort valid_instance ind (oracle_boolean ind)))
    (fun flags => p_ret (oracle_rule_scope ind flags
      (fun _ => eval_boolean (oracle_boolean ind)
       (oracle_eval declarations universes ind flags fuel) context raw)))))
 | _, _ => p_ret None end.
Definition oracle_boolean_head_proposal validate guard declarations universes valid_sort valid_instance fuel
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match oracle_closed_decision_family raw with
   | Some ind => direct_bind
     (oracle_boolean_head_run validate guard declarations universes valid_sort valid_instance fuel ind context raw)
     (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (oracle_boolean ind) bit))))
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

Lemma oracle_boolean_head_proposal_sound fuel :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (oracle_boolean_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
Proof.
 intros q result observed. destruct q as [request| | ];
  cbn [oracle_boolean_head_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct request; cbn [oracle_boolean_head_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (oracle_closed_decision_family t) as [ind|];
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[bit|] [evaluated returned]];
  [|apply arithmetic_validation_return_inv in returned; discriminate returned].
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 unfold oracle_boolean_head_run in evaluated.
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
 destruct (oracle_guarded_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances guard guard_valid _ bmd bview bfound context t local)
  as [answer [source_run source_correct]].
 pose proof (direct_hasdef_unique _ _ _ source_run raw_checked) as ->.
 destruct source_correct as [[source [typed erased]]]. subst t.
 destruct (eval_boolean_sound wfΣ hInj hHeads hNorm hComparison bview bfound _ eval_sound context source bit
  typed evaluated) as [converted].
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context source bit local typed converted)
  as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean (key.1, "[""Bool""]@0"%bs) bit;
                 head_task_red := red; head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context source task
   (literal_nat_type (key.1, "[""Bool""]@0"%bs)) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type (key.1, "[""Bool""]@0"%bs))).
 { eexists; split; [exact (arithmetic_boolean_type_typing bview bfound context local)|].
   constructor; reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_local (request_whnf (trans_local context) (trans source)))
  (Some (trans (arithmetic_boolean (key.1, "[""Bool""]@0"%bs) bit)))) in run.
 exact run.
Qed.

Lemma oracle_boolean_head_proposal_total fuel :
 proposal_total (oracle_boolean_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel).
Proof.
 intro q. assert (runs : exists result,
  oracle_boolean_head_proposal validate guard declarations (template_universes Σ) valid_sort valid_instance fuel q ↦ result).
 { destruct q as [request| | ]; cbn [oracle_boolean_head_proposal]; try (eexists; apply hasdef_ret).
   destruct request; cbn [oracle_boolean_head_proposal]; try (eexists; apply hasdef_ret).
   destruct (oracle_closed_decision_family t) as [ind|]; [|eexists; apply hasdef_ret].
   assert (evaluates : exists result, oracle_boolean_head_run validate guard declarations (template_universes Σ)
    valid_sort valid_instance fuel ind Γ t ↦ result).
   { unfold oracle_boolean_head_run.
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
     destruct (oracle_guarded_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances guard guard_valid _ bmd bview bfound context t local)
      as [[checked|] [run_check accepted]].
     2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
     destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
      bview bfound valid_sort valid_instance sorts instances) as [flags run_flags].
     eexists. eapply direct_bind_some; [exact run_context|].
     eapply direct_bind_some; [exact run_check|]. unfold oracle_registration_share.
     eapply hasdef_bind; [exact run_flags|]. apply hasdef_ret. }
   destruct evaluates as [[bit|] evaluated].
   - eexists. eapply direct_bind_some; [exact evaluated|]. apply hasdef_ret.
   - exists None. now apply direct_bind_none. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End Correctness.
