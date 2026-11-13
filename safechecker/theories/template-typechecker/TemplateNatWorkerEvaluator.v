(* Distributed under the terms of the MIT license. *)
(** Worker calls are evaluated only after checking an actual public-entry
    certificate. The original numeric evaluator remains the leaf evaluator. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatArithmeticBits.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticEvaluator TemplateNatWorkerEntryRegistration TemplateNatWorkerCandidates TemplateNatShiftRightValidation TemplateNatModWrapperRegistration TemplateNatGcdCandidates TemplateNatGcdEntryRegistration TemplateNatBitCandidates TemplateNatBitEntryRegistration.
From Partial Require Import Partial Util.

Inductive arithmetic_worker_expression :=
| worker_numeric (expression : arithmetic_expression)
| worker_quotient (quotient : bool) (function : Ast.term)
    (lhs rhs : arithmetic_worker_expression)
| worker_remainder (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_gcd (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_bits (operation : bit_operation) (function : Ast.term) (lhs rhs : arithmetic_worker_expression)
| worker_shift_right (function : Ast.term) (lhs rhs : arithmetic_worker_expression).
Fixpoint arithmetic_worker_expression_raw expression :=
 match expression with
 | worker_numeric expression => arithmetic_expression_raw expression
 | worker_quotient _ function lhs rhs | worker_remainder function lhs rhs | worker_gcd function lhs rhs | worker_bits _ function lhs rhs | worker_shift_right function lhs rhs =>
   arithmetic_raw_call function (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)
 end.
Definition arithmetic_worker_hint function : option bool :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   if String.prefix "[""Nat"",""div""]@" key.2 || String.prefix "Nat.div@" key.2 || String.prefix "[""HDiv"",""hDiv""]@" key.2 ||
      String.prefix "[""Div"",""div""]@" key.2 || String.prefix "HDiv.hDiv@" key.2 || String.prefix "Div.div@" key.2
   then Some true else
   if String.prefix "[""Nat"",""modCore""]@" key.2 || String.prefix "Nat.modCore@" key.2
   then Some false else None
 | _ => None end.
Definition arithmetic_worker_shift_right_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""shiftRight""]@" key.2 ||
   String.prefix "Nat.shiftRight@" key.2 || String.prefix "[""HShiftRight"",""hShiftRight""]@" key.2
 | _ => false end.
Definition arithmetic_worker_mod_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""mod""]@" key.2 ||
   String.prefix "Nat.mod@" key.2 || String.prefix "[""HMod"",""hMod""]@" key.2 ||
   String.prefix "[""Mod"",""mod""]@" key.2
 | _ => false end.
Definition arithmetic_worker_gcd_hint function :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ => String.prefix "[""Nat"",""gcd""]@" key.2 || String.prefix "Nat.gcd@" key.2
 | _ => false end.
Definition arithmetic_bit_native_operation operation :=
 match operation with bit_and => NatLit.NatLand | bit_or => NatLit.NatLor | bit_xor => NatLit.NatXor end.
Definition arithmetic_worker_bits_hint function : option bit_operation :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
  if String.prefix "[""Nat"",""land""]@" key.2 || String.prefix "Nat.land@" key.2 ||
     String.prefix "[""HAnd"",""hAnd""]@" key.2 || String.prefix "[""AndOp"",""and""]@" key.2 then Some bit_and else
  if String.prefix "[""Nat"",""lor""]@" key.2 || String.prefix "Nat.lor@" key.2 ||
     String.prefix "[""HOr"",""hOr""]@" key.2 || String.prefix "[""OrOp"",""or""]@" key.2 then Some bit_or else
  if String.prefix "[""Nat"",""xor""]@" key.2 || String.prefix "Nat.xor@" key.2 ||
     String.prefix "[""HXor"",""hXor""]@" key.2 || String.prefix "[""XorOp"",""xor""]@" key.2 then Some bit_xor else None
 | _ => None end.
Fixpoint arithmetic_worker_parse raw :=
 match arithmetic_parse raw with
 | Some expression => Some (worker_numeric expression)
 | None => match raw with
   | Ast.tApp function arguments =>
     match (if arithmetic_worker_shift_right_hint function then Some worker_shift_right else
        if arithmetic_worker_mod_hint function then Some worker_remainder else
        if arithmetic_worker_gcd_hint function then Some worker_gcd else
        match arithmetic_worker_bits_hint function with Some operation => Some (worker_bits operation) | None =>
        match arithmetic_worker_hint function with Some quotient => Some (worker_quotient quotient) | None => None end end) with
     | Some construct =>
       let parsed := map (fun argument => (argument,arithmetic_worker_parse argument)) arguments in
       match List.rev parsed with
       | (_,Some rhs) :: (_,Some lhs) :: prefix =>
         Some (construct (Ast.mkApps function (map fst (List.rev prefix))) lhs rhs)
       | _ => None end
     | None => None end
   | _ => None end
 end.
Definition arithmetic_worker_reify raw :=
 match arithmetic_worker_parse raw with
 | Some expression =>
   if eqb_template_term (arithmetic_worker_expression_raw expression) raw then Some expression else None
 | None => None end.
Lemma arithmetic_worker_reify_exact raw expression :
 arithmetic_worker_reify raw = Some expression -> arithmetic_worker_expression_raw expression = raw.
Proof.
 unfold arithmetic_worker_reify;destruct arithmetic_worker_parse;[|discriminate].
 destruct eqb_template_term eqn:equal;[|discriminate].
 intros [= <-];destruct (eqb_template_term_spec (arithmetic_worker_expression_raw a) raw);
   [assumption|discriminate equal].
Qed.
Definition arithmetic_worker_boolean_family (ind : inductive) :=
 mkInd (ind.(inductive_mind).1,"[""Bool""]@0") 0.
Definition arithmetic_worker_division_function (ind : inductive) :=
 Ast.tConst (ind.(inductive_mind).1,"[""Nat"",""div""]@0") [].
Definition arithmetic_worker_modcore_function (ind : inductive) :=
 Ast.tConst (ind.(inductive_mind).1,"[""Nat"",""modCore""]@0") [].
Fixpoint arithmetic_worker_evaluate declarations universes valid_sort valid_instance expression
 : partial (option (inductive * NatLit.natlit)) :=
 match expression with
 | worker_numeric expression => arithmetic_evaluate declarations universes valid_sort valid_instance expression
 | worker_quotient quotient function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       direct_bind (arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean
         (arithmetic_worker_entry_candidate ind boolean function quotient)) (fun _ =>
       match NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
     end
   else p_ret None))
 | worker_remainder function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       direct_bind (arithmetic_mod_check declarations universes valid_sort valid_instance ind boolean
         (arithmetic_worker_entry_candidate ind boolean (arithmetic_worker_modcore_function ind) false) function) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatMod a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
     end
   else p_ret None))
 | worker_gcd function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       match arithmetic_gcd_entry_candidate declarations ind boolean function with
       | None => p_ret None
       | Some entry => direct_bind (arithmetic_gcd_entry_check declarations universes valid_sort valid_instance ind boolean entry) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatGcd a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
       end
     end
   else p_ret None))
 | worker_bits operation function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
     let boolean := arithmetic_worker_boolean_family ind in
     match template_boolean_literal_type declarations boolean with
     | None => p_ret None
     | Some _ =>
       match arithmetic_bit_entry_candidate declarations ind boolean operation function with
       | None => p_ret None
       | Some entry => direct_bind (arithmetic_bit_entry_check declarations universes valid_sort valid_instance ind boolean entry) (fun _ =>
       match NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value))
       | _ => p_ret None end)
       end
     end
   else p_ret None))
 | worker_shift_right function lhs rhs =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance lhs) (fun '(ind,a) =>
   direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance rhs) (fun '(ind',b) =>
   if arithmetic_same_family ind ind' then
    let boolean := arithmetic_worker_boolean_family ind in
    match template_boolean_literal_type declarations boolean with
    | None => p_ret None
    | Some _ => direct_bind (arithmetic_validate_shift_right declarations universes valid_sort valid_instance
       ind boolean (arithmetic_worker_division_function ind) function) (fun _ =>
       match NatLit.nat_op_checked NatLit.NatShiftRight a b with
       | Some (NatLit.RNat value) => p_ret (Some (ind,value)) | _ => p_ret None end)
    end else p_ret None))
 end.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICAnnotatedCumulTyping PCUICNatLiteralInversion PCUICNatLiteralTyping
 PCUICNatLiteralSyntax PCUICNatLiteralShape PCUICNatArithmetic PCUICNatShiftRight PCUICClosedTyp
 PCUICWeakeningTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerEntryResult TemplateNatModWrapperResult TemplateNatGcdEntryNumerical TemplateNatBitEntryNumerical.
Local Open Scope type_scope.
Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s,valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u,valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Definition arithmetic_worker_value_correct expression ind value :=
 ∥ ∑ source, (typing Σ [] source (tInd ind [] []) *
   (trans source = arithmetic_worker_expression_raw expression)) *
   convSpec0 typing Σ [] source (tNat ind value) (tInd ind [] []) ∥.
Theorem arithmetic_worker_evaluate_sound expression : forall ind value,
 arithmetic_worker_evaluate declarations (template_universes Σ) valid_sort valid_instance expression
   ↦ Some (ind,value) -> arithmetic_worker_value_correct expression ind value.
Proof.
 induction expression as [expression|quotient function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|operation function lhs ihl rhs ihr|function lhs ihl rhs ihr];intros ind value evaluated;
   cbn [arithmetic_worker_evaluate] in evaluated.
 - exact (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances expression ind value evaluated).
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ registered) as [certificate].
   set (entry := arithmetic_worker_entry_candidate (mkInd key 0)
     (mkInd (key.1,"[""Bool""]@0") 0) function quotient) in certificate.
   pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] (NatLit.to_N a) (NatLit.to_N b) localenv_nil) as numeric.
   change (∥ convSpec0 typing Σ []
     (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N a)))
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N b))))
     (tNat (mkInd key 0) (NatLit.of_N
       (if quotient then (NatLit.to_N a / NatLit.to_N b)%N else (NatLit.to_N a mod NatLit.to_N b)%N)))
     (literal_nat_type key) ∥) in numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (if quotient then (NatLit.to_N a / NatLit.to_N b)%N else (NatLit.to_N a mod NatLit.to_N b)%N)).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     destruct quotient;cbn [NatLit.nat_op_eval NatLit.div NatLit.modulo] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(entry_function_erased _ _ _ _ certificate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatMod a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_mod_check_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ _ registered) as [certificate].
   set (entry := arithmetic_worker_entry_candidate (mkInd key 0)
     (mkInd (key.1,"[""Bool""]@0") 0) (arithmetic_worker_modcore_function (mkInd key 0)) false) in certificate.
   pose proof (arithmetic_mod_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry function certificate (NatLit.to_N a) (NatLit.to_N b) eq_refl) as numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (NatLit.to_N a mod NatLit.to_N b)%N).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     cbn [NatLit.nat_op_eval NatLit.modulo] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (mod_source_function _ _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (mod_function_typed _ _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(mod_function_erased _ _ _ _ _ certificate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (mod_function_typed _ _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_gcd_entry_candidate declarations i (arithmetic_worker_boolean_family i) function)
     as [entry|] eqn:candidate;[|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatGcd a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_gcd_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry registered) as [certificate].
   pose proof (arithmetic_gcd_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] localenv_nil (NatLit.to_N a) (NatLit.to_N b)) as numeric.
   rewrite !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (N.gcd (NatLit.to_N a) (NatLit.to_N b))).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     cbn [NatLit.nat_op_eval NatLit.gcd] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (gcd_entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (gcd_entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(gcd_entry_function_erased _ _ _ _ certificate),(arithmetic_gcd_entry_candidate_function _ _ _ _ _ candidate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (gcd_entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_bit_entry_candidate declarations i (arithmetic_worker_boolean_family i) operation function)
     as [entry|] eqn:candidate;[|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_bit_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry registered) as [certificate].
   pose proof (arithmetic_bit_entry_call_correct wfΣ hInj hHeads hNorm hComparison
     view found bview bfound entry certificate [] localenv_nil (NatLit.to_N a) (NatLit.to_N b)) as numeric.
   rewrite (arithmetic_bit_entry_candidate_operation _ _ _ _ _ _ candidate), !NatLit.of_N_to_N in numeric.
   assert (computed_value : computed = NatLit.of_N
     (bit_result operation (NatLit.to_N a) (NatLit.to_N b))).
   { pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
     destruct operation;cbn [arithmetic_bit_native_operation NatLit.nat_op_eval NatLit.land NatLit.lor NatLit.lxor bit_result] in exact_value |- *;
       now injection exact_value. }
   rewrite computed_value;destruct numeric as [numeric].
   apply sq;exists (arithmetic_call key (bit_entry_source_function _ _ _ _ certificate) left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);[exact (bit_entry_function_typed _ _ _ _ certificate)|exact left_typed|exact right_typed].
     * rewrite arithmetic_call_erasure,(bit_entry_function_erased _ _ _ _ certificate),(arithmetic_bit_entry_candidate_function _ _ _ _ _ _ candidate),left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);[exact (bit_entry_function_typed _ _ _ _ certificate)|exact left_converted|exact right_converted].
     * exact numeric.
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [run_left rest]];
     [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[[j b]|] [run_right rest2]];
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_same_family_spec i j);[subst j|].
   2:{ apply arithmetic_validation_return_inv in rest2;discriminate. }
   destruct template_boolean_literal_type as [boolean_type|] eqn:boolean_checked;
     [|apply arithmetic_validation_return_inv in rest2;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[checked|] [registered rest3]];
     [destruct checked|apply arithmetic_validation_return_inv in rest3;discriminate].
   destruct (NatLit.nat_op_checked NatLit.NatShiftRight a b)
     as [[computed|bit]|] eqn:calculated;
     apply arithmetic_validation_return_inv in rest3;try discriminate.
   injection rest3 as <- <-.
   destruct (ihl _ _ run_left) as [[left [[left_typed left_erased] left_converted]]].
   destruct (ihr _ _ run_right) as [[right [[right_typed right_erased] right_converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ left_converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked,registered.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].

   destruct (arithmetic_shift_right_validation_sound wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances _ _ registered)
      as [[certificate [function_source [[typed_function erased_function] laws]]]].
   assert (division_correct : forall aa bb,
     ∥ convSpec0 typing Σ [] (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) aa) (tNat (mkInd key 0) bb))
       (tNat (mkInd key 0) (NatLit.div aa bb)) (literal_nat_type key) ∥).
   { intros aa bb.
     pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison view found
       bview bfound _ certificate [] (NatLit.to_N aa) (NatLit.to_N bb) localenv_nil) as correct.
     change (∥ convSpec0 typing Σ [] (arithmetic_call key (entry_source_function _ _ _ _ certificate)
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N aa)))
       (tNat (mkInd key 0) (NatLit.of_N (NatLit.to_N bb))))
       (tNat (mkInd key 0) (NatLit.div aa bb)) (literal_nat_type key) ∥) in correct.
     now rewrite !NatLit.of_N_to_N in correct. }
   destruct (arithmetic_shift_right_conversion wfΣ view found [] _ function_source localenv_nil
      (entry_function_typed _ _ _ _ certificate) division_correct
      (arithmetic_open_shift_right_instances wfΣ view found _ function_source
        (entry_function_typed _ _ _ _ certificate) typed_function laws [] localenv_nil) a b) as [numeric].
   pose proof (NatLit.nat_op_checked_spec _ _ _ _ calculated) as exact_value.
   cbn [NatLit.nat_op_eval] in exact_value;injection exact_value as ->.
   apply sq;exists (arithmetic_call key function_source left right);split.
   + split.
     * eapply (arithmetic_call_typing view found);eassumption.
     * rewrite arithmetic_call_erasure,erased_function,left_erased,right_erased;reflexivity.
   + eapply conv_Trans;[constructor| |].
     * eapply (arithmetic_call_congruence wfΣ view found);eassumption.
     * exact numeric.

Qed.
Lemma arithmetic_worker_evaluate_total expression :
 exists result,arithmetic_worker_evaluate declarations (template_universes Σ)
   valid_sort valid_instance expression ↦ result.
Proof.
 induction expression as [expression|quotient function lhs ihl rhs ihr|function lhs ihl rhs ihr|function lhs ihl rhs ihr|operation function lhs ihl rhs ihr|function lhs ihl rhs ihr].
 - exact (arithmetic_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances expression).
 - cbn [arithmetic_worker_evaluate].
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_entry_candidate (mkInd key 0) (arithmetic_worker_boolean_family (mkInd key 0)) function quotient))
     as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked (if quotient then NatLit.NatDiv else NatLit.NatMod) a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate].
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_mod_check_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_entry_candidate (mkInd key 0) (arithmetic_worker_boolean_family (mkInd key 0))
        (arithmetic_worker_modcore_function (mkInd key 0)) false) function)
     as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked NatLit.NatMod a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate].
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_gcd_entry_candidate declarations (mkInd key 0)
      (arithmetic_worker_boolean_family (mkInd key 0)) function) as [entry|] eqn:candidate.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl.
       unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate;apply hasdef_ret. }
   destruct (arithmetic_gcd_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry) as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked NatLit.NatGcd a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate].
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_bit_entry_candidate declarations (mkInd key 0)
      (arithmetic_worker_boolean_family (mkInd key 0)) operation function) as [entry|] eqn:candidate.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl.
       unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate;apply hasdef_ret. }
   destruct (arithmetic_bit_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found bview bfound entry) as [result registered].
   exists (match result with
     | None => None
     | Some _ => match NatLit.nat_op_checked (arithmetic_bit_native_operation operation) a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family in candidate |- *;rewrite boolean_checked,candidate.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.
 - cbn [arithmetic_worker_evaluate].
   destruct ihl as [[[i a]|] run_left];
     [|exists None;now apply direct_bind_none].
   destruct ihr as [[[j b]|] run_right].
   2:{ exists None;eapply direct_bind_some;[exact run_left|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret]. }
   subst j.
   destruct (template_boolean_literal_type declarations (arithmetic_worker_boolean_family i))
     as [boolean_type|] eqn:boolean_checked.
   2:{ exists None;eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
       cbv beta iota zeta;rewrite arithmetic_same_family_refl,boolean_checked;apply hasdef_ret. }
   destruct (arithmetic_worker_evaluate_sound lhs i a run_left) as [[source [[typed erased] converted]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
     (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
   destruct i as [key index];cbn in member;subst index.
   unfold arithmetic_worker_boolean_family in boolean_checked.
   destruct (template_boolean_literal_type_metadata _ _ _ translated boolean_checked) as [[bmd [bfound bview]]].

   destruct (arithmetic_shift_right_validation_total wfΣ hInj hHeads hNorm hComparison translated
     view found bview bfound valid_sort valid_instance sorts instances
      (arithmetic_worker_division_function (mkInd key 0)) function) as [result registered].
   exists (match result with None => None | Some _ =>
     match NatLit.nat_op_checked NatLit.NatShiftRight a b with
       | Some (NatLit.RNat value) => Some (mkInd key 0,value) | _ => None end end).
   eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|].
   cbv beta iota zeta;rewrite arithmetic_same_family_refl.
   unfold arithmetic_worker_boolean_family;rewrite boolean_checked.
   destruct result as [checked|];[|now apply direct_bind_none].
   eapply direct_bind_some;[exact registered|].
   destruct NatLit.nat_op_checked as [[value|bit]|];apply hasdef_ret.

Qed.
Lemma arithmetic_worker_value_in_context expression ind value :
 arithmetic_worker_value_correct expression ind value -> forall Γ,wf_local Σ Γ ->
 ∥ ∑ source, (typing Σ Γ source (tInd ind [] []) *
   (trans source = arithmetic_worker_expression_raw expression)) *
   convSpec0 typing Σ Γ source (tNat ind value) (tInd ind [] []) ∥.
Proof.
 intros [[source [[typed erased] converted]]] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l;exact local).
 pose proof (weakening (gcc := gcc) Σ [] Γ source (tInd ind [] []) wfΣ extended typed) as typed_here.
 rewrite app_context_nil_l,(lift_closed _ 0 source closed) in typed_here.
 cbn [lift0 lift] in typed_here.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
    extended eq_refl converted) as converted_here.
 rewrite !app_context_nil_l in converted_here;cbn [app_context] in converted_here.
 rewrite (lift_closed _ 0 source closed) in converted_here;cbn [lift0 lift map] in converted_here.
 apply sq;exists source;exact ((typed_here,erased),converted_here).
Qed.
End Soundness.
