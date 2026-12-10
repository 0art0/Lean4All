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
 TemplateNatBooleanType TemplateNatLiteralInference TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfAtoms OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateNatZeroHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICNormalComparisonSteps PCUICNormalSound.
From Equations.Prop Require Import DepElim.
From MetaRocq.SafeChecker Require Import TemplateNatZeroNumeral TemplateNatSuccessorNumeral.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.


Definition island_atom_ok {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} Σ raw result : Prop :=
 match result with Some (ind,value) => arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) ind value
 | None => True end.
Definition island_atom_arithmetic declarations universes valid_sort valid_instance raw :=
 match arithmetic_reify raw with Some expression => arithmetic_evaluate declarations universes valid_sort valid_instance expression
 | None => p_ret None end.
(** A failed arithmetic reifier must not send a named zero product through
    ordinary reduction of a huge platform-size operand. These hints nominate
    a checked closed Nat evaluation; they establish no arithmetic equation. *)
Definition island_atom_native_hint raw := Ast.closedn 0 raw &&
 (arithmetic_addition_hint raw || arithmetic_multiplication_hint raw ||
  arithmetic_power_hint raw || arithmetic_subtraction_hint raw).
Definition island_atom_native_fuel := Nat.tail_mul 64 32.
Definition island_atom_native_run_at fuel declarations universes valid_sort valid_instance guard ind raw :=
  match template_nat_literal_type declarations ind,
       template_boolean_literal_type declarations (oracle_boolean ind) with
 | Some _, Some _ => direct_bind
   (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard ind [] raw)
   (fun _ => p_bind (oracle_registration_share valid_sort valid_instance declarations universes ind (oracle_boolean ind)
     (oracle_registration declarations universes valid_sort valid_instance ind (oracle_boolean ind)))
     (fun flags => p_ret (option_map (fun value => (ind,value))
       (oracle_rule_scope ind flags (fun _ => eval_literal ind fuel
         (oracle_eval declarations universes ind flags fuel) [] raw)))))
 | _,_ => p_ret None end.
Definition island_atom_native_at fuel declarations universes valid_sort valid_instance guard ind raw :=
 if island_atom_native_hint raw then
 island_atom_native_run_at fuel declarations universes valid_sort valid_instance guard ind raw
 else p_ret None.
Definition island_atom_native := island_atom_native_at island_atom_native_fuel.
Definition island_atom_sources declarations ind (guesses : list NatLit.natlit) : list (NatLit.natlit * Ast.term) :=
 let zero := Ast.tNat ind (NatLit.of_N 0) in
 let one := Ast.tApp (Ast.tConstruct ind 1 []) [zero] in
 let mul := match arithmetic_multiplication_dependency declarations with Some function =>
   map (fun value => (value,Ast.tApp function [one;Ast.tNat ind (NatLit.succ value)])) guesses
   | None => [] end in
 let add := match arithmetic_addition_dependency declarations with Some function =>
   map (fun value => (value,Ast.tApp function [Ast.tNat ind value;one])) guesses
   | None => [] end in mul ++ add.
Fixpoint island_atom_search declarations universes valid_sort valid_instance guard ind raw
 (sources : list (NatLit.natlit * Ast.term)) : partial (option (inductive * NatLit.natlit)) :=
 match sources with
 | [] => p_ret None
 | (value,candidate) :: rest => p_bind (checked_successor_numeral declarations universes valid_sort valid_instance guard ind candidate raw value)
    (fun checked => match checked with Some tt => p_ret (Some (ind,value))
     | None => island_atom_search declarations universes valid_sort valid_instance guard ind raw rest end)
 end.

Definition island_atom_worth_trying ind raw : bool :=
 let '(head,args) := AstUtils.decompose_app raw in
 match head with
 | Ast.tConst _ _ =>
   if arithmetic_numeral_hint head then
     match args with Ast.tInd carrier [] :: _ => eqb carrier ind | _ => false end
   else if (arithmetic_addition_hint head || arithmetic_multiplication_hint head ||
            arithmetic_power_hint head || arithmetic_subtraction_hint head) && Nat.leb 5 (length args) then
     match args with Ast.tInd first [] :: Ast.tInd second [] :: Ast.tInd third [] :: _ =>
       eqb first ind && eqb second ind && eqb third ind | _ => false end
   else true
 | Ast.tProj _ _ => true
 | _ => false end.
Definition island_atom_check declarations universes valid_sort valid_instance guard ind guesses raw :=
 if island_atom_worth_trying ind raw then p_bind (island_atom_arithmetic declarations universes valid_sort valid_instance raw)
 (fun checked => match checked with Some result => p_ret (Some result) | None =>
   p_bind (island_atom_native declarations universes valid_sort valid_instance guard ind raw)
   (fun native => match native with Some result => p_ret (Some result) | None =>
   p_bind (checked_reference_numeral declarations universes valid_sort valid_instance guard ind raw)
   (fun read => match read with Some value => p_ret (Some (ind,value)) | None =>
      island_atom_search declarations universes valid_sort valid_instance guard ind raw
        (island_atom_sources declarations ind guesses) end) end) end) else p_ret None.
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


Lemma island_atom_arithmetic_correct raw :
 exists result, island_atom_arithmetic declarations (template_universes Σ) valid_sort valid_instance raw ↦ result /\ island_atom_ok Σ raw result.
Proof.
 unfold island_atom_arithmetic. destruct (arithmetic_reify raw) as [expression|] eqn:reified.
 2: { exists None. split; [apply hasdef_ret|exact I]. }
 destruct (arithmetic_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances expression) as [result computed].
 exists result. split; [exact computed|]. destruct result as [[ind value]|]; [|exact I].
 destruct (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances expression ind value computed)
   as [[source [[typed erased] converted]]].
 apply sq. exists source. split; [split; [exact typed|]|exact converted].
 cbn [arithmetic_expression_raw]. now rewrite <- (arithmetic_reify_exact _ _ reified).
Qed.
Lemma island_atom_search_correct key raw sources :
 exists result, island_atom_search declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw sources ↦ result /\ island_atom_ok Σ raw result.
Proof.
 induction sources as [|[value candidate] rest IH]; cbn [island_atom_search].
 - exists None. split; [apply hasdef_ret|exact I].
 - destruct (checked_successor_numeral_total wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances guard guard_valid key candidate raw value) as [[[]|] computed].
   + exists (Some (mkInd key 0,value)). split.
     * eapply hasdef_bind; [exact computed|apply hasdef_ret].
     * exact (checked_successor_numeral_sound wfΣ hInj hHeads hNorm hComparison declarations translated
        valid_sort valid_instance sorts instances guard guard_valid key candidate raw value computed).
   + destruct IH as [result [run correct]]. exists result. split; [eapply hasdef_bind; eassumption|exact correct].
Qed.
Lemma island_atom_native_run_at_correct fuel key raw :
 exists result, island_atom_native_run_at fuel declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw ↦ result /\ island_atom_ok Σ raw result.
Proof.
 unfold island_atom_native_run_at.
 destruct (template_nat_literal_type declarations (mkInd key 0)) as [nat_type|] eqn:nat_checked;
  [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (template_boolean_literal_type declarations (oracle_boolean (mkInd key 0))) as [bool_type|] eqn:bool_checked;
  [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations [] (mkInd key 0) (NatLit.of_N 0) nat_type
  translated localenv_nil nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key) typed_native)
  as [md [[view found] member]].
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found guard guard_valid [] raw localenv_nil)
   as [[checked|] [run_check accepted]].
 2: { exists None. split;[now apply direct_bind_none|exact I]. }
 destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
  bview bfound valid_sort valid_instance sorts instances) as [flags run_flags].
 set (evaluated := oracle_rule_scope (mkInd key 0) flags (fun _ => eval_literal (mkInd key 0) fuel
   (oracle_eval declarations (template_universes Σ) (mkInd key 0) flags fuel) [] raw)).
 exists (option_map (fun value => (mkInd key 0,value)) evaluated). split.
 - eapply direct_bind_some;[exact run_check|]. unfold oracle_registration_share.
   eapply hasdef_bind;[exact run_flags|apply hasdef_ret].
 - unfold evaluated,oracle_rule_scope. destruct (eval_literal _ _ _ _ _) as [value|] eqn:read;[|exact I].
   unfold oracle_registration_share in run_flags.
   pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
    bview bfound valid_sort valid_instance sorts instances flags run_flags) as ops_sound.
   pose proof (evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
    (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ fuel ops_sound)
    fuel) as eval_sound.
   destruct (arithmetic_guarded_term_accepted wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances view found guard guard_valid [] raw checked localenv_nil run_check)
    as [[source [typed erased]]].
   rewrite <- erased in read.
   destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound fuel
    [] source value typed read) as [converted].
   apply sq. exists source. exact ((typed,erased),converted).
Qed.

Lemma island_atom_native_at_correct fuel key raw :
 exists result, island_atom_native_at fuel declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw ↦ result /\ island_atom_ok Σ raw result.
Proof.
 unfold island_atom_native_at. destruct (island_atom_native_hint raw).
 - apply island_atom_native_run_at_correct.
 - exists None. split;[apply hasdef_ret|exact I].
Qed.
Lemma island_atom_native_run_sound fuel key raw value :
 island_atom_native_run_at fuel declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) raw ↦ Some (mkInd key 0,value) ->
 arithmetic_value_correct (Σ:=Σ) (arithmetic_size_literal raw) (mkInd key 0) value.
Proof.
 intro run. destruct (island_atom_native_run_at_correct fuel key raw) as [result [computed correct]].
 pose proof (direct_hasdef_unique _ _ _ computed run) as same. subst result. exact correct.
Qed.
Lemma island_atom_check_correct key guesses raw :
 exists result, island_atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) guesses raw ↦ result /\ island_atom_ok Σ raw result.
Proof.
 unfold island_atom_check, island_atom_native.
 destruct (island_atom_worth_trying (mkInd key 0) raw);
  [|exists None; split; [apply hasdef_ret|exact I]].
 destruct (island_atom_arithmetic_correct raw) as [[[ind value]|] [computed correct]].
 - exists (Some (ind,value)). split; [eapply hasdef_bind; [exact computed|apply hasdef_ret]|exact correct].
 - destruct (island_atom_native_at_correct island_atom_native_fuel key raw) as [native [run_native native_correct]].
   destruct native as [[ind value]|].
   + exists (Some (ind,value)). split.
     * eapply hasdef_bind; [exact computed|]. eapply hasdef_bind; [exact run_native|apply hasdef_ret].
     * exact native_correct.
   + destruct (checked_reference_numeral_correct wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances guard guard_valid key raw) as [[value|] [read correct_read]].
     * exists (Some (mkInd key 0,value)). split.
       -- eapply hasdef_bind; [exact computed|]. eapply hasdef_bind; [exact run_native|]. eapply hasdef_bind; [exact read|apply hasdef_ret].
       -- exact correct_read.
     * destruct (island_atom_search_correct key raw (island_atom_sources declarations (mkInd key 0) guesses))
        as [result [run correct_result]]. exists result. split.
       -- eapply hasdef_bind; [exact computed|]. eapply hasdef_bind; [exact run_native|]. eapply hasdef_bind; [exact read|exact run].
       -- exact correct_result.
Qed.
Lemma island_atom_check_sound key guesses raw ind value :
 island_atom_check declarations (template_universes Σ) valid_sort valid_instance guard (mkInd key 0) guesses raw
  ↦ Some (ind,value) -> arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) ind value.
Proof.
 intro checked. destruct (island_atom_check_correct key guesses raw) as [result [computed correct]].
 pose proof (direct_hasdef_unique _ _ _ computed checked) as same. subst result. exact correct.
Qed.
Lemma island_atom_check_total key guesses raw :
 exists result, island_atom_check declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd key 0) guesses raw ↦ result.
Proof. destruct (island_atom_check_correct key guesses raw) as [result [computed correct]]. now exists result. Qed.
End Correctness.
