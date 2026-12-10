(* Distributed under the terms of the MIT license. *)
(** Registration evidence for the native rule of the weak head evaluator.
    The registry runs the existing validators of the arithmetic operations
    once, on the empty context, and records which of them succeeded.  A
    recorded operation satisfies [op_registered], the hypothesis of
    [nat_rule_sound].  Division, modulo and right shift are registered
    through the worker entry certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICAnnotatedCumulTyping PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatMultiplication PCUICNatPower PCUICNatShiftLeft
 PCUICNatSubtraction PCUICNatShiftRight PCUICNatBoolean PCUICWeakeningTyp PCUICClosedTyp PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatBinaryFunction TemplateNatAdditionFrameValidation
 TemplateNatMultiplicationValidation TemplateNatPowerValidation
 TemplateNatShiftLeftValidation TemplateNatSubtractionValidation
 TemplateNatBooleanValidation TemplateNatWorkerRegistration TemplateNatWorkerCandidates
 TemplateNatWorkerEntryRegistration TemplateNatWorkerEntryResult
 TemplateNatModWrapperRegistration TemplateNatModWrapperResult
 TemplateNatShiftRightValidation.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Record oracle_flags := {
  flag_add : bool; flag_mul : bool; flag_pow : bool; flag_shl : bool;
  flag_sub : bool; flag_beq : bool; flag_ble : bool;
  flag_div : bool; flag_mod : bool; flag_shr : bool }.

Definition oracle_name (ind : inductive) (name : string) : kername :=
 (ind.(inductive_mind).1, name).
Definition oracle_add ind := oracle_name ind "[""Nat"",""add""]@0".
Definition oracle_mul ind := oracle_name ind "[""Nat"",""mul""]@0".
Definition oracle_pow ind := oracle_name ind "[""Nat"",""pow""]@0".
Definition oracle_shl ind := oracle_name ind "[""Nat"",""shiftLeft""]@0".
Definition oracle_pred ind := oracle_name ind "[""Nat"",""pred""]@0".
Definition oracle_sub ind := oracle_name ind "[""Nat"",""sub""]@0".
Definition oracle_beq ind := oracle_name ind "[""Nat"",""beq""]@0".
Definition oracle_ble ind := oracle_name ind "[""Nat"",""ble""]@0".
Definition oracle_div ind := oracle_name ind "[""Nat"",""div""]@0".
Definition oracle_mod ind := oracle_name ind "[""Nat"",""mod""]@0".
Definition oracle_modcore ind := oracle_name ind "[""Nat"",""modCore""]@0".
Definition oracle_shr ind := oracle_name ind "[""Nat"",""shiftRight""]@0".

Definition oracle_probe (p : partial (option unit)) : partial bool :=
 p_bind p (fun r => p_ret (match r with Some _ => true | None => false end)).

Definition oracle_registration declarations universes valid_sort valid_instance
  (ind boolean : inductive) : partial oracle_flags :=
 let c kn := Ast.tConst kn [] in
 p_bind (oracle_probe (arithmetic_validate_addition_frame declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)))) (fun add =>
 p_bind (oracle_probe (arithmetic_validate_multiplication declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind)))) (fun mul =>
 p_bind (oracle_probe (arithmetic_validate_power declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind))
   (c (oracle_pow ind)))) (fun pow =>
 p_bind (oracle_probe (arithmetic_validate_shift_left declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind))
   (c (oracle_shl ind)))) (fun shl =>
 p_bind (oracle_probe (arithmetic_validate_subtraction declarations universes
   valid_sort valid_instance ind (c (oracle_pred ind)) (c (oracle_sub ind)))) (fun sub =>
 p_bind (oracle_probe (arithmetic_validate_boolean declarations universes
   valid_sort valid_instance ind boolean natural_equal (c (oracle_beq ind)))) (fun beq =>
 p_bind (oracle_probe (arithmetic_validate_boolean declarations universes
   valid_sort valid_instance ind boolean natural_less_equal (c (oracle_ble ind)))) (fun ble =>
 p_bind (oracle_probe (arithmetic_worker_entry_check declarations universes
   valid_sort valid_instance ind boolean
   (arithmetic_worker_entry_candidate_in declarations ind boolean (c (oracle_div ind)) true))) (fun div =>
 p_bind (oracle_probe (arithmetic_mod_check declarations universes
   valid_sort valid_instance ind boolean
   (arithmetic_worker_entry_candidate_in declarations ind boolean (c (oracle_modcore ind)) false)
   (c (oracle_mod ind)))) (fun md =>
 p_bind (oracle_probe (arithmetic_validate_shift_right declarations universes
   valid_sort valid_instance ind boolean (c (oracle_div ind)) (c (oracle_shr ind)))) (fun shr =>
 p_ret {| flag_add := add; flag_mul := mul; flag_pow := pow; flag_shl := shl;
          flag_sub := sub; flag_beq := beq; flag_ble := ble;
          flag_div := div; flag_mod := md; flag_shr := shr |})))))))))).

Definition oracle_nat_registration declarations universes valid_sort valid_instance
  (ind : inductive) : partial oracle_flags :=
 let c kn := Ast.tConst kn [] in
 p_bind (oracle_probe (arithmetic_validate_addition_frame declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)))) (fun add =>
 p_bind (oracle_probe (arithmetic_validate_multiplication declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind)))) (fun mul =>
 p_bind (oracle_probe (arithmetic_validate_power declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind))
   (c (oracle_pow ind)))) (fun pow =>
 p_bind (oracle_probe (arithmetic_validate_shift_left declarations universes
   valid_sort valid_instance ind (c (oracle_add ind)) (c (oracle_mul ind))
   (c (oracle_shl ind)))) (fun shl =>
 p_bind (oracle_probe (arithmetic_validate_subtraction declarations universes
   valid_sort valid_instance ind (c (oracle_pred ind)) (c (oracle_sub ind)))) (fun sub =>
 p_ret {| flag_add := add; flag_mul := mul; flag_pow := pow; flag_shl := shl;
          flag_sub := sub; flag_beq := false; flag_ble := false;
          flag_div := false; flag_mod := false; flag_shr := false |}))))).

(** The guarded value of a numeric operation. *)
Definition oracle_checked (op : NatLit.nat_op) (a b : NatLit.natlit) : option NatLit.natlit :=
 match NatLit.nat_op_checked op a b with
 | Some (NatLit.RNat r) => Some r
 | _ => None end.
Definition oracle_checked_bool (op : NatLit.nat_op) (a b : NatLit.natlit) : option bool :=
 match NatLit.nat_op_checked op a b with
 | Some (NatLit.RBool r) => Some r
 | _ => None end.

Definition oracle_ops (ind : inductive) (flags : oracle_flags) (kn : kername) : option op_kind :=
 if flags.(flag_add) && eqb kn (oracle_add ind) then Some (op_nat (oracle_checked NatLit.NatAdd))
 else if flags.(flag_mul) && eqb kn (oracle_mul ind) then Some (op_nat (oracle_checked NatLit.NatMul))
 else if flags.(flag_pow) && eqb kn (oracle_pow ind) then Some (op_nat (oracle_checked NatLit.NatPow))
 else if flags.(flag_shl) && eqb kn (oracle_shl ind) then Some (op_nat (oracle_checked NatLit.NatShiftLeft))
 else if flags.(flag_sub) && eqb kn (oracle_sub ind) then Some (op_nat (oracle_checked NatLit.NatSub))
 else if flags.(flag_beq) && eqb kn (oracle_beq ind) then Some (op_bool (oracle_checked_bool NatLit.NatBeq))
 else if flags.(flag_ble) && eqb kn (oracle_ble ind) then Some (op_bool (oracle_checked_bool NatLit.NatBle))
 else if flags.(flag_div) && eqb kn (oracle_div ind) then Some (op_nat (oracle_checked NatLit.NatDiv))
 else if flags.(flag_mod) && eqb kn (oracle_mod ind) then Some (op_nat (oracle_checked NatLit.NatMod))
 else if flags.(flag_shr) && eqb kn (oracle_shr ind) then Some (op_nat (oracle_checked NatLit.NatShiftRight))
 else None.

Lemma oracle_checked_spec op a b r :
 oracle_checked op a b = Some r -> NatLit.nat_op_eval op a b = NatLit.RNat r.
Proof.
 unfold oracle_checked. destruct NatLit.nat_op_checked as [[]|] eqn:h; try discriminate.
 intros [= <-]. symmetry. exact (NatLit.nat_op_checked_spec _ _ _ _ h).
Qed.
Lemma oracle_checked_bool_spec op a b r :
 oracle_checked_bool op a b = Some r -> NatLit.nat_op_eval op a b = NatLit.RBool r.
Proof.
 unfold oracle_checked_bool. destruct NatLit.nat_op_checked as [[]|] eqn:h; try discriminate.
 intros [= <-]. symmetry. exact (NatLit.nat_op_checked_spec _ _ _ _ h).
Qed.

Lemma oracle_probe_true p : oracle_probe p ↦ true -> p ↦ Some tt.
Proof.
 intro run. destruct (arithmetic_validation_bind_inv _ _ _ run) as [[[]|] [first second]].
 - exact first.
 - apply arithmetic_validation_return_inv in second. discriminate second.
Qed.
Lemma oracle_probe_total p : (exists r, p ↦ r) -> exists b, oracle_probe p ↦ b.
Proof.
 intros [r run]. eexists. unfold oracle_probe.
 eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

Lemma oracle_nat_registration_no_bool declarations universes valid_sort valid_instance ind flags kn f :
  oracle_nat_registration declarations universes valid_sort valid_instance ind ↦ flags ->
  oracle_ops ind flags kn <> Some (op_bool f).
Proof.
  intros run. unfold oracle_nat_registration in run.
  repeat match type of run with
  | p_bind _ _ ↦ _ =>
      apply arithmetic_validation_bind_inv in run;
      let flag := fresh "flag" in
      destruct run as [flag [_ run]]
  end.
  apply arithmetic_validation_return_inv in run. subst flags.
  unfold oracle_ops; cbn [flag_add flag_mul flag_pow flag_shl flag_sub flag_beq flag_ble flag_div flag_mod flag_shr andb].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  {key md} (view : literal_nat_rule_view key md)
  (found : lookup_env Σ.1 key = Some (InductiveDecl md))
  {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
  (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u).

Local Abbreviation lit n := (tNat (mkInd key 0) n).
Local Abbreviation nat := (mkInd key 0).
Local Abbreviation bool_ind := (mkInd boolean 0).
Local Abbreviation c kn := (Ast.tConst kn []).
Local Abbreviation run_of p := (p declarations (template_universes Σ) valid_sort valid_instance).

Lemma oracle_nat_registered kn op g f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key -> trans f = Ast.tConst kn [] ->
 (forall a b, NatLit.nat_op_eval op a b = NatLit.RNat (g a b)) ->
 (forall Γ, wf_local Σ Γ -> forall a b,
   ∥ Σ ⨾ Γ ⊢ arithmetic_call key f (lit a) (lit b) ≡ lit (g a b) : literal_nat_type key ∥) ->
 op_registered (Σ := Σ) (key := key) (boolean := boolean) kn (op_nat (oracle_checked op)).
Proof.
 intros typed erased value conversion.
 pose proof (binary_const wfΣ hInj hNorm key key [] kn [] f typed erased) as ->.
 split.
 - intros Γ local. exact (arithmetic_closed_function wfΣ Γ _ typed local).
 - intros Γ local a b r eq. apply oracle_checked_spec in eq. rewrite value in eq.
   injection eq as <-. exact (conversion Γ local a b).
Qed.

Lemma oracle_bool_registered kn op operation f :
 Σ ⨾ [] ⊢ f : arithmetic_boolean_binary_type key boolean -> trans f = Ast.tConst kn [] ->
 (forall a b, NatLit.nat_op_eval op a b = NatLit.RBool (natural_boolean_value operation a b)) ->
 arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean) operation f ->
 op_registered (Σ := Σ) (key := key) (boolean := boolean) kn (op_bool (oracle_checked_bool op)).
Proof.
 intros typed erased value laws.
 pose proof (binary_const wfΣ hInj hNorm key boolean [] kn [] f typed erased) as ->.
 split.
 - intros Γ local. exact (arithmetic_boolean_closed_function wfΣ Γ _ typed local).
 - intros Γ local a b r eq. apply oracle_checked_bool_spec in eq. rewrite value in eq.
   injection eq as <-. constructor.
   exact (arithmetic_boolean_conversion wfΣ Γ operation _ local
     (arithmetic_open_boolean_instances wfΣ view found bview bfound operation _ typed laws Γ local) a b).
Qed.

Lemma oracle_addition_registered :
 run_of arithmetic_validate_addition_frame nat (c (oracle_add nat)) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_add nat)
   (op_nat (oracle_checked NatLit.NatAdd)) ∥.
Proof.
 intro run.
 destruct (arithmetic_addition_frame_sound wfΣ hInj hHeads hNorm hComparison translated
   view found valid_sort valid_instance sorts instances _ run) as [[f [[typed erased] laws]]].
 constructor. eapply (oracle_nat_registered _ NatLit.NatAdd NatLit.add f typed erased); [reflexivity|].
 intros Γ local a b. constructor.
 exact (arithmetic_addition_conversion wfΣ view found Γ f local
   (arithmetic_open_addition_instances wfΣ view found f typed laws Γ local) a b).
Qed.

Lemma oracle_multiplication_conversion addition f :
 Σ ⨾ [] ⊢ addition : arithmetic_binary_type key -> arithmetic_open_addition_equations (Σ := Σ) (key := key) addition ->
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key -> arithmetic_open_multiplication_equations (Σ := Σ) (key := key) addition f ->
 forall Γ, wf_local Σ Γ -> forall a b,
 Σ ⨾ Γ ⊢ arithmetic_call key f (lit a) (lit b) ≡ lit (NatLit.mul a b) : literal_nat_type key.
Proof.
 intros typed_add laws_add typed laws Γ local a b.
 exact (arithmetic_multiplication_conversion wfΣ view found Γ addition f local
   (arithmetic_closed_function wfΣ Γ _ typed_add local)
   (arithmetic_open_addition_instances wfΣ view found addition typed_add laws_add Γ local)
   (arithmetic_open_multiplication_instances wfΣ view found addition f typed_add typed laws Γ local)
   a b).
Qed.

Lemma oracle_multiplication_registered :
 run_of arithmetic_validate_multiplication nat (c (oracle_add nat)) (c (oracle_mul nat)) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_mul nat)
   (op_nat (oracle_checked NatLit.NatMul)) ∥.
Proof.
 intro run.
 destruct (arithmetic_multiplication_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ run)
   as [[addition [f [[[typed_add erased_add] laws_add] [[typed erased] laws]]]]].
 constructor. eapply (oracle_nat_registered _ NatLit.NatMul NatLit.mul f typed erased); [reflexivity|].
 intros Γ local a b. constructor.
 exact (oracle_multiplication_conversion addition f typed_add laws_add typed laws Γ local a b).
Qed.

Lemma oracle_power_registered :
 run_of arithmetic_validate_power nat (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_pow nat))
   ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_pow nat)
   (op_nat (oracle_checked NatLit.NatPow)) ∥.
Proof.
 intro run.
 destruct (arithmetic_power_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ _ run)
   as [[addition [multiplication [f [[[[typed_add erased_add] laws_add]
        [[typed_mul erased_mul] laws_mul]] [[typed erased] laws]]]]]].
 constructor. eapply (oracle_nat_registered _ NatLit.NatPow NatLit.pow f typed erased); [reflexivity|].
 intros Γ local a b. constructor.
 exact (arithmetic_power_conversion wfΣ view found Γ multiplication f local
   (arithmetic_closed_function wfΣ Γ _ typed_mul local)
   (oracle_multiplication_conversion addition multiplication typed_add laws_add typed_mul laws_mul Γ local)
   (arithmetic_open_power_instances wfΣ view found multiplication f typed_mul typed laws Γ local)
   a b).
Qed.

Lemma oracle_shift_left_registered :
 run_of arithmetic_validate_shift_left nat (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_shl nat))
   ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_shl nat)
   (op_nat (oracle_checked NatLit.NatShiftLeft)) ∥.
Proof.
 intro run.
 destruct (arithmetic_shift_left_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ _ run)
   as [[addition [multiplication [f [[[[typed_add erased_add] laws_add]
        [[typed_mul erased_mul] laws_mul]] [[typed erased] laws]]]]]].
 constructor. eapply (oracle_nat_registered _ NatLit.NatShiftLeft NatLit.shiftl f typed erased); [reflexivity|].
 intros Γ local a b. constructor.
 exact (arithmetic_shift_left_conversion wfΣ view found Γ multiplication f local
   (arithmetic_closed_function wfΣ Γ _ typed local)
   (oracle_multiplication_conversion addition multiplication typed_add laws_add typed_mul laws_mul Γ local)
   (arithmetic_open_shift_left_instances wfΣ view found multiplication f typed_mul typed laws Γ local)
   a b).
Qed.

Lemma oracle_unary_closed Γ p :
 Σ ⨾ [] ⊢ p : arithmetic_unary_type key -> wf_local Σ Γ -> Σ ⨾ Γ ⊢ p : arithmetic_unary_type key.
Proof.
 intros typed local. pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l; exact local).
 pose proof (weakening (gcc := gcc) Σ [] Γ p (arithmetic_unary_type key) wfΣ extended typed) as weakened.
 rewrite app_context_nil_l in weakened. rewrite (lift_closed _ 0 p closed) in weakened.
 cbn [arithmetic_unary_type literal_nat_type lift0 lift] in weakened.
 exact weakened.
Qed.

Lemma oracle_subtraction_registered :
 run_of arithmetic_validate_subtraction nat (c (oracle_pred nat)) (c (oracle_sub nat)) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_sub nat)
   (op_nat (oracle_checked NatLit.NatSub)) ∥.
Proof.
 intro run.
 destruct (arithmetic_subtraction_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ run)
   as [[predecessor [f [[[typed_pred erased_pred] laws_pred] [[typed erased] laws]]]]].
 constructor. eapply (oracle_nat_registered _ NatLit.NatSub NatLit.sub f typed erased); [reflexivity|].
 intros Γ local a b. constructor.
 exact (arithmetic_subtraction_conversion wfΣ view found Γ predecessor f local
   (oracle_unary_closed Γ _ typed_pred local)
   (arithmetic_predecessor_conversion wfΣ view found predecessor typed_pred laws_pred Γ local)
   (arithmetic_open_subtraction_instances wfΣ view found predecessor f typed_pred typed laws Γ local)
   a b).
Qed.

Lemma oracle_boolean_registered operation op kn :
 (forall a b, NatLit.nat_op_eval op a b = NatLit.RBool (natural_boolean_value operation a b)) ->
 run_of arithmetic_validate_boolean nat bool_ind operation (c kn) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) kn (op_bool (oracle_checked_bool op)) ∥.
Proof.
 intros value run.
 destruct (arithmetic_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances operation _ run)
   as [[f [[typed erased] laws]]].
 constructor. exact (oracle_bool_registered kn op operation f typed erased value laws).
Qed.

Lemma oracle_division_correct e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) :
 e.(entry_registration).(registration_quotient) = true ->
 forall Γ, wf_local Σ Γ -> forall a b,
 ∥ Σ ⨾ Γ ⊢ arithmetic_call key (entry_source_function _ _ _ _ certificate) (lit a) (lit b) ≡
     lit (NatLit.div a b) : literal_nat_type key ∥.
Proof.
 intros role Γ local a b.
 pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison view found
   bview bfound e certificate Γ (NatLit.to_N a) (NatLit.to_N b) local) as correct.
 rewrite role in correct. rewrite !NatLit.of_N_to_N in correct. exact correct.
Qed.

Lemma oracle_division_registered :
 run_of arithmetic_worker_entry_check nat bool_ind
   (arithmetic_worker_entry_candidate_in declarations nat bool_ind (c (oracle_div nat)) true) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_div nat)
   (op_nat (oracle_checked NatLit.NatDiv)) ∥.
Proof.
 intro run.
 destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances _ run) as [certificate].
 constructor.
 eapply (oracle_nat_registered _ NatLit.NatDiv NatLit.div _
   (entry_function_typed _ _ _ _ certificate) (entry_function_erased _ _ _ _ certificate)); [reflexivity|].
 exact (oracle_division_correct _ certificate eq_refl).
Qed.

Lemma oracle_closed_conversion Γ t u :
 Σ ⨾ [] ⊢ t ≡ u : literal_nat_type key -> wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ t ≡ u : literal_nat_type key.
Proof.
 intros converted local.
 destruct (conv_typing wfΣ _ _ _ _ converted) as [typed_left typed_right].
 pose proof (subject_closed (wfΣ := wfΣ) typed_left) as closed_left.
 pose proof (subject_closed (wfΣ := wfΣ) typed_right) as closed_right.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l; exact local).
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
    extended eq_refl converted) as weakened.
 rewrite !app_context_nil_l in weakened. cbn [app_context] in weakened.
 rewrite (lift_closed _ 0 t closed_left), (lift_closed _ 0 u closed_right) in weakened.
 cbn [literal_nat_type lift0 lift] in weakened. exact weakened.
Qed.

Lemma oracle_modulo_registered :
 run_of arithmetic_mod_check nat bool_ind
   (arithmetic_worker_entry_candidate_in declarations nat bool_ind (c (oracle_modcore nat)) false)
   (c (oracle_mod nat)) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_mod nat)
   (op_nat (oracle_checked NatLit.NatMod)) ∥.
Proof.
 intro run.
 destruct (arithmetic_mod_check_sound wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances _ _ run) as [certificate].
 constructor.
 eapply (oracle_nat_registered _ NatLit.NatMod NatLit.modulo _
   (mod_function_typed _ _ _ _ _ certificate) (mod_function_erased _ _ _ _ _ certificate)); [reflexivity|].
 intros Γ local a b.
 pose proof (arithmetic_mod_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
   _ _ certificate (NatLit.to_N a) (NatLit.to_N b) eq_refl) as correct.
 rewrite !NatLit.of_N_to_N in correct. destruct correct as [correct]. constructor.
 exact (oracle_closed_conversion Γ _ _ correct local).
Qed.

Lemma oracle_shift_right_registered :
 run_of arithmetic_validate_shift_right nat bool_ind (c (oracle_div nat)) (c (oracle_shr nat)) ↦ Some tt ->
 ∥ op_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_shr nat)
   (op_nat (oracle_checked NatLit.NatShiftRight)) ∥.
Proof.
 intro run.
 destruct (arithmetic_shift_right_validation_sound wfΣ hInj hHeads hNorm hComparison translated
   view found bview bfound valid_sort valid_instance sorts instances _ _ run)
   as [[certificate [f [[typed erased] laws]]]].
 constructor.
 eapply (oracle_nat_registered _ NatLit.NatShiftRight NatLit.shiftr f typed erased); [reflexivity|].
 intros Γ local a b.
 exact (arithmetic_shift_right_conversion wfΣ view found Γ _ f local
   (arithmetic_closed_function wfΣ Γ _ (entry_function_typed _ _ _ _ certificate) local)
   (oracle_division_correct _ certificate eq_refl Γ local)
   (arithmetic_open_shift_right_instances wfΣ view found _ f
     (entry_function_typed _ _ _ _ certificate) typed laws Γ local) a b).
Qed.

Theorem oracle_registration_sound flags :
 run_of oracle_registration nat bool_ind ↦ flags ->
 ops_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_ops nat flags).
Proof.
 intro run. unfold oracle_registration in run.
 repeat match type of run with
 | p_bind _ _ ↦ _ =>
   let b := fresh "b" in let first := fresh "first" in
   apply arithmetic_validation_bind_inv in run; destruct run as [b [first run]]
 end.
 apply arithmetic_validation_return_inv in run. subst flags.
 intros kn kind. unfold oracle_ops. cbn [flag_add flag_mul flag_pow flag_shl flag_sub flag_beq flag_ble flag_div flag_mod flag_shr andb].
 repeat match goal with
 | |- (if ?flag && eqb kn ?name then _ else _) = _ -> _ =>
   let h := fresh "h" in
   destruct (flag && eqb kn name) eqn:h;
   [apply andb_true_iff in h; destruct h as [-> h];
    apply (@eqb_eq kername _ kn name) in h; subst kn; intros [= <-]|]
 end; try discriminate.
 - exact (oracle_addition_registered (oracle_probe_true _ first)).
 - exact (oracle_multiplication_registered (oracle_probe_true _ first0)).
 - exact (oracle_power_registered (oracle_probe_true _ first1)).
 - exact (oracle_shift_left_registered (oracle_probe_true _ first2)).
 - exact (oracle_subtraction_registered (oracle_probe_true _ first3)).
 - exact (oracle_boolean_registered natural_equal NatLit.NatBeq _ (fun _ _ => eq_refl)
     (oracle_probe_true _ first4)).
 - exact (oracle_boolean_registered natural_less_equal NatLit.NatBle _ (fun _ _ => eq_refl)
     (oracle_probe_true _ first5)).
 - exact (oracle_division_registered (oracle_probe_true _ first6)).
 - exact (oracle_modulo_registered (oracle_probe_true _ first7)).
 - exact (oracle_shift_right_registered (oracle_probe_true _ first8)).
Qed.

Theorem oracle_registration_total :
 exists flags, run_of oracle_registration nat bool_ind ↦ flags.
Proof.
 unfold oracle_registration.
 destruct (oracle_probe_total _ (arithmetic_addition_frame_total wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances (c (oracle_add nat)))) as [b1 r1].
 destruct (oracle_probe_total _ (arithmetic_multiplication_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)))) as [b2 r2].
 destruct (oracle_probe_total _ (arithmetic_power_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_pow nat)))) as [b3 r3].
 destruct (oracle_probe_total _ (arithmetic_shift_left_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_shl nat)))) as [b4 r4].
 destruct (oracle_probe_total _ (arithmetic_subtraction_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_pred nat)) (c (oracle_sub nat)))) as [b5 r5].
 destruct (oracle_probe_total _ (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found bview bfound valid_sort valid_instance sorts instances
   natural_equal (c (oracle_beq nat)))) as [b6 r6].
 destruct (oracle_probe_total _ (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found bview bfound valid_sort valid_instance sorts instances
   natural_less_equal (c (oracle_ble nat)))) as [b7 r7].
 destruct (oracle_probe_total _ (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm
   hComparison translated view found bview bfound valid_sort valid_instance sorts instances
   (arithmetic_worker_entry_candidate_in declarations nat bool_ind (c (oracle_div nat)) true))) as [b8 r8].
 destruct (oracle_probe_total _ (arithmetic_mod_check_total wfΣ hInj hHeads hNorm
   hComparison translated view found bview bfound valid_sort valid_instance sorts instances
   (arithmetic_worker_entry_candidate_in declarations nat bool_ind (c (oracle_modcore nat)) false)
   (c (oracle_mod nat)))) as [b9 r9].
 destruct (oracle_probe_total _ (arithmetic_shift_right_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found bview bfound valid_sort valid_instance sorts instances
   (c (oracle_div nat)) (c (oracle_shr nat)))) as [b10 r10].
 eexists.
 eapply hasdef_bind; [exact r1|]. eapply hasdef_bind; [exact r2|].
 eapply hasdef_bind; [exact r3|]. eapply hasdef_bind; [exact r4|].
 eapply hasdef_bind; [exact r5|]. eapply hasdef_bind; [exact r6|].
 eapply hasdef_bind; [exact r7|]. eapply hasdef_bind; [exact r8|].
 eapply hasdef_bind; [exact r9|]. eapply hasdef_bind; [exact r10|]. apply hasdef_ret.
Qed.

Theorem oracle_nat_registration_sound flags :
 run_of oracle_nat_registration nat ↦ flags ->
 ops_registered (Σ := Σ) (key := key) (boolean := boolean) (oracle_ops nat flags).
Proof.
 intro run. unfold oracle_nat_registration in run.
 repeat match type of run with
 | p_bind _ _ ↦ _ =>
   let b := fresh "b" in let first := fresh "first" in
   apply arithmetic_validation_bind_inv in run; destruct run as [b [first run]]
 end.
 apply arithmetic_validation_return_inv in run. subst flags.
 intros kn kind. unfold oracle_ops. cbn [flag_add flag_mul flag_pow flag_shl flag_sub flag_beq flag_ble flag_div flag_mod flag_shr andb].
 repeat match goal with
 | |- (if ?flag && eqb kn ?name then _ else _) = _ -> _ =>
   let h := fresh "h" in
   destruct (flag && eqb kn name) eqn:h;
   [apply andb_true_iff in h; destruct h as [-> h];
    apply (@eqb_eq kername _ kn name) in h; subst kn; intros [= <-]|]
 end; try discriminate.
 - exact (oracle_addition_registered (oracle_probe_true _ first)).
 - exact (oracle_multiplication_registered (oracle_probe_true _ first0)).
 - exact (oracle_power_registered (oracle_probe_true _ first1)).
 - exact (oracle_shift_left_registered (oracle_probe_true _ first2)).
 - exact (oracle_subtraction_registered (oracle_probe_true _ first3)).
Qed.

Theorem oracle_nat_registration_total :
 exists flags, run_of oracle_nat_registration nat ↦ flags.
Proof.
 unfold oracle_nat_registration.
 destruct (oracle_probe_total _ (arithmetic_addition_frame_total wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances (c (oracle_add nat)))) as [b1 r1].
 destruct (oracle_probe_total _ (arithmetic_multiplication_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)))) as [b2 r2].
 destruct (oracle_probe_total _ (arithmetic_power_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_pow nat)))) as [b3 r3].
 destruct (oracle_probe_total _ (arithmetic_shift_left_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_add nat)) (c (oracle_mul nat)) (c (oracle_shl nat)))) as [b4 r4].
 destruct (oracle_probe_total _ (arithmetic_subtraction_validation_total wfΣ hInj hHeads hNorm
   hComparison translated view found valid_sort valid_instance sorts instances
   (c (oracle_pred nat)) (c (oracle_sub nat)))) as [b5 r5].
 eexists.
 eapply hasdef_bind; [exact r1|]. eapply hasdef_bind; [exact r2|].
 eapply hasdef_bind; [exact r3|]. eapply hasdef_bind; [exact r4|].
 eapply hasdef_bind; [exact r5|]. apply hasdef_ret.
Qed.

End Correctness.
