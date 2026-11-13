(* Distributed under the terms of the MIT license. *)
(** Independently validate the recursive worker's actual dependencies. Names
    and the existence of proof terms authorize no arithmetic equation. The
    subtraction implementation and its predecessor are checked by the frozen
    reference runner before its result is used in a recursive-bound type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic
 PCUICNatSubtraction PCUICNatPredicates PCUICClosedTyp PCUICLiftSubst PCUICSigmaCalculus PCUICNatWorkerSignature PCUICNatWorkerBound.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICInstConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatPredicateFunction TemplateNatWorkerFunction
 TemplateConversionFoundations TemplateNatWorkerBound TemplateNatWorkerConversion TemplateNatSubtractionValidation TemplateNatPredecessorValidation.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_worker_dependencies_check declarations universes valid_sort valid_instance
 ind raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper :=
 direct_bind (arithmetic_worker_signature_check declarations universes valid_sort valid_instance
   ind raw_bound raw_worker) (fun _ =>
 direct_bind (arithmetic_predicate_function_check declarations universes valid_sort valid_instance
   ind raw_order) (fun _ =>
 direct_bind (arithmetic_validate_subtraction declarations universes valid_sort valid_instance
   ind raw_predecessor raw_subtract) (fun _ =>
 arithmetic_recursive_bound_check declarations universes valid_sort valid_instance
   ind raw_bound raw_order raw_subtract (Ast.tNat ind (NatLit.of_N 0)) raw_mapper))).

Record arithmetic_worker_dependencies
 {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) key
 raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper := {
 recursive_signature : arithmetic_worker_signature_witness Σ key raw_bound raw_worker;
 recursive_order : term;
 recursive_predecessor : term;
 recursive_subtract : term;
 recursive_mapper : term;
 recursive_order_typed : typing Σ [] recursive_order (arithmetic_predicate_binary_type key);
 recursive_predecessor_typed : typing Σ [] recursive_predecessor (arithmetic_unary_type key);
 recursive_predecessor_laws : arithmetic_open_predecessor_equations
   (Σ := Σ) (key := key) recursive_predecessor;
 recursive_subtract_typed : typing Σ [] recursive_subtract (arithmetic_binary_type key);
 recursive_subtract_laws : arithmetic_open_subtraction_equations
   (Σ := Σ) (key := key) recursive_predecessor recursive_subtract;
 recursive_mapper_typed : typing Σ [] recursive_mapper
   (arithmetic_worker_bound_signature key
     (checked_worker_bound_function Σ key raw_bound raw_worker recursive_signature)
     recursive_order recursive_subtract (tNat (mkInd key 0) (NatLit.of_N 0)));
 recursive_order_erasure : trans recursive_order = raw_order;
 recursive_predecessor_erasure : trans recursive_predecessor = raw_predecessor;
 recursive_subtract_erasure : trans recursive_subtract = raw_subtract;
 recursive_mapper_erasure : trans recursive_mapper = raw_mapper
}.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_worker_order_accepted raw :
 arithmetic_predicate_function_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw ↦ Some tt ->
 ∥ ∑ order, typing Σ [] order (arithmetic_predicate_binary_type key) * (trans order = raw) ∥.
Proof.
 intros observed.
 destruct (arithmetic_predicate_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw) as [result [run sound]].
 pose proof (direct_hasdef_unique _ _ _ run observed) as same.
 subst result;exact sound.
Qed.

Theorem arithmetic_worker_dependencies_sound raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper :
 arithmetic_worker_dependencies_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker raw_order
  raw_predecessor raw_subtract raw_mapper ↦ Some tt ->
 ∥ arithmetic_worker_dependencies Σ key raw_bound raw_worker raw_order
   raw_predecessor raw_subtract raw_mapper ∥.
Proof.
 unfold arithmetic_worker_dependencies_check,direct_bind;intros observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[accepted|] [signature_run rest]];
  [|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct accepted.
 destruct (arithmetic_worker_signature_accepted wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found _ _ _ signature_run) as [descriptor].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[accepted|] [order_run rest2]];
  [|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct accepted.
 destruct (arithmetic_worker_order_accepted _ order_run) as [[order [order_typed order_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[accepted|] [subtract_run mapper_run]];
  [|apply arithmetic_validation_return_inv in mapper_run;discriminate].
 destruct accepted.
 destruct (arithmetic_subtraction_validation_sound wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances _ _ subtract_run)
  as [[predecessor [subtract [[[pred_typed pred_erased] pred_laws]
    [[sub_typed sub_erased] sub_laws]]]]].
 pose proof (checked_worker_bound_typing Σ key raw_bound raw_worker descriptor) as bound_typed.
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 destruct (arithmetic_recursive_bound_check_correct wfΣ hInj hHeads hNorm hComparison
  declarations translated view found
  (checked_worker_bound_function Σ key raw_bound raw_worker descriptor) order subtract
  (tNat (mkInd key 0) (NatLit.of_N 0)) bound_typed order_typed sub_typed zero_typed
  valid_sort valid_instance sorts instances
  (checked_worker_sprop_valid Σ key raw_bound raw_worker descriptor) raw_mapper)
  as [result [run sound]].
 rewrite (checked_worker_bound_erasure Σ key raw_bound raw_worker descriptor),
  order_erased,sub_erased in run.
 pose proof (direct_hasdef_unique _ _ _ run mapper_run) as same.
 subst result.
 destruct sound as [[mapper [mapper_typed mapper_erased]]].
 apply sq;exact {| recursive_signature := descriptor;recursive_order := order;
  recursive_predecessor := predecessor;recursive_subtract := subtract;recursive_mapper := mapper;
  recursive_order_typed := order_typed;recursive_predecessor_typed := pred_typed;
  recursive_predecessor_laws := pred_laws;recursive_subtract_typed := sub_typed;
  recursive_subtract_laws := sub_laws;recursive_mapper_typed := mapper_typed;
  recursive_order_erasure := order_erased;recursive_predecessor_erasure := pred_erased;
  recursive_subtract_erasure := sub_erased;recursive_mapper_erasure := mapper_erased |}.
Qed.
Theorem arithmetic_worker_dependencies_total raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper :
 exists result, arithmetic_worker_dependencies_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker raw_order
  raw_predecessor raw_subtract raw_mapper ↦ result.
Proof.
 destruct (arithmetic_worker_signature_check_correct wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found raw_bound raw_worker)
  as [[accepted|] [signature_run sound]].
 2:{ exists None;unfold arithmetic_worker_dependencies_check;apply direct_bind_none;exact signature_run. }
 destruct accepted;destruct sound as [descriptor].
 destruct (arithmetic_predicate_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_order)
  as [[accepted|] [order_run sound]].
 2:{ exists None;unfold arithmetic_worker_dependencies_check;
   apply direct_bind_some with tt;[exact signature_run|];apply direct_bind_none;exact order_run. }
 destruct accepted;destruct sound as [[order [order_typed order_erased]]].
 destruct (arithmetic_subtraction_validation_total wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_predecessor raw_subtract)
  as [[accepted|] subtract_run].
 2:{ exists None;unfold arithmetic_worker_dependencies_check;
   apply direct_bind_some with tt;[exact signature_run|];
   apply direct_bind_some with tt;[exact order_run|];apply direct_bind_none;exact subtract_run. }
 destruct accepted.
 destruct (arithmetic_subtraction_validation_sound wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances _ _ subtract_run)
  as [[predecessor [subtract [[[pred_typed pred_erased] pred_laws]
   [[sub_typed sub_erased] sub_laws]]]]].
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 destruct (arithmetic_recursive_bound_check_correct wfΣ hInj hHeads hNorm hComparison
  declarations translated view found
  (checked_worker_bound_function Σ key raw_bound raw_worker descriptor) order subtract
  (tNat (mkInd key 0) (NatLit.of_N 0))
  (checked_worker_bound_typing Σ key raw_bound raw_worker descriptor) order_typed sub_typed zero_typed
  valid_sort valid_instance sorts instances
  (checked_worker_sprop_valid Σ key raw_bound raw_worker descriptor) raw_mapper)
  as [result [mapper_run sound]].
 rewrite (checked_worker_bound_erasure Σ key raw_bound raw_worker descriptor),order_erased,sub_erased in mapper_run.
 exists result;unfold arithmetic_worker_dependencies_check.
 apply direct_bind_some with tt;[exact signature_run|].
 apply direct_bind_some with tt;[exact order_run|].
 apply direct_bind_some with tt;[exact subtract_run|exact mapper_run].
Qed.

End Correctness.

Section RecursiveArguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper}
 (dependencies : arithmetic_worker_dependencies Σ key raw_bound raw_worker raw_order
   raw_predecessor raw_subtract raw_mapper).
Let descriptor := @recursive_signature cf gc Σ key _ _ _ _ _ _ dependencies.
Let bound := checked_worker_bound_function Σ key raw_bound raw_worker descriptor.
Let worker := checked_worker_function Σ key raw_bound raw_worker descriptor.
Let order := @recursive_order cf gc Σ key _ _ _ _ _ _ dependencies.
Let predecessor := @recursive_predecessor cf gc Σ key _ _ _ _ _ _ dependencies.
Let subtract := @recursive_subtract cf gc Σ key _ _ _ _ _ _ dependencies.
Let mapper := @recursive_mapper cf gc Σ key _ _ _ _ _ _ dependencies.
Let zero := tNat (mkInd key 0) (NatLit.of_N 0).
Let bound_typed := checked_worker_bound_typing Σ key raw_bound raw_worker descriptor.
Let worker_typed := checked_worker_function_typing Σ key raw_bound raw_worker descriptor.
Let order_typed := @recursive_order_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let predecessor_typed := @recursive_predecessor_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let subtract_typed := @recursive_subtract_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let mapper_typed := @recursive_mapper_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let predecessor_laws := @recursive_predecessor_laws cf gc Σ key _ _ _ _ _ _ dependencies.
Let subtract_laws := @recursive_subtract_laws cf gc Σ key _ _ _ _ _ _ dependencies.
Let sprop_valid := checked_worker_sprop_valid Σ key raw_bound raw_worker descriptor.

Lemma arithmetic_worker_dependencies_raw_call p0 p1 p2 p3 p4 :
 Ast.subst (List.map trans [p4;p3;p2;p1;p0]) 0
   (Ast.mkApps (trans worker) [Ast.tRel 4;Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]) =
 Ast.mkApps (trans worker) [trans p0;trans p1;trans p2;trans p3;trans p4].
Proof.
 rewrite TemplateConversionTranslation.template_subst_mkApps.
 assert (unchanged : Ast.subst (List.map trans [p4;p3;p2;p1;p0]) 0 (trans worker) = trans worker).
 { rewrite <- TemplateConversionTranslation.trans_subst.
   change (trans (subst0 [p4;p3;p2;p1;p0] worker) = trans worker).
   rewrite subst0_inst,(inst_closed0 _ _ (subject_closed worker_typed));reflexivity. }
 rewrite unchanged.
 cbn [List.map Ast.subst Nat.leb Init.Nat.sub List.nth_error].
 change (Ast.mkApps (trans worker)
  [Ast.lift 0 0 (trans p0);Ast.lift 0 0 (trans p1);Ast.lift 0 0 (trans p2);
   Ast.lift 0 0 (trans p3);Ast.lift 0 0 (trans p4)] =
  Ast.mkApps (trans worker) [trans p0;trans p1;trans p2;trans p3;trans p4]).
 rewrite <- !TemplateConversionTranslation.trans_lift.
 change (Ast.mkApps (trans worker)
  [trans (lift0 0 p0);trans (lift0 0 p1);trans (lift0 0 p2);trans (lift0 0 p3);trans (lift0 0 p4)] =
  Ast.mkApps (trans worker) [trans p0;trans p1;trans p2;trans p3;trans p4]).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_worker_dependencies_subtract Γ a b : wf_local Σ Γ ->
 convSpec0 typing Σ Γ
  (arithmetic_call key subtract (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
  (tNat (mkInd key 0) (NatLit.sub a b)) (literal_nat_type key).
Proof.
 intros local.
 apply (arithmetic_subtraction_conversion wfΣ view found Γ predecessor subtract local).
 - exact (arithmetic_closed_unary wfΣ Γ predecessor predecessor_typed local).
 - exact (arithmetic_predecessor_conversion wfΣ view found predecessor predecessor_typed predecessor_laws Γ local).
 - exact (arithmetic_open_subtraction_instances wfΣ view found predecessor subtract
    predecessor_typed subtract_typed subtract_laws Γ local).
Qed.

(** The recursive argument becomes a compact binary difference, and its bound
    proof is the same checked mapper application, retyped through conversion.
    Nothing here inspects that proof or infers a numerical bound from it. *)
Lemma arithmetic_worker_dependencies_recursive Γ a b fuel hy hle hf :
 wf_local Σ Γ ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero (tNat (mkInd key 0) b)) ->
 typing Σ Γ hle (arithmetic_predicate_call key order (tNat (mkInd key 0) b) (tNat (mkInd key 0) a)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a) (literal_nat_next key fuel)) ->
 let x := tNat (mkInd key 0) a in let y := tNat (mkInd key 0) b in
 let proof := arithmetic_worker_bound_apply (key := key) bound order subtract zero mapper [x;y;fuel;hy;hle;hf] in
 typing Σ Γ proof (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.sub a b)) fuel) ×
 arithmetic_worker_conversion Σ Γ key
  (Ast.mkApps (trans worker)
    [trans y;trans hy;trans fuel;trans (arithmetic_call key subtract x y);trans proof])
  (Ast.mkApps (trans worker)
    [trans y;trans hy;trans fuel;Ast.tNat (mkInd key 0) (NatLit.sub a b);trans proof]).
Proof.
 intros local tf thy thle thf;cbn zeta.
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (tx : typing Σ Γ (tNat (mkInd key 0) a) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 assert (ty : typing Σ Γ (tNat (mkInd key 0) b) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 destruct (arithmetic_worker_recursive_arguments wfΣ view found sprop_valid
  bound order subtract zero bound_typed order_typed subtract_typed zero_typed
  Γ mapper _ _ fuel hy hle hf _ local mapper_typed tx ty tf thy thle thf
  (arithmetic_worker_dependencies_subtract Γ a b local)) as [proof_typed related].
 split;[exact proof_typed|].
 pose proof (arithmetic_worker_call_arguments_conversion wfΣ view found sprop_valid
  bound zero bound_typed zero_typed Γ worker _ _ local worker_typed related) as converted.
 rewrite !arithmetic_worker_dependencies_raw_call in converted.
 exact converted.
Qed.
End RecursiveArguments.
