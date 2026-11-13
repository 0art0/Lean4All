(* Distributed under the terms of the MIT license. *)
(** Lean's left shift recurses on the count and doubles the input. Multiplication
    is a separately validated dependency, not a trusted operation-name tag. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedCumulTyping
 PCUICClosedTyp PCUICInstTyp PCUICInstDef PCUICInstConv PCUICSigmaCalculus.
Local Open Scope type_scope.
Lemma binary_shift_left_zero a : NatLit.shiftl a (NatLit.of_N 0) = a.
Proof. apply NatLit.to_N_inj;cbn [NatLit.shiftl NatLit.of_N NatLit.to_N];apply N.shiftl_0_r. Qed.
Lemma binary_shift_left_successor a b :
 NatLit.shiftl a (NatLit.succ b) = NatLit.shiftl (NatLit.mul (NatLit.of_N 2) a) b.
Proof.
 apply NatLit.to_N_inj;cbn [NatLit.shiftl NatLit.succ NatLit.mul NatLit.to_N NatLit.of_N].
 rewrite !N.shiftl_mul_pow2,N.pow_succ_r by apply N.le_0_l;nia.
Qed.
Section ShiftLeft.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md)).
Record arithmetic_shift_left_equations Γ multiplication function := {
 arithmetic_shift_left_zero : forall a, convSpec0 typing Σ Γ
  (arithmetic_call key function (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N 0)))
  (tNat (mkInd key 0) a) (literal_nat_type key);
 arithmetic_shift_left_successor : forall a b, convSpec0 typing Σ Γ
  (arithmetic_call key function (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ b)))
  (arithmetic_call key function
    (arithmetic_call key multiplication (tNat (mkInd key 0) (NatLit.of_N 2)) (tNat (mkInd key 0) a))
    (tNat (mkInd key 0) b)) (literal_nat_type key)
}.
Theorem arithmetic_shift_left_conversion Γ multiplication function :
 wf_local Σ Γ -> typing Σ Γ function (arithmetic_binary_type key) ->
 (forall a b,convSpec0 typing Σ Γ (arithmetic_call key multiplication
    (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
    (tNat (mkInd key 0) (NatLit.mul a b)) (literal_nat_type key)) ->
 arithmetic_shift_left_equations Γ multiplication function -> forall a b,
 convSpec0 typing Σ Γ (arithmetic_call key function (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
   (tNat (mkInd key 0) (NatLit.shiftl a b)) (literal_nat_type key).
Proof.
 intros local typed multiplication_correct [zero step] a [b];revert a.
 induction b using N.peano_rect;intro a.
 - rewrite binary_shift_left_zero;apply zero.
 - change (convSpec0 typing Σ Γ
    (arithmetic_call key function (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
    (tNat (mkInd key 0) (NatLit.shiftl a (NatLit.succ (NatLit.of_N b)))) (literal_nat_type key)).
   eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (step a (NatLit.of_N b))|].
   eapply conv_Trans with (u := arithmetic_call key function
      (tNat (mkInd key 0) (NatLit.mul (NatLit.of_N 2) a)) (tNat (mkInd key 0) (NatLit.of_N b))).
   + exact (wf_local_closed_context (wfΣ := wfΣ) local).
   + eapply (arithmetic_call_congruence wfΣ view found Γ function);
      [exact typed|apply multiplication_correct|apply conv_Refl;now apply type_Nat with (view := view)].
   + rewrite binary_shift_left_successor;apply IHb.
Qed.
Record arithmetic_open_shift_left_equations multiplication function := {
 arithmetic_open_shift_left_zero : convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key function (tRel 1) (tNat (mkInd key 0) (NatLit.of_N 0))) (tRel 1) (literal_nat_type key);
 arithmetic_open_shift_left_successor : convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key function (tRel 1) (literal_nat_next key (tRel 0)))
   (arithmetic_call key function (arithmetic_call key multiplication
      (tNat (mkInd key 0) (NatLit.of_N 2)) (tRel 1)) (tRel 0)) (literal_nat_type key)
}.
Lemma arithmetic_open_shift_left_instances multiplication function :
 typing Σ [] multiplication (arithmetic_binary_type key) ->
 typing Σ [] function (arithmetic_binary_type key) -> arithmetic_open_shift_left_equations multiplication function ->
 forall Γ,wf_local Σ Γ -> arithmetic_shift_left_equations Γ multiplication function.
Proof.
 intros multiplication_typed function_typed [zero step] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) function_typed) as closed_function.
 pose proof (subject_closed (wfΣ := wfΣ) multiplication_typed) as closed_multiplication.
 pose proof (arithmetic_closed_function wfΣ Γ function function_typed local) as function_here.
 constructor.
 - intro a;pose (a' := tNat (mkInd key 0) a);pose (b' := tNat (mkInd key 0) (NatLit.of_N 0)).
   assert (first : typing Σ Γ a' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   assert (second : typing Σ Γ b' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ a' b' first second) eq_refl zero) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') function closed_function) in converted;exact converted.
 - intros a b;pose (a' := tNat (mkInd key 0) a);pose (b' := tNat (mkInd key 0) b).
   assert (first : typing Σ Γ a' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   assert (second : typing Σ Γ b' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ a' b' first second) eq_refl step) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type literal_nat_next inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') function closed_function),
    !(inst_closed0 (arithmetic_two_subst a' b') multiplication closed_multiplication) in converted.
   eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   eapply (arithmetic_call_congruence wfΣ view found Γ function);
    [exact function_here|apply conv_Refl;exact first|].
   pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as exposed.
   unfold nat_literal_view in exposed;rewrite NatLit.pred_view_succ in exposed;exact exposed.
Qed.
End ShiftLeft.
