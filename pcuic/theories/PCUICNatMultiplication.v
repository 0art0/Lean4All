(* Distributed under the terms of the MIT license. *)
(** Multiplication is authorized by its own defining equations and the
    separately validated addition on which those equations depend. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst NatArithmetic.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedCumulTyping
 PCUICClosedTyp PCUICInstTyp PCUICInstDef PCUICInstConv PCUICSigmaCalculus.
Local Open Scope type_scope.

Lemma binary_multiplication_zero a : NatLit.mul a (NatLit.of_N 0) = NatLit.of_N 0.
Proof. apply NatLit.to_N_inj. cbn [NatLit.mul NatLit.of_N NatLit.to_N]. apply N.mul_0_r. Qed.
Lemma binary_multiplication_successor a b :
 NatLit.mul a (NatLit.succ b) = NatLit.add (NatLit.mul a b) a.
Proof. apply NatLit.to_N_inj. cbn [NatLit.mul NatLit.add NatLit.succ NatLit.to_N]. apply N.mul_succ_r. Qed.

Section Multiplication.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Record arithmetic_multiplication_equations Γ addition f := {
 arithmetic_multiplication_zero : forall a,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key);
 arithmetic_multiplication_successor : forall a b,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ b)))
   (arithmetic_call key addition
     (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b)) (tNat (mkInd key 0) a))
   (literal_nat_type key)
}.

Lemma arithmetic_multiplication_conversion Γ addition f :
 wf_local Σ Γ -> typing Σ Γ addition (arithmetic_binary_type key) ->
 arithmetic_addition_equations (Σ := Σ) (key := key) Γ addition ->
 arithmetic_multiplication_equations Γ addition f -> forall a b,
 convSpec0 typing Σ Γ
  (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
  (tNat (mkInd key 0) (NatLit.mul a b)) (literal_nat_type key).
Proof.
 intros local addition_typed addition_equations [zero step] a [b]. induction b using N.peano_rect.
 - rewrite binary_multiplication_zero. exact (zero a).
 - change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
    (tNat (mkInd key 0) (NatLit.mul a (NatLit.succ (NatLit.of_N b)))) (literal_nat_type key)).
   change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b)))
    (tNat (mkInd key 0) (NatLit.mul a (NatLit.of_N b))) (literal_nat_type key)) in IHb.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (step a (NatLit.of_N b))|].
   rewrite binary_multiplication_successor.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + eapply (arithmetic_call_congruence wfΣ view found Γ addition);
      [exact addition_typed|exact IHb|]. apply conv_Refl. now apply type_Nat with (view := view).
   + exact (arithmetic_addition_conversion wfΣ view found Γ addition local addition_equations
      (NatLit.mul a (NatLit.of_N b)) a).
Qed.

Record arithmetic_open_multiplication_equations addition f := {
 arithmetic_open_multiplication_zero :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key);
 arithmetic_open_multiplication_successor :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (literal_nat_next key (tRel 0)))
   (arithmetic_call key addition (arithmetic_call key f (tRel 1) (tRel 0)) (tRel 1))
   (literal_nat_type key)
}.

Lemma arithmetic_open_multiplication_instances addition f :
 typing Σ [] addition (arithmetic_binary_type key) -> typing Σ [] f (arithmetic_binary_type key) ->
 arithmetic_open_multiplication_equations addition f ->
 forall Γ, wf_local Σ Γ -> arithmetic_multiplication_equations Γ addition f.
Proof.
 intros addition_typed function_typed [zero step] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) function_typed) as closed_f.
 pose proof (subject_closed (wfΣ := wfΣ) addition_typed) as closed_addition.
 pose proof (arithmetic_closed_function wfΣ Γ f function_typed local) as function_here.
 constructor.
 - intro a.
   pose (a' := tNat (mkInd key 0) a).
   pose (b' := tNat (mkInd key 0) (NatLit.of_N 0)).
   assert (first : typing Σ Γ a' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   assert (second : typing Σ Γ b' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ a' b' first second) eq_refl zero) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') f closed_f) in converted. exact converted.
 - intros a b.
   pose (a' := tNat (mkInd key 0) a). pose (b' := tNat (mkInd key 0) b).
   assert (first : typing Σ Γ a' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   assert (second : typing Σ Γ b' (literal_nat_type key)) by (now apply type_Nat with (view := view)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ a' b' first second) eq_refl step) as converted.
   cbn [arithmetic_call arithmetic_apply arithmetic_unary_type literal_nat_type literal_nat_next inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 (arithmetic_two_subst a' b') f closed_f),
    !(inst_closed0 (arithmetic_two_subst a' b') addition closed_addition) in converted.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   eapply (arithmetic_call_congruence wfΣ view found Γ f);
    [exact function_here|apply conv_Refl; exact first|].
   pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as exposed.
   unfold nat_literal_view in exposed. rewrite NatLit.pred_view_succ in exposed. exact exposed.
Qed.
End Multiplication.
