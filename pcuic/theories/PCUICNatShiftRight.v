(* Distributed under the terms of the MIT license. *)
(** Right shift follows its actual defining equations and certified division. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst NatArithmetic.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedCumulTyping
 PCUICClosedTyp PCUICInstTyp PCUICInstDef PCUICInstConv PCUICSigmaCalculus.
Local Open Scope type_scope.

Lemma binary_shift_right_zero a : NatLit.shiftr a (NatLit.of_N 0) = a.
Proof. apply NatLit.to_N_inj;cbn [NatLit.shiftr NatLit.of_N NatLit.to_N];apply N.shiftr_0_r. Qed.
Lemma binary_shift_right_successor a b :
 NatLit.shiftr a (NatLit.succ b) = NatLit.div (NatLit.shiftr a b) (NatLit.of_N 2).
Proof.
 apply NatLit.to_N_inj;cbn [NatLit.shiftr NatLit.div NatLit.succ NatLit.to_N NatLit.of_N].
 rewrite N.shiftr_succ_r by apply N.le_0_l.
 apply N.div2_div.
Qed.

Section ShiftRight.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Record arithmetic_shift_right_equations Γ division f := {
 arithmetic_shift_right_zero : forall a,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tNat (mkInd key 0) a) (literal_nat_type key);
 arithmetic_shift_right_successor : forall a b,
  convSpec0 typing Σ Γ
   (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ b)))
   (arithmetic_call key division
     (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b)) (tNat (mkInd key 0) (NatLit.of_N 2)))
   (literal_nat_type key)
}.

Lemma arithmetic_shift_right_conversion Γ division f :
 wf_local Σ Γ -> typing Σ Γ division (arithmetic_binary_type key) ->
 (forall a b, ∥ convSpec0 typing Σ Γ (arithmetic_call key division
   (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
   (tNat (mkInd key 0) (NatLit.div a b)) (literal_nat_type key) ∥) ->
 arithmetic_shift_right_equations Γ division f -> forall a b,
 ∥ convSpec0 typing Σ Γ
  (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
  (tNat (mkInd key 0) (NatLit.shiftr a b)) (literal_nat_type key) ∥.
Proof.
 intros local division_typed division_equations [zero step] a [b]. induction b using N.peano_ind.
 - apply sq;rewrite binary_shift_right_zero;exact (zero a).
 - destruct IHb as [IHb].
   change (∥ convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
    (tNat (mkInd key 0) (NatLit.shiftr a (NatLit.succ (NatLit.of_N b)))) (literal_nat_type key) ∥).
   change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b)))
    (tNat (mkInd key 0) (NatLit.shiftr a (NatLit.of_N b))) (literal_nat_type key)) in IHb.
   destruct (division_equations (NatLit.shiftr a (NatLit.of_N b)) (NatLit.of_N 2)) as [calculated].
   apply sq.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (step a (NatLit.of_N b))|].
   rewrite binary_shift_right_successor.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + eapply (arithmetic_call_congruence wfΣ view found Γ division);
      [exact division_typed|exact IHb|]. apply conv_Refl. now apply type_Nat with (view := view).
   + exact calculated.
Qed.

Record arithmetic_open_shift_right_equations division f := {
 arithmetic_open_shift_right_zero :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tRel 1) (literal_nat_type key);
 arithmetic_open_shift_right_successor :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (literal_nat_next key (tRel 0)))
   (arithmetic_call key division (arithmetic_call key f (tRel 1) (tRel 0)) (tNat (mkInd key 0) (NatLit.of_N 2)))
   (literal_nat_type key)
}.

Lemma arithmetic_open_shift_right_instances division f :
 typing Σ [] division (arithmetic_binary_type key) -> typing Σ [] f (arithmetic_binary_type key) ->
 arithmetic_open_shift_right_equations division f ->
 forall Γ, wf_local Σ Γ -> arithmetic_shift_right_equations Γ division f.
Proof.
 intros division_typed function_typed [zero step] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) function_typed) as closed_f.
 pose proof (subject_closed (wfΣ := wfΣ) division_typed) as closed_division.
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
    !(inst_closed0 (arithmetic_two_subst a' b') division closed_division) in converted.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   eapply (arithmetic_call_congruence wfΣ view found Γ f);
    [exact function_here|apply conv_Refl; exact first|].
   pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as exposed.
   unfold nat_literal_view in exposed. rewrite NatLit.pred_view_succ in exposed. exact exposed.
Qed.
End ShiftRight.
