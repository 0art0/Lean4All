(* Distributed under the terms of the MIT license. *)
(** Truncated subtraction follows its defining equations and a separately
    certified predecessor. The carrier is never expanded by the checker. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst NatArithmetic.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedCumulTyping
 PCUICClosedTyp PCUICLiftSubst PCUICWeakeningTyp PCUICInstTyp PCUICInstDef PCUICInstConv PCUICSigmaCalculus.
Local Open Scope type_scope.

Lemma binary_subtraction_zero a : NatLit.sub a (NatLit.of_N 0) = a.
Proof. apply NatLit.to_N_inj. cbn [NatLit.sub NatLit.of_N NatLit.to_N]. apply N.sub_0_r. Qed.
Lemma binary_subtraction_successor a b :
 NatLit.sub a (NatLit.succ b) = nat_predecessor (NatLit.sub a b).
Proof. apply NatLit.to_N_inj. cbn [NatLit.sub NatLit.succ NatLit.to_N NatLit.of_N nat_predecessor].
 apply N.sub_succ_r. Qed.

Section Subtraction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_closed_unary Γ f :
 typing Σ [] f (arithmetic_unary_type key) -> wf_local Σ Γ -> typing Σ Γ f (arithmetic_unary_type key).
Proof.
 intros typed local. pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by now rewrite app_context_nil_l.
 pose proof (weakening (gcc := gcc) Σ [] Γ f (arithmetic_unary_type key) wfΣ extended typed) as weakened.
 rewrite app_context_nil_l, (lift_closed _ 0 f closed) in weakened.
 cbn [arithmetic_unary_type literal_nat_type lift0 lift map] in weakened. exact weakened.
Qed.

Lemma arithmetic_unary_application Γ f a :
 typing Σ Γ f (arithmetic_unary_type key) -> typing Σ Γ a (literal_nat_type key) ->
 typing Σ Γ (arithmetic_apply key (literal_nat_type key) f a) (literal_nat_type key).
Proof.
 intros function argument. pose proof (typing_wf_local function) as local.
 change (typing Σ Γ (arithmetic_apply key (literal_nat_type key) f a) ((literal_nat_type key){0 := a})).
 apply type_App; [exact (arithmetic_domain view found Γ local)| |exact function|exact argument].
 apply (literal_rule_type_typing _ key md view); [exact (arithmetic_context view found Γ local)|exact found].
Qed.

Record arithmetic_open_predecessor_equations p := {
 arithmetic_open_predecessor_zero : convSpec0 typing Σ (arithmetic_two_context key)
  (arithmetic_apply key (literal_nat_type key) p (tNat (mkInd key 0) (NatLit.of_N 0)))
  (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key);
 arithmetic_open_predecessor_successor : convSpec0 typing Σ (arithmetic_two_context key)
  (arithmetic_apply key (literal_nat_type key) p (literal_nat_next key (tRel 0)))
  (tRel 0) (literal_nat_type key)
}.

Lemma arithmetic_predecessor_conversion p :
 typing Σ [] p (arithmetic_unary_type key) -> arithmetic_open_predecessor_equations p ->
 forall Γ, wf_local Σ Γ -> forall a,
 convSpec0 typing Σ Γ (arithmetic_apply key (literal_nat_type key) p (tNat (mkInd key 0) a))
  (tNat (mkInd key 0) (nat_predecessor a)) (literal_nat_type key).
Proof.
 intros typed [zero step] Γ local a.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 pose proof (arithmetic_closed_unary Γ p typed local) as here.
 destruct (NatLit.pred_view a) as [b|] eqn:split.
 - pose proof (NatLit.pred_view_spec a) as shape. rewrite split in shape. subst a.
   assert (zero_typed : typing Σ Γ (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
    by (now apply type_Nat with (view := view)).
   assert (b_typed : typing Σ Γ (tNat (mkInd key 0) b) (literal_nat_type key))
    by (now apply type_Nat with (view := view)).
   pose (sigma := arithmetic_two_subst (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) b)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ _ _ zero_typed b_typed) eq_refl step) as converted.
   cbn [arithmetic_apply literal_nat_type literal_nat_next inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 _ p closed) in converted.
   replace (nat_predecessor (NatLit.succ b)) with b.
   2: { apply NatLit.to_N_inj. cbn [nat_predecessor NatLit.succ NatLit.of_N NatLit.to_N]. now rewrite N.pred_succ. }
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   change (convSpec0 typing Σ Γ
    (arithmetic_apply key (literal_nat_type key) p (tNat (mkInd key 0) (NatLit.succ b)))
    (arithmetic_apply key (literal_nat_type key) p (literal_nat_next key (tNat (mkInd key 0) b)))
    ((literal_nat_type key){0 := tNat (mkInd key 0) (NatLit.succ b)})).
   apply (arithmetic_apply_congruence wfΣ view found).
   + apply (literal_rule_type_typing _ key md view); [exact (arithmetic_context view found Γ local)|exact found].
   + now apply conv_Refl.
   + pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as exposed.
     unfold nat_literal_view in exposed. rewrite NatLit.pred_view_succ in exposed. exact exposed.
 - pose proof (NatLit.pred_view_spec a) as shape. rewrite split in shape. subst a.
   assert (zero_typed : typing Σ Γ (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
    by (now apply type_Nat with (view := view)).
   pose proof (convSpec0_inst (wfΣ := wfΣ) local
    (arithmetic_two_substitution (Σ := Σ) Γ _ _ zero_typed zero_typed) eq_refl zero) as converted.
   cbn [arithmetic_apply literal_nat_type inst arithmetic_two_subst map] in converted.
   rewrite !(inst_closed0 _ p closed) in converted. exact converted.
Qed.

Record arithmetic_subtraction_equations Γ p f := {
 arithmetic_subtraction_zero : forall a, convSpec0 typing Σ Γ
  (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N 0)))
  (tNat (mkInd key 0) a) (literal_nat_type key);
 arithmetic_subtraction_successor : forall a b, convSpec0 typing Σ Γ
  (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ b)))
  (arithmetic_apply key (literal_nat_type key) p
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))) (literal_nat_type key)
}.

Lemma arithmetic_subtraction_conversion Γ p f :
 wf_local Σ Γ -> typing Σ Γ p (arithmetic_unary_type key) ->
 (forall a, convSpec0 typing Σ Γ (arithmetic_apply key (literal_nat_type key) p (tNat (mkInd key 0) a))
  (tNat (mkInd key 0) (nat_predecessor a)) (literal_nat_type key)) ->
 arithmetic_subtraction_equations Γ p f -> forall a b,
 convSpec0 typing Σ Γ (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) b))
  (tNat (mkInd key 0) (NatLit.sub a b)) (literal_nat_type key).
Proof.
 intros local predecessor_typed predecessor_correct [zero step] a [b]. induction b using N.peano_rect.
 - rewrite binary_subtraction_zero. exact (zero a).
 - change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.succ (NatLit.of_N b))))
    (tNat (mkInd key 0) (NatLit.sub a (NatLit.succ (NatLit.of_N b)))) (literal_nat_type key)).
   change (convSpec0 typing Σ Γ
    (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b)))
    (tNat (mkInd key 0) (NatLit.sub a (NatLit.of_N b))) (literal_nat_type key)) in IHb.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact (step a (NatLit.of_N b))|].
   rewrite binary_subtraction_successor.
   eapply conv_Trans with (u := arithmetic_apply key (literal_nat_type key) p
     (tNat (mkInd key 0) (NatLit.sub a (NatLit.of_N b))));
     [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |].
   + change (convSpec0 typing Σ Γ
      (arithmetic_apply key (literal_nat_type key) p
       (arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b))))
      (arithmetic_apply key (literal_nat_type key) p (tNat (mkInd key 0) (NatLit.sub a (NatLit.of_N b))))
      ((literal_nat_type key){0 := arithmetic_call key f (tNat (mkInd key 0) a) (tNat (mkInd key 0) (NatLit.of_N b))})).
     apply (arithmetic_apply_congruence wfΣ view found).
     * apply (literal_rule_type_typing _ key md view); [exact (arithmetic_context view found Γ local)|exact found].
     * now apply conv_Refl.
     * exact IHb.
   + apply predecessor_correct.
Qed.
Record arithmetic_open_subtraction_equations predecessor f := {
 arithmetic_open_subtraction_zero :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (tNat (mkInd key 0) (NatLit.of_N 0)))
   (tRel 1) (literal_nat_type key);
 arithmetic_open_subtraction_successor :
  convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_call key f (tRel 1) (literal_nat_next key (tRel 0)))
   (arithmetic_apply key (literal_nat_type key) predecessor (arithmetic_call key f (tRel 1) (tRel 0)))
   (literal_nat_type key)
}.

Lemma arithmetic_open_subtraction_instances predecessor f :
 typing Σ [] predecessor (arithmetic_unary_type key) -> typing Σ [] f (arithmetic_binary_type key) ->
 arithmetic_open_subtraction_equations predecessor f ->
 forall Γ, wf_local Σ Γ -> arithmetic_subtraction_equations Γ predecessor f.
Proof.
 intros predecessor_typed function_typed [zero step] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) function_typed) as closed_f.
 pose proof (subject_closed (wfΣ := wfΣ) predecessor_typed) as closed_predecessor.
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
    !(inst_closed0 (arithmetic_two_subst a' b') predecessor closed_predecessor) in converted.
   eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact converted].
   eapply (arithmetic_call_congruence wfΣ view found Γ f);
    [exact function_here|apply conv_Refl; exact first|].
   pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ b) local found) as exposed.
   unfold nat_literal_view in exposed. rewrite NatLit.pred_view_succ in exposed. exact exposed.
Qed.
End Subtraction.
