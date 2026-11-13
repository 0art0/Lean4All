(* Distributed under the terms of the MIT license. *)
(** Conversion of bounded arithmetic workers. Actual source steps must be
    obtained by registration. Proposition arguments remain opaque terms. *)
From Stdlib Require Import NArith Lia ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatArithmeticFuel.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosedTyp
 PCUICAnnotatedCumulTyping PCUICNatArithmetic PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping.
Local Open Scope N_scope.

Section Workers.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {Γ : context} (local : wf_local Σ Γ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Definition fuel_number n := tNat (mkInd key 0) (NatLit.of_N n).

Lemma fuel_successor_conversion n :
 convSpec0 typing Σ Γ (literal_nat_next key (fuel_number n))
  (fuel_number (N.succ n)) (literal_nat_type key).
Proof.
 apply conv_Sym.
 pose proof (literal_rule_conversion wfΣ Γ key md view
   (NatLit.succ (NatLit.of_N n)) local found) as converted.
 unfold nat_literal_view in converted.
 rewrite NatLit.pred_view_succ in converted.
 exact converted.
Qed.

Context (bound_code : N -> N -> term)
 (worker : N -> N -> term -> term) (divisor : N).

Definition division_source_steps : Type :=
 forall fuel x proof, 0 < divisor -> x < N.succ fuel ->
 typing Σ Γ proof (bound_code x (N.succ fuel)) ->
 if N.leb divisor x then
  ∑ recursive_proof, typing Σ Γ recursive_proof (bound_code (x-divisor) fuel) *
   convSpec0 typing Σ Γ (worker (N.succ fuel) x proof)
    (literal_nat_next key (worker fuel (x-divisor) recursive_proof)) (literal_nat_type key)
 else convSpec0 typing Σ Γ (worker (N.succ fuel) x proof) (fuel_number 0) (literal_nat_type key).

Definition remainder_source_steps : Type :=
 forall fuel x proof, 0 < divisor -> x < N.succ fuel ->
 typing Σ Γ proof (bound_code x (N.succ fuel)) ->
 if N.leb divisor x then
  ∑ recursive_proof, typing Σ Γ recursive_proof (bound_code (x-divisor) fuel) *
   convSpec0 typing Σ Γ (worker (N.succ fuel) x proof)
    (worker fuel (x-divisor) recursive_proof) (literal_nat_type key)
 else convSpec0 typing Σ Γ (worker (N.succ fuel) x proof) (fuel_number x) (literal_nat_type key).

Theorem division_source_correct (steps : division_source_steps) :
 forall fuel x proof, 0 < divisor -> x < fuel ->
 typing Σ Γ proof (bound_code x fuel) ->
 convSpec0 typing Σ Γ (worker fuel x proof) (fuel_number (x/divisor)) (literal_nat_type key).
Proof.
 refine (N.peano_rect (fun fuel => forall x proof,
   0 < divisor -> x < fuel -> typing Σ Γ proof (bound_code x fuel) ->
   convSpec0 typing Σ Γ (worker fuel x proof) (fuel_number (x/divisor)) (literal_nat_type key)) _ _).
 - intros x proof positive bounded typed. exfalso; lia.
 - intros fuel previous x proof positive bounded typed.
   pose proof (steps fuel x proof positive bounded typed) as step.
   destruct (N.leb divisor x) eqn:ordered.
   + apply N.leb_le in ordered. destruct step as [recursive_proof [typed_recursive first]].
     pose proof (previous (x-divisor) recursive_proof positive ltac:(nia) typed_recursive) as rest.
     eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact first|].
     eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|
       exact (arithmetic_successor_congruence wfΣ view found Γ _ _ rest)|].
     rewrite <- (quotient_subtract_once x divisor positive ordered).
     apply fuel_successor_conversion.
   + apply N.leb_gt in ordered. rw (N.div_small x divisor ordered). exact step.
Qed.

Theorem remainder_source_correct (steps : remainder_source_steps) :
 forall fuel x proof, 0 < divisor -> x < fuel ->
 typing Σ Γ proof (bound_code x fuel) ->
 convSpec0 typing Σ Γ (worker fuel x proof) (fuel_number (x mod divisor)) (literal_nat_type key).
Proof.
 refine (N.peano_rect (fun fuel => forall x proof,
   0 < divisor -> x < fuel -> typing Σ Γ proof (bound_code x fuel) ->
   convSpec0 typing Σ Γ (worker fuel x proof) (fuel_number (x mod divisor)) (literal_nat_type key)) _ _).
 - intros x proof positive bounded typed. exfalso; lia.
 - intros fuel previous x proof positive bounded typed.
   pose proof (steps fuel x proof positive bounded typed) as step.
   destruct (N.leb divisor x) eqn:ordered.
   + apply N.leb_le in ordered. destruct step as [recursive_proof [typed_recursive first]].
     rewrite <- (remainder_subtract_once x divisor positive ordered).
     eapply conv_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact first|].
     apply previous; [exact positive|nia|exact typed_recursive].
   + apply N.leb_gt in ordered. rw (N.mod_small x divisor ordered). exact step.
Qed.
End Workers.
