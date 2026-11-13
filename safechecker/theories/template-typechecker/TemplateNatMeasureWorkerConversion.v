(* Distributed under the terms of the MIT license. *)
(** Numerical refinement of actual Nat-measure workers. These private
    contracts must be derived from independently checked worker equations.
    Mathematical bounds never follow from an opaque Source proof argument. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatArithmeticBits.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerConversion.
Local Open Scope N_scope.

Section MeasureWorkers.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {Γ : context} {key : kername}
 (bound_proof : N -> N -> Ast.term -> Prop)
 (worker : N -> N -> N -> Ast.term -> Ast.term).
Local Notation "l ≈ r" := (arithmetic_worker_conversion Σ Γ key l r) (at level 70).
Local Abbreviation number := (@arithmetic_worker_number key).

Definition arithmetic_erased_gcd_steps : Prop :=
 forall fuel m n proof, m < N.succ fuel -> bound_proof m (N.succ fuel) proof ->
 if N.eqb m 0 then worker (N.succ fuel) m n proof ≈ number n
 else exists recursive_proof, bound_proof (n mod m) fuel recursive_proof /\
  worker (N.succ fuel) m n proof ≈ worker fuel (n mod m) m recursive_proof.

Theorem arithmetic_erased_gcd_correct : arithmetic_erased_gcd_steps ->
 forall fuel m n proof, m < fuel -> bound_proof m fuel proof ->
 worker fuel m n proof ≈ number (N.gcd m n).
Proof.
 intros steps fuel. induction fuel using N.peano_ind;intros m n proof bounded typed.
 - lia.
 - pose proof (steps fuel m n proof bounded typed) as step.
   destruct (N.eqb_spec m 0) as [->|nonzero].
   + now rewrite N.gcd_0_l.
   + destruct step as [recursive_proof [recursive_typed equation]].
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
       [exact equation|].
     rewrite <- N.Lcm0.gcd_mod.
     apply IHfuel;[|exact recursive_typed].
     pose proof (N.mod_lt n m nonzero). lia.
Qed.

(** The continuation premise records composition through actual, certified
    addition and the selected bit. It keeps recursive proof witnesses in Prop
    and does not identify application annotations after erasure. *)
Definition arithmetic_erased_bit_steps (operation : bit_operation) : Prop :=
 forall fuel a b proof, a < N.succ fuel -> bound_proof a (N.succ fuel) proof ->
 if N.eqb a 0 then
  worker (N.succ fuel) a b proof ≈ number (if bit_function operation false true then b else 0)
 else if N.eqb b 0 then
  worker (N.succ fuel) a b proof ≈ number (if bit_function operation true false then a else 0)
 else exists recursive_proof, bound_proof (a / 2) fuel recursive_proof /\
  forall answer, worker fuel (a / 2) (b / 2) recursive_proof ≈ number answer ->
  worker (N.succ fuel) a b proof ≈
   number (bit_recompose (bit_function operation (N.odd a) (N.odd b)) answer).

Theorem arithmetic_erased_bit_correct operation : arithmetic_erased_bit_steps operation ->
 forall fuel a b proof, a < fuel -> bound_proof a fuel proof ->
 worker fuel a b proof ≈ number (bit_result operation a b).
Proof.
 intros steps fuel. induction fuel using N.peano_ind;intros a b proof bounded typed.
 - lia.
 - pose proof (steps fuel a b proof bounded typed) as step.
   destruct (N.eqb_spec a 0) as [->|nonzero_a].
   + now rewrite bit_result_zero_left.
   + destruct (N.eqb_spec b 0) as [->|nonzero_b].
     * now rewrite bit_result_zero_right.
     * destruct step as [recursive_proof [recursive_typed continue]].
       rewrite bit_result_halves.
       apply continue. apply IHfuel;[|exact recursive_typed].
       pose proof (N.div_lt a 2 ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem arithmetic_erased_gcd_entry (steps : arithmetic_erased_gcd_steps) m n proof :
 bound_proof m (N.succ m) proof ->
 worker (N.succ m) m n proof ≈ number (N.gcd m n).
Proof.
 intro typed. apply (arithmetic_erased_gcd_correct steps (N.succ m) m n proof);
 [apply N.lt_succ_diag_r|exact typed].
Qed.

Theorem arithmetic_erased_bit_entry operation (steps : arithmetic_erased_bit_steps operation) a b proof :
 bound_proof a (N.succ a) proof ->
 worker (N.succ a) a b proof ≈ number (bit_result operation a b).
Proof.
 intro typed. apply (arithmetic_erased_bit_correct operation steps (N.succ a) a b proof);
 [apply N.lt_succ_diag_r|exact typed].
Qed.
End MeasureWorkers.
