(* Distributed under the terms of the MIT license. *)
(** Numerical correctness is derived from one accepted registration. The
    division and remainder step contracts are proved here, not accepted
    from the caller.
    All Source proof arguments remain opaque. *)
From Stdlib Require Import NArith List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates PCUICNatWorkerSignature
 PCUICNatWorkerArguments PCUICNatWorkerEntry PCUICNatFuelArithmetic PCUICAnnotatedCumulTyping
 PCUICSubslet PCUICSubstCongr PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerRegistration TemplateNatWorkerDependencies
 TemplateNatWorkerFunction TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateNatWorkerRemainder.
Local Open Scope type_scope.
Section Numerical.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (r : arithmetic_worker_registration_input)
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 (quotient : r.(registration_quotient) = true)
 (Γ : context) (local : wf_local Σ Γ) (divisor : N) (hy : term).
Let dependencies := registered_dependencies _ _ _ _ certificate.
Let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies.
Let bound := checked_worker_bound_function Σ key _ _ descriptor.
Let worker := checked_worker_function Σ key _ _ descriptor.
Let number n := tNat (mkInd key 0) (NatLit.of_N n).
Let zero := number 0.
Let bound_typed := checked_worker_bound_typing Σ key _ _ descriptor.
Let worker_typed := checked_worker_function_typing Σ key _ _ descriptor.
Let sprop_valid := checked_worker_sprop_valid Σ key _ _ descriptor.
Context (positive_argument : typing Σ Γ hy (arithmetic_predicate_call key bound zero (number divisor))).
Definition registered_worker_value fuel x proof :=
 Ast.mkApps (trans worker) [trans (number divisor);trans hy;trans (number fuel);trans (number x);proof].
Definition registered_worker_bound x fuel raw_proof : Prop :=
 ∥ ∑ proof, typing Σ Γ proof (arithmetic_predicate_call key bound (number x) (number fuel)) *
  (trans proof = raw_proof) ∥.

Lemma arithmetic_registered_worker_steps :
 arithmetic_erased_division_steps (Σ := Σ) (Γ := Γ) (key := key)
  registered_worker_bound registered_worker_value divisor.
Proof.
 intros fuel x raw_proof positive bounded [[proof [typed erased]]]. subst raw_proof.
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (converted : convSpec0 typing Σ Γ (number (N.succ fuel))
   (literal_nat_next key (number fuel)) (literal_nat_type key)).
 { apply conv_Sym;exact (fuel_successor_conversion wfΣ local view found fuel). }
 pose proof (arithmetic_worker_fuel_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ (number divisor) hy (number (N.succ fuel)) (literal_nat_next key (number fuel)) (number x) proof
   local td positive_argument converted tx typed) as related.
 destruct (subslet_ass_inv (conv_subslet_right related)) as [tail proof_at_step].
 change (typing Σ Γ proof (subst0 [number x;literal_nat_next key (number fuel);hy;number divisor]
   (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))) in proof_at_step.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in proof_at_step.
 change (typing Σ Γ proof (arithmetic_predicate_call key bound
   (lift0 0 (number x)) (lift0 0 (literal_nat_next key (number fuel))))) in proof_at_step.
 rewrite !lift0_p in proof_at_step.
 pose proof (arithmetic_worker_call_arguments_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker _ _ local worker_typed related) as fuel_equation.
 rewrite !(arithmetic_worker_dependencies_raw_call wfΣ dependencies) in fuel_equation.
 destruct (N.leb divisor x) eqn:ordered.
 - destruct (arithmetic_worker_registered_division_positive_step wfΣ hInj hHeads hNorm hComparison
    view found bview bfound r certificate Γ (NatLit.of_N x) (NatLit.of_N divisor) (NatLit.of_N fuel) hy proof
    quotient ordered local positive_argument proof_at_step)
    as [[argument [[argument_typed recursive_typed] step]]].
   rewrite (arithmetic_worker_registered_lhs wfΣ r certificate) in step.
   eexists;split.
   + apply sq;eexists;split;[exact recursive_typed|reflexivity].
   + eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
     [exact fuel_equation|exact step].
 - pose proof (arithmetic_worker_registered_stopping_step wfΣ hInj hHeads hNorm hComparison
    view found bview bfound r certificate Γ (NatLit.of_N x) (NatLit.of_N divisor) (NatLit.of_N fuel) hy proof
    ordered local positive_argument proof_at_step) as step.
   rewrite (arithmetic_worker_registered_lhs wfΣ r certificate),quotient in step.
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
    [exact fuel_equation|exact step].
Qed.

Theorem arithmetic_registered_division_worker_correct fuel x proof :
 (0 < divisor)%N -> (x < fuel)%N -> registered_worker_bound x fuel proof ->
 arithmetic_worker_conversion Σ Γ key (registered_worker_value fuel x proof)
  (Ast.tNat (mkInd key 0) (NatLit.of_N (N.div x divisor))).
Proof.
 intros positive bounded typed.
 eapply (arithmetic_erased_division_correct wfΣ hInj hHeads hNorm hComparison view found local);
  [exact arithmetic_registered_worker_steps|exact positive|exact bounded|exact typed].
Qed.
(** The compact result is a conversion of the fully typed actual worker
    application, not just an equation between raw syntax witnesses. *)
Theorem arithmetic_registered_division_call_correct fuel x proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number x) (number fuel)) ->
 (0 < divisor)%N -> (x < fuel)%N ->
 ∥ convSpec0 typing Σ Γ
   (arithmetic_worker_application (key := key) bound zero worker
    [number divisor;hy;number fuel;number x;proof])
   (number (N.div x divisor)) (literal_nat_type key) ∥.
Proof.
 intros typed positive bounded.
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tf : typing Σ Γ (number fuel) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 pose proof (arithmetic_worker_arguments wfΣ bound zero bound_typed zero_typed Γ
   (number divisor) hy (number fuel) (number x) proof
   local td positive_argument tf tx typed) as arguments.
 pose proof (arithmetic_worker_substituted_application wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker [number divisor;hy;number fuel;number x;proof] local worker_typed arguments) as application_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison view found local).
 - exact application_typed.
 - apply arithmetic_worker_application_erasure.
 - apply arithmetic_registered_division_worker_correct;[exact positive|exact bounded|].
   apply sq;exists proof;split;[exact typed|reflexivity].
Qed.

(** The checked initial map constructs the opaque bound argument; the
    numerical initial bound is derived from successor, never from that proof. *)
Theorem arithmetic_registered_division_initial_worker initial_map x :
 typing Σ [] initial_map (arithmetic_worker_initial_type key bound) ->
 (0 < divisor)%N ->
 let initial := arithmetic_worker_initial_apply key bound initial_map (number x) in
 ∥ convSpec0 typing Σ Γ
   (arithmetic_worker_application (key := key) bound zero worker
    [number divisor;hy;literal_nat_next key (number x);number x;initial])
   (number (N.div x divisor)) (literal_nat_type key) ∥.
Proof.
 intros initial_typed positive;cbn zeta.
 set (initial := arithmetic_worker_initial_apply key bound initial_map (number x)).
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 pose proof (literal_rule_next_typing wfΣ Γ key md view (number x) local found tx) as tf.
 pose proof (arithmetic_worker_initial_application wfΣ view found sprop_valid bound bound_typed
   Γ initial_map (number x) local initial_typed tx) as initial_typing.
 pose proof (arithmetic_worker_fuel_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ (number divisor) hy (literal_nat_next key (number x)) (number (N.succ x)) (number x) initial
   local td positive_argument (fuel_successor_conversion wfΣ local view found x) tx initial_typing) as related.
 pose proof (arithmetic_worker_call_arguments_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker _ _ local worker_typed related) as converted.
 rewrite !(arithmetic_worker_dependencies_raw_call wfΣ dependencies) in converted.
 pose proof (subslet_ass_inv (conv_subslet_right related)).2 as initial_at_native.
 change (typing Σ Γ initial (subst0 [number x;number (N.succ x);hy;number divisor]
   (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))) in initial_at_native.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in initial_at_native.
 change (typing Σ Γ initial (arithmetic_predicate_call key bound
   (lift0 0 (number x)) (lift0 0 (number (N.succ x))))) in initial_at_native.
 rewrite !lift0_p in initial_at_native.
 pose proof (arithmetic_worker_arguments wfΣ bound zero bound_typed zero_typed Γ
   (number divisor) hy (literal_nat_next key (number x)) (number x) initial
   local td positive_argument tf tx initial_typing) as arguments.
 pose proof (arithmetic_worker_substituted_application wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker [number divisor;hy;literal_nat_next key (number x);number x;initial]
   local worker_typed arguments) as application_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison view found local).
 - exact application_typed.
 - apply arithmetic_worker_application_erasure.
 - eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact converted|].
   apply arithmetic_registered_division_worker_correct;[exact positive|lia|].
   apply sq;exists initial;split;[exact initial_at_native|reflexivity].
Qed.

End Numerical.

Section RemainderNumerical.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (r : arithmetic_worker_registration_input)
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 (quotient : r.(registration_quotient) = false)
 (Γ : context) (local : wf_local Σ Γ) (divisor : N) (hy : term).
Let dependencies := registered_dependencies _ _ _ _ certificate.
Let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies.
Let bound := checked_worker_bound_function Σ key _ _ descriptor.
Let worker := checked_worker_function Σ key _ _ descriptor.
Let number n := tNat (mkInd key 0) (NatLit.of_N n).
Let zero := number 0.
Let bound_typed := checked_worker_bound_typing Σ key _ _ descriptor.
Let worker_typed := checked_worker_function_typing Σ key _ _ descriptor.
Let sprop_valid := checked_worker_sprop_valid Σ key _ _ descriptor.
Context (positive_argument : typing Σ Γ hy (arithmetic_predicate_call key bound zero (number divisor))).
Definition registered_remainder_value fuel x proof :=
 Ast.mkApps (trans worker) [trans (number divisor);trans hy;trans (number fuel);trans (number x);proof].
Definition registered_remainder_bound x fuel raw_proof : Prop :=
 ∥ ∑ proof, typing Σ Γ proof (arithmetic_predicate_call key bound (number x) (number fuel)) *
  (trans proof = raw_proof) ∥.

Lemma arithmetic_registered_remainder_steps :
 arithmetic_erased_remainder_steps (Σ := Σ) (Γ := Γ) (key := key)
  registered_remainder_bound registered_remainder_value divisor.
Proof.
 intros fuel x raw_proof positive bounded [[proof [typed erased]]]. subst raw_proof.
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
  by exact (type_Nat Σ Γ key _ md view local found).
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (converted : convSpec0 typing Σ Γ (number (N.succ fuel))
   (literal_nat_next key (number fuel)) (literal_nat_type key)).
 { apply conv_Sym;exact (fuel_successor_conversion wfΣ local view found fuel). }
 pose proof (arithmetic_worker_fuel_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ (number divisor) hy (number (N.succ fuel)) (literal_nat_next key (number fuel)) (number x) proof
   local td positive_argument converted tx typed) as related.
 destruct (subslet_ass_inv (conv_subslet_right related)) as [tail proof_at_step].
 change (typing Σ Γ proof (subst0 [number x;literal_nat_next key (number fuel);hy;number divisor]
   (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))) in proof_at_step.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in proof_at_step.
 change (typing Σ Γ proof (arithmetic_predicate_call key bound
   (lift0 0 (number x)) (lift0 0 (literal_nat_next key (number fuel))))) in proof_at_step.
 rewrite !lift0_p in proof_at_step.
 pose proof (arithmetic_worker_call_arguments_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker _ _ local worker_typed related) as fuel_equation.
 rewrite !(arithmetic_worker_dependencies_raw_call wfΣ dependencies) in fuel_equation.
 destruct (N.leb divisor x) eqn:ordered.
 - destruct (arithmetic_worker_registered_remainder_positive_step wfΣ hInj hHeads hNorm hComparison
    view found bview bfound r certificate Γ (NatLit.of_N x) (NatLit.of_N divisor) (NatLit.of_N fuel) hy proof
    quotient ordered local positive_argument proof_at_step)
    as [[argument [[argument_typed recursive_typed] step]]].
   rewrite (arithmetic_worker_registered_lhs wfΣ r certificate) in step.
   eexists;split.
   + apply sq;eexists;split;[exact recursive_typed|reflexivity].
   + eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
     [exact fuel_equation|exact step].
 - pose proof (arithmetic_worker_registered_stopping_step wfΣ hInj hHeads hNorm hComparison
    view found bview bfound r certificate Γ (NatLit.of_N x) (NatLit.of_N divisor) (NatLit.of_N fuel) hy proof
    ordered local positive_argument proof_at_step) as step.
   rewrite (arithmetic_worker_registered_lhs wfΣ r certificate),quotient in step.
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
    [exact fuel_equation|exact step].
Qed.

Theorem arithmetic_registered_remainder_worker_correct fuel x proof :
 (0 < divisor)%N -> (x < fuel)%N -> registered_remainder_bound x fuel proof ->
 arithmetic_worker_conversion Σ Γ key (registered_remainder_value fuel x proof)
  (Ast.tNat (mkInd key 0) (NatLit.of_N (N.modulo x divisor))).
Proof.
 intros positive bounded typed.
 eapply (arithmetic_erased_remainder_correct wfΣ hInj hHeads hNorm hComparison);
  [exact arithmetic_registered_remainder_steps|exact positive|exact bounded|exact typed].
Qed.
(** The compact result is a conversion of the fully typed actual worker
    application, not just an equation between raw syntax witnesses. *)
Theorem arithmetic_registered_remainder_call_correct fuel x proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number x) (number fuel)) ->
 (0 < divisor)%N -> (x < fuel)%N ->
 ∥ convSpec0 typing Σ Γ
   (arithmetic_worker_application (key := key) bound zero worker
    [number divisor;hy;number fuel;number x;proof])
   (number (N.modulo x divisor)) (literal_nat_type key) ∥.
Proof.
 intros typed positive bounded.
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tf : typing Σ Γ (number fuel) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 pose proof (arithmetic_worker_arguments wfΣ bound zero bound_typed zero_typed Γ
   (number divisor) hy (number fuel) (number x) proof
   local td positive_argument tf tx typed) as arguments.
 pose proof (arithmetic_worker_substituted_application wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker [number divisor;hy;number fuel;number x;proof] local worker_typed arguments) as application_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison view found local).
 - exact application_typed.
 - apply arithmetic_worker_application_erasure.
 - apply arithmetic_registered_remainder_worker_correct;[exact positive|exact bounded|].
   apply sq;exists proof;split;[exact typed|reflexivity].
Qed.

(** The checked initial map constructs the opaque bound argument; the
    numerical initial bound is derived from successor, never from that proof. *)
Theorem arithmetic_registered_remainder_initial_worker initial_map x :
 typing Σ [] initial_map (arithmetic_worker_initial_type key bound) ->
 (0 < divisor)%N ->
 let initial := arithmetic_worker_initial_apply key bound initial_map (number x) in
 ∥ convSpec0 typing Σ Γ
   (arithmetic_worker_application (key := key) bound zero worker
    [number divisor;hy;literal_nat_next key (number x);number x;initial])
   (number (N.modulo x divisor)) (literal_nat_type key) ∥.
Proof.
 intros initial_typed positive;cbn zeta.
 set (initial := arithmetic_worker_initial_apply key bound initial_map (number x)).
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ Γ (number divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (tx : typing Σ Γ (number x) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 pose proof (literal_rule_next_typing wfΣ Γ key md view (number x) local found tx) as tf.
 pose proof (arithmetic_worker_initial_application wfΣ view found sprop_valid bound bound_typed
   Γ initial_map (number x) local initial_typed tx) as initial_typing.
 pose proof (arithmetic_worker_fuel_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ (number divisor) hy (literal_nat_next key (number x)) (number (N.succ x)) (number x) initial
   local td positive_argument (fuel_successor_conversion wfΣ local view found x) tx initial_typing) as related.
 pose proof (arithmetic_worker_call_arguments_conversion wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker _ _ local worker_typed related) as converted.
 rewrite !(arithmetic_worker_dependencies_raw_call wfΣ dependencies) in converted.
 pose proof (subslet_ass_inv (conv_subslet_right related)).2 as initial_at_native.
 change (typing Σ Γ initial (subst0 [number x;number (N.succ x);hy;number divisor]
   (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))) in initial_at_native.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in initial_at_native.
 change (typing Σ Γ initial (arithmetic_predicate_call key bound
   (lift0 0 (number x)) (lift0 0 (number (N.succ x))))) in initial_at_native.
 rewrite !lift0_p in initial_at_native.
 pose proof (arithmetic_worker_arguments wfΣ bound zero bound_typed zero_typed Γ
   (number divisor) hy (literal_nat_next key (number x)) (number x) initial
   local td positive_argument tf tx initial_typing) as arguments.
 pose proof (arithmetic_worker_substituted_application wfΣ view found sprop_valid bound zero bound_typed zero_typed
   Γ worker [number divisor;hy;literal_nat_next key (number x);number x;initial]
   local worker_typed arguments) as application_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison view found local).
 - exact application_typed.
 - apply arithmetic_worker_application_erasure.
 - eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact converted|].
   apply arithmetic_registered_remainder_worker_correct;[exact positive|lia|].
   apply sq;exists initial;split;[exact initial_at_native|reflexivity].
Qed.

End RemainderNumerical.
