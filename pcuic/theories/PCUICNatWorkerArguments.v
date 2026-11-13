(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatWorkerSignature PCUICNatPredicates
 PCUICNatDependentArguments PCUICNatChoice PCUICAnnotatedCumulTyping
 PCUICSubslet PCUICSubstCongr PCUICLiftSubst PCUICUnivSubst.
Import ListNotations PCUICEnvironment.
Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp) (bound zero : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key)).

(** Fuel conversion retypes the same bound proof. No proof body is inspected
    and no numerical bound follows from inhabitation of its Source type. *)
Lemma arithmetic_worker_fuel_conversion Γ y hy fuel fuel' x hf :
 wf_local Σ Γ -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 convSpec0 typing Σ Γ fuel fuel' (literal_nat_type key) ->
 typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x fuel) ->
 conv_subslet (Σ := Σ) Γ [hf;x;fuel;hy;y] [hf;x;fuel';hy;y]
  (arithmetic_worker_signature_context key bound zero).
Proof.
 intros local ty thy converted tx thf.
 pose proof (conv_typing wfΣ _ _ _ _ converted) as [tf tf'].
 pose proof (arithmetic_worker_prefix_arguments wfΣ bound zero bound_typed zero_typed
   Γ y hy fuel x local ty thy tf tx) as prefix.
 destruct (subslet_ass_inv prefix) as [three xtyped].
 destruct (subslet_ass_inv three) as [two ftyped].
 pose proof (conv_subslet_refl two) as related.
 assert (three_related : conv_subslet (Σ := Σ) Γ [fuel;hy;y] [fuel';hy;y]
   (List.skipn 2 (arithmetic_worker_signature_context key bound zero))).
 { apply conv_subslet_ass;[exact related|exact tf|exact tf'|exact converted]. }
 assert (four : conv_subslet (Σ := Σ) Γ [x;fuel;hy;y] [x;fuel';hy;y]
   (List.skipn 1 (arithmetic_worker_signature_context key bound zero))).
 { apply conv_subslet_ass;[exact three_related|exact tx|exact tx|].
   apply conv_Refl;exact tx. }
 pose proof (arithmetic_worker_signature_context_wf wfΣ view found sprop_valid
   bound zero bound_typed zero_typed) as source.
 destruct (All_local_env_tip source).2 as [_ [s [sorted _]]].
 eapply (arithmetic_dependent_argument_sort wfΣ
   Γ (List.skipn 1 (arithmetic_worker_signature_context key bound zero))
   [x;fuel;hy;y] [x;fuel';hy;y] arithmetic_proof_binder sSProp s
   (arithmetic_worker_bound key bound) hf local sorted four).
 change (typing Σ Γ hf (subst0 [x;fuel;hy;y]
  (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))).
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed).
 change (typing Σ Γ hf (arithmetic_predicate_call key bound (lift0 0 x) (lift0 0 fuel))).
 now rewrite !lift0_p.
Qed.
End Arguments.
