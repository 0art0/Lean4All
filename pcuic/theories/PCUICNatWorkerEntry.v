(* Distributed under the terms of the MIT license. *)
(** Initial worker bounds are actual typed opaque proof maps. Their bodies are
    not evaluated and their existence does not imply a numerical inequality. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic PCUICNatPredicates
 PCUICNatWorkerSignature PCUICNatContinuations PCUICWeakeningTyp PCUICLiftSubst PCUICSubslet.
Local Open Scope type_scope.
Definition arithmetic_worker_initial_type key bound :=
 tProd arithmetic_binder Sort.type1 sSProp (literal_nat_type key)
  (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 0))).
Definition arithmetic_worker_initial_apply key bound mapper x :=
 tApp arithmetic_binder Sort.type1 sSProp (literal_nat_type key)
  (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 0))) mapper x.
Section Entry.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp) (bound : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key)).
Lemma arithmetic_worker_initial_domain Γ : wf_local Σ Γ ->
 typing Σ (Γ ,, vass arithmetic_binder Sort.type1 (literal_nat_type key))
  (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 0))) (tSort sSProp).
Proof.
 intros local.
 pose proof (arithmetic_context view found Γ local) as extended.
 assert (variable : typing Σ (Γ ,, vass arithmetic_binder Sort.type1 (literal_nat_type key))
   (tRel 0) (literal_nat_type key)).
 { pose proof (type_Rel Σ _ 0 (vass arithmetic_binder Sort.type1 (literal_nat_type key))
    extended eq_refl) as typed.
   exact typed. }
 pose proof (literal_rule_next_typing wfΣ _ key md view (tRel 0) extended found variable) as successor.
 pose proof (weaken_ctx (wfΣ := wfΣ) _ extended bound_typed) as function.
 exact (arithmetic_predicate_call_typing view found sprop_valid _ bound _ _
   extended function variable successor).
Qed.
Lemma arithmetic_worker_initial_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_worker_initial_type key bound) (tSort sSProp).
Proof.
 intros local. unfold arithmetic_worker_initial_type.
 apply type_Prod;[exact (arithmetic_domain view found Γ local)|].
 exact (arithmetic_worker_initial_domain Γ local).
Qed.
Lemma arithmetic_worker_initial_application Γ mapper x :
 wf_local Σ Γ -> typing Σ [] mapper (arithmetic_worker_initial_type key bound) ->
 typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ (arithmetic_worker_initial_apply key bound mapper x)
  (arithmetic_predicate_call key bound x (literal_nat_next key x)).
Proof.
 intros local typed tx.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as function.
 pose proof (type_App Σ Γ mapper arithmetic_binder (literal_nat_type key)
   (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 0)))
   Sort.type1 sSProp x (arithmetic_domain view found Γ local)
   (arithmetic_worker_initial_domain Γ local) function tx) as applied.
 change (typing Σ Γ (arithmetic_worker_initial_apply key bound mapper x)
   (subst0 [x] (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 0))))) in applied.
 rewrite (arithmetic_worker_predicate_substitution wfΣ bound bound_typed) in applied.
 change (typing Σ Γ (arithmetic_worker_initial_apply key bound mapper x)
   (arithmetic_predicate_call key bound (lift0 0 x) (literal_nat_next key (lift0 0 x)))) in applied.
 now rewrite !lift0_p in applied.
Qed.
End Entry.
