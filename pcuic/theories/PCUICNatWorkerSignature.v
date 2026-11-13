(* Distributed under the terms of the MIT license. *)
(** Canonical dependent signatures for Lean's Nat division/remainder workers.
    Function names do not establish any equation. Opaque proof parameters
    remain ordinary arguments; only their proposition codes are checked. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatPredicates PCUICNatContinuations PCUICNatChoice PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICWeakeningTyp PCUICLiftSubst PCUICAnnotatedCumulTyping
 PCUICNatDependentArguments PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICTelescopeType PCUICClosedTyp PCUICCtxInst PCUICSubslet PCUICSubstCongr.

From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICInstConv.

Definition arithmetic_worker_positive key bound zero :=
 arithmetic_predicate_call key bound zero (tRel 0).
Definition arithmetic_worker_bound key bound :=
 arithmetic_predicate_call key bound (tRel 0) (tRel 1).
Definition arithmetic_worker_signature_context key bound zero : context :=
 [vass arithmetic_proof_binder sSProp (arithmetic_worker_bound key bound);
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_proof_binder sSProp (arithmetic_worker_positive key bound zero);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_worker_step_context key bound zero : context :=
 vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 1))) ::
 List.tl (arithmetic_worker_signature_context key bound zero).
Definition arithmetic_worker_signature key bound zero :=
 it_mkProd_or_LetIn (arithmetic_worker_signature_context key bound zero)
  Sort.type1 (literal_nat_type key).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp)
 (bound zero : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key)).

Lemma arithmetic_worker_nat_variable Γ index :
 wf_local Σ Γ ->
 nth_error Γ index = Some (vass arithmetic_binder Sort.type1 (literal_nat_type key)) ->
 typing Σ Γ (tRel index) (literal_nat_type key).
Proof.
 intros local lookup.
 change (typing Σ Γ (tRel index)
  (lift0 (S index) (vass arithmetic_binder Sort.type1 (literal_nat_type key)).(decl_type))).
 exact (type_Rel Σ Γ index _ local lookup).
Qed.

Lemma arithmetic_worker_positive_sorted Γ :
 wf_local Σ Γ ->
 typing Σ Γ (tRel 0) (literal_nat_type key) ->
 typing Σ Γ (arithmetic_worker_positive key bound zero) (tSort sSProp).
Proof.
 intros local variable. unfold arithmetic_worker_positive.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);[exact local| | |exact variable].
 - exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local).
 - exact (weaken_ctx (wfΣ := wfΣ) Γ local zero_typed).
Qed.

Lemma arithmetic_worker_bound_sorted Γ :
 wf_local Σ Γ ->
 typing Σ Γ (tRel 0) (literal_nat_type key) ->
 typing Σ Γ (tRel 1) (literal_nat_type key) ->
 typing Σ Γ (arithmetic_worker_bound key bound) (tSort sSProp).
Proof.
 intros local first second. unfold arithmetic_worker_bound.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);
 [exact local| |exact first|exact second].
 exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local).
Qed.

(** Retype an opaque recursive-bound proof after its data arguments convert;
    its body need never be reduced. This compares proposition codes only. *)
Lemma arithmetic_worker_predicate_conversion Γ a a' b b' :
 convSpec0 typing Σ Γ a a' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type key) ->
 convSpec0 typing Σ Γ (arithmetic_predicate_call key bound a b)
  (arithmetic_predicate_call key bound a' b') (tSort sSProp).
Proof.
 intros first second.
 pose proof (typing_wf_local (conv_typing wfΣ _ _ _ _ first).1) as local.
 pose proof (arithmetic_predicate_closed_function wfΣ _ _ bound_typed local) as function.
 unfold arithmetic_predicate_call.
 eapply (arithmetic_apply_congruence wfΣ view found);[ | |exact second].
 - exact (type_Sort Σ _ sSProp (arithmetic_context view found _ local) sprop_valid).
 - eapply (arithmetic_apply_congruence wfΣ view found);[ | |exact first].
   + exact (arithmetic_predicate_unary_sorted view found sprop_valid _
      (arithmetic_context view found _ local)).
   + now apply conv_Refl.
Qed.

Lemma arithmetic_worker_opaque_argument Γ a a' b b' proof :
 convSpec0 typing Σ Γ a a' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound a b) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound a' b').
Proof.
 intros first second typed.
 pose proof (arithmetic_worker_predicate_conversion Γ a a' b b' first second) as codes.
 eapply type_Conv;[exact typed| |exact codes].
 exact (conv_typing wfΣ _ _ _ _ codes).2.
Qed.

Lemma arithmetic_worker_signature_context_wf :
 wf_local Σ (arithmetic_worker_signature_context key bound zero).
Proof.
 pose proof (arithmetic_context view found [] localenv_nil) as first.
 pose proof (arithmetic_worker_nat_variable _ 0 first eq_refl) as first_variable.
 pose proof (arithmetic_worker_positive_sorted _ first first_variable) as positive.
 pose proof (arithmetic_proof_context _ _ positive) as proof_context.
 pose proof (arithmetic_context view found _ proof_context) as fuel_context.
 pose proof (arithmetic_context view found _ fuel_context) as input_context.
 pose proof (arithmetic_worker_nat_variable _ 0 input_context eq_refl) as input.
 pose proof (arithmetic_worker_nat_variable _ 1 input_context eq_refl) as fuel.
 exact (arithmetic_proof_context _ _ (arithmetic_worker_bound_sorted _ input_context input fuel)).
Qed.

Lemma arithmetic_worker_step_context_wf :
 wf_local Σ (arithmetic_worker_step_context key bound zero).
Proof.
 assert (prefix : wf_local Σ (List.tl (arithmetic_worker_signature_context key bound zero))).
 { pose proof arithmetic_worker_signature_context_wf as local.
   inversion local;assumption. }
 assert (input : typing Σ (List.tl (arithmetic_worker_signature_context key bound zero))
  (tRel 0) (literal_nat_type key)).
 { apply arithmetic_worker_nat_variable;[exact prefix|reflexivity]. }
 assert (counter : typing Σ (List.tl (arithmetic_worker_signature_context key bound zero))
  (tRel 1) (literal_nat_type key)).
 { apply arithmetic_worker_nat_variable;[exact prefix|reflexivity]. }
 unfold arithmetic_worker_step_context.
 apply arithmetic_proof_context.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);
 [exact prefix| |exact input|].
 - exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed prefix).
 - exact (literal_rule_next_typing wfΣ _ key md view (tRel 1) prefix found counter).
Qed.

Lemma arithmetic_worker_signature_sorted :
 typing Σ [] (arithmetic_worker_signature key bound zero) (tSort Sort.type1).
Proof.
 pose proof arithmetic_worker_signature_context_wf as local.
 assert (result : typing Σ (arithmetic_worker_signature_context key bound zero)
  (literal_nat_type key) (tSort Sort.type1)).
 { exact (literal_rule_type_typing _ key md view local found). }
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_worker_signature_context key bound zero)
  [] (literal_nat_type key) Sort.type1 local result) as sorted.
 change (typing Σ [] (arithmetic_worker_signature key bound zero)
  (tSort (it_sort_of_prod (arithmetic_worker_signature_context key bound zero) Sort.type1))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_worker_signature_context key bound zero) Sort.type1 = Sort.type1).
 { unfold arithmetic_worker_signature_context.
   rewrite !it_sort_of_prod_cons. cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   try rewrite !sort_of_product_idem;reflexivity. }
 now rewrite sorts in sorted.
Qed.

Definition arithmetic_worker_application f arguments :=
 mkApps f (app_spine (arithmetic_worker_signature_context key bound zero)
  Sort.type1 (literal_nat_type key) arguments).

Lemma arithmetic_worker_function_in_context Γ f :
 wf_local Σ Γ -> typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 typing Σ Γ f (arithmetic_worker_signature key bound zero).
Proof.
 intros local typed. exact (weaken_ctx (wfΣ := wfΣ) Γ local typed).
Qed.

Lemma arithmetic_worker_application_typing Γ f arguments :
 wf_local Σ Γ -> typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 ctx_inst (typing Σ) Γ arguments (List.rev (arithmetic_worker_signature_context key bound zero)) ->
 typing Σ Γ (arithmetic_worker_application f arguments) (literal_nat_type key).
Proof.
 intros local typed walk.
 pose proof (arithmetic_worker_function_in_context Γ f local typed) as function.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local arithmetic_worker_signature_sorted) as sorted.
 pose proof (type_app_spine_constant (wfΣ := wfΣ) (Γ := Γ)
  (Δ := arithmetic_worker_signature_context key bound zero) (args := arguments)
  (f := f) (X := literal_nat_type key) (s := Sort.type1) (U := tSort Sort.type1)) as apply_spine.
 exact (apply_spine walk function sorted).
Qed.

Lemma arithmetic_worker_predicate_substitution arguments a b :
 subst0 arguments (arithmetic_predicate_call key bound a b) =
 arithmetic_predicate_call key bound (subst0 arguments a) (subst0 arguments b).
Proof.
 assert (closed : closedn 0 bound) by exact (subject_closed bound_typed).
 assert (unchanged : subst0 arguments bound = bound).
 { rewrite subst0_inst. exact (inst_closed0 _ _ closed). }
 unfold arithmetic_predicate_call, arithmetic_apply, arithmetic_predicate_unary_type,
  literal_nat_type in *.
 cbn [subst0 subst List.map]. now rewrite unchanged.
Qed.

(** Independently typed proof arguments suffice; their bodies are never used
    to establish the numerical inequality in the worker induction. *)
Lemma arithmetic_worker_predicate_lifting n a b :
 lift0 n (arithmetic_predicate_call key bound a b) =
 arithmetic_predicate_call key bound (lift0 n a) (lift0 n b).
Proof.
 assert (closed : closedn 0 bound) by exact (subject_closed bound_typed).
 assert (unchanged : lift0 n bound = bound) by exact (lift_closed n 0 bound closed).
 unfold arithmetic_predicate_call, arithmetic_apply, arithmetic_predicate_unary_type,
  literal_nat_type in *.
 cbn [lift0 lift List.map]. now rewrite unchanged.
Qed.

Lemma arithmetic_worker_prefix_arguments Γ y hy fuel x :
 wf_local Σ Γ ->
 typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ x (literal_nat_type key) ->
 subslet Σ Γ [x;fuel;hy;y] (List.skipn 1 (arithmetic_worker_signature_context key bound zero)).
Proof.
 intros local ty thy tf tx.
 assert (zero_closed : closedn 0 zero) by exact (subject_closed zero_typed).
 assert (one : subslet Σ Γ [y] (List.skipn 4 (arithmetic_worker_signature_context key bound zero))).
 { constructor;[constructor|exact ty]. }
 assert (two : subslet Σ Γ [hy;y] (List.skipn 3 (arithmetic_worker_signature_context key bound zero))).
 { constructor;[exact one|].
   change (typing Σ Γ hy (subst0 [y] (arithmetic_predicate_call key bound zero (tRel 0)))).
   rewrite arithmetic_worker_predicate_substitution.
   assert (same : subst0 [y] zero = zero) by (rewrite subst0_inst;apply inst_closed0;exact zero_closed).
   rewrite same. change (typing Σ Γ hy (arithmetic_predicate_call key bound zero (lift0 0 y))).
   now rewrite lift0_p. }
 assert (three : subslet Σ Γ [fuel;hy;y] (List.skipn 2 (arithmetic_worker_signature_context key bound zero))).
 { constructor;[exact two|exact tf]. }
 assert (four : subslet Σ Γ [x;fuel;hy;y] (List.skipn 1 (arithmetic_worker_signature_context key bound zero))).
 { constructor;[exact three|exact tx]. }
 exact four.
Qed.

Lemma arithmetic_worker_arguments Γ y hy fuel x hf :
 wf_local Σ Γ ->
 typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x fuel) ->
 subslet Σ Γ [hf;x;fuel;hy;y] (arithmetic_worker_signature_context key bound zero).
Proof.
 intros local ty thy tf tx thf.
 pose proof (arithmetic_worker_prefix_arguments Γ y hy fuel x local ty thy tf tx) as four.
 constructor;[exact four|].
 change (typing Σ Γ hf (subst0 [x;fuel;hy;y] (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))).
 rewrite arithmetic_worker_predicate_substitution.
 change (typing Σ Γ hf (arithmetic_predicate_call key bound (lift0 0 x) (lift0 0 fuel))).
 now rewrite !lift0_p.
Qed.

(** Changing the dividend by a certified data conversion transports the
    dependent bound argument unchanged. Its proof body is never inspected. *)
Lemma arithmetic_worker_input_conversion Γ y hy fuel x x' hf :
 wf_local Σ Γ ->
 typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 convSpec0 typing Σ Γ x x' (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x fuel) ->
 conv_subslet (Σ := Σ) Γ [hf;x;fuel;hy;y] [hf;x';fuel;hy;y]
  (arithmetic_worker_signature_context key bound zero).
Proof.
 intros local ty thy tf converted thf.
 pose proof (conv_typing wfΣ _ _ _ _ converted) as [tx tx'].
 pose proof (arithmetic_worker_prefix_arguments Γ y hy fuel x local ty thy tf tx) as prefix.
 pose proof (subslet_ass_inv prefix) as [three _].
 pose proof (conv_subslet_refl three) as related.
 assert (four : conv_subslet (Σ := Σ) Γ [x;fuel;hy;y] [x';fuel;hy;y]
  (List.skipn 1 (arithmetic_worker_signature_context key bound zero))).
 { apply conv_subslet_ass;[exact related|exact tx|exact tx'|exact converted]. }
 pose proof arithmetic_worker_signature_context_wf as source.
 destruct (All_local_env_tip source).2 as [_ [s [sorted _]]].
 eapply (arithmetic_dependent_argument_sort wfΣ
  Γ (List.skipn 1 (arithmetic_worker_signature_context key bound zero))
  [x;fuel;hy;y] [x';fuel;hy;y] arithmetic_proof_binder sSProp s
  (arithmetic_worker_bound key bound) hf local sorted four).
 change (typing Σ Γ hf (subst0 [x;fuel;hy;y]
  (arithmetic_predicate_call key bound (tRel 0) (tRel 1)))).
 rewrite arithmetic_worker_predicate_substitution.
 change (typing Σ Γ hf (arithmetic_predicate_call key bound (lift0 0 x) (lift0 0 fuel))).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_worker_step_arguments Γ y hy fuel x hf :
 wf_local Σ Γ ->
 typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero y) ->
 typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 subslet Σ Γ [hf;x;fuel;hy;y] (arithmetic_worker_step_context key bound zero).
Proof.
 intros local ty thy tf tx thf.
 pose proof (arithmetic_worker_prefix_arguments Γ y hy fuel x local ty thy tf tx) as prefix.
 constructor;[exact prefix|].
 change (typing Σ Γ hf (subst0 [x;fuel;hy;y]
  (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 1))))).
 rewrite arithmetic_worker_predicate_substitution.
 change (typing Σ Γ hf (arithmetic_predicate_call key bound (lift0 0 x)
  (literal_nat_next key (lift0 0 fuel)))).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_worker_walk_of_substitution Γ arguments :
 wf_local Σ Γ ->
 subslet Σ Γ (List.rev arguments) (arithmetic_worker_signature_context key bound zero) ->
 ctx_inst (typing Σ) Γ arguments (List.rev (arithmetic_worker_signature_context key bound zero)).
Proof.
 intros local substituted.
 eapply (ctx_inst_of_smash (wfΣ := wfΣ)).
 - exact (wf_local_weaken (wfΣ := wfΣ) local arithmetic_worker_signature_context_wf).
 - pose proof (subslet_length substituted) as count.
   rewrite List.length_rev in count.
   change (List.length arguments = 5) in count |- *. exact count.
 - change (subslet Σ Γ (List.rev arguments) (arithmetic_worker_signature_context key bound zero)).
   exact substituted.
Qed.

Lemma arithmetic_worker_substituted_application Γ f arguments :
 wf_local Σ Γ -> typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 subslet Σ Γ (List.rev arguments) (arithmetic_worker_signature_context key bound zero) ->
 typing Σ Γ (arithmetic_worker_application f arguments) (literal_nat_type key).
Proof.
 intros local typed substituted. apply arithmetic_worker_application_typing;
 [exact local|exact typed|now apply arithmetic_worker_walk_of_substitution].
Qed.
Lemma arithmetic_worker_open_application f :
 typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 typing Σ (arithmetic_worker_signature_context key bound zero)
  (arithmetic_worker_application f (to_extended_list (arithmetic_worker_signature_context key bound zero)))
  (literal_nat_type key).
Proof.
 intros typed. apply arithmetic_worker_application_typing;
 [exact arithmetic_worker_signature_context_wf|exact typed|].
 pose proof (ctx_inst_closed_self (wfΣ := wfΣ) (Γ := [])
  (Δ := arithmetic_worker_signature_context key bound zero)
  arithmetic_worker_signature_context_wf localenv_nil) as walk.
 exact walk.
Qed.

Lemma arithmetic_worker_open_step_application f :
 typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 typing Σ (arithmetic_worker_step_context key bound zero)
  (arithmetic_worker_application f
    [tRel 4;tRel 3;literal_nat_next key (tRel 2);tRel 1;tRel 0])
  (literal_nat_type key).
Proof.
 intros typed. pose proof arithmetic_worker_step_context_wf as local.
 assert (y : typing Σ (arithmetic_worker_step_context key bound zero) (tRel 4) (literal_nat_type key))
  by (apply arithmetic_worker_nat_variable;[exact local|reflexivity]).
 assert (counter : typing Σ (arithmetic_worker_step_context key bound zero) (tRel 2) (literal_nat_type key))
  by (apply arithmetic_worker_nat_variable;[exact local|reflexivity]).
 assert (input : typing Σ (arithmetic_worker_step_context key bound zero) (tRel 1) (literal_nat_type key))
  by (apply arithmetic_worker_nat_variable;[exact local|reflexivity]).
 assert (positive : typing Σ (arithmetic_worker_step_context key bound zero) (tRel 3)
  (arithmetic_predicate_call key bound zero (tRel 4))).
 { pose proof (type_Rel Σ (arithmetic_worker_step_context key bound zero) 3
    (vass arithmetic_proof_binder sSProp (arithmetic_worker_positive key bound zero)) local eq_refl) as proof.
   change (typing Σ (arithmetic_worker_step_context key bound zero) (tRel 3)
    (lift0 4 (arithmetic_predicate_call key bound zero (tRel 0)))) in proof.
   rewrite arithmetic_worker_predicate_lifting in proof.
   assert (closed : closedn 0 zero) by exact (subject_closed zero_typed).
   rewrite (lift_closed 4 0 zero closed) in proof. exact proof. }
 assert (bounded : typing Σ (arithmetic_worker_step_context key bound zero) (tRel 0)
  (arithmetic_predicate_call key bound (tRel 1) (literal_nat_next key (tRel 2)))).
 { pose proof (type_Rel Σ (arithmetic_worker_step_context key bound zero) 0
    (vass arithmetic_proof_binder sSProp
      (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 1)))) local eq_refl) as proof.
   change (typing Σ (arithmetic_worker_step_context key bound zero) (tRel 0)
    (lift0 1 (arithmetic_predicate_call key bound (tRel 0) (literal_nat_next key (tRel 1))))) in proof.
   rewrite arithmetic_worker_predicate_lifting in proof. exact proof. }
 apply arithmetic_worker_substituted_application;[exact local|exact typed|].
 change (subslet Σ (arithmetic_worker_step_context key bound zero)
  [tRel 0;tRel 1;literal_nat_next key (tRel 2);tRel 3;tRel 4]
  (arithmetic_worker_signature_context key bound zero)).
 apply arithmetic_worker_arguments;[exact local|exact y|exact positive| |exact input|exact bounded].
 exact (literal_rule_next_typing wfΣ _ key md view (tRel 2) local found counter).
Qed.

End Typing.
