(* Distributed under the terms of the MIT license. *)
(** Dependent signatures for Nat-measure workers. The two state components
    are data; the bound is an opaque SProp argument. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatPredicates PCUICNatContinuations PCUICNatChoice PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICWeakeningTyp PCUICLiftSubst PCUICAnnotatedCumulTyping
 PCUICNatDependentArguments PCUICSigmaCalculus PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICTelescopeType PCUICClosedTyp PCUICCtxInst PCUICSubslet PCUICSubstCongr.

From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation PCUICInstConv.


Definition arithmetic_measure_context key : context :=
 [vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_measure_bound key bound :=
 arithmetic_predicate_call key bound (tRel 1) (tRel 2).
Definition arithmetic_measure_worker_context key bound : context :=
 vass arithmetic_proof_binder sSProp (arithmetic_measure_bound key bound) ::
 arithmetic_measure_context key.
Definition arithmetic_measure_worker_signature key bound :=
 it_mkProd_or_LetIn (arithmetic_measure_worker_context key bound)
  Sort.type1 (literal_nat_type key).
Definition arithmetic_measure_worker_application key bound function arguments :=
 mkApps function (app_spine (arithmetic_measure_worker_context key bound)
  Sort.type1 (literal_nat_type key) arguments).

Definition arithmetic_measure_bounded_context key bound input upper : context :=
 vass arithmetic_proof_binder sSProp (arithmetic_predicate_call key bound input upper) ::
 arithmetic_measure_context key.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp)
 (bound : term)
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key)).

Lemma arithmetic_measure_context_wf : wf_local Σ (arithmetic_measure_context key).
Proof.
 do 3 apply (arithmetic_context view found). exact localenv_nil.
Qed.

Lemma arithmetic_measure_variable Γ index :
 wf_local Σ Γ ->
 nth_error Γ index = Some (vass arithmetic_binder Sort.type1 (literal_nat_type key)) ->
 typing Σ Γ (tRel index) (literal_nat_type key).
Proof.
 intros local lookup.
 change (typing Σ Γ (tRel index)
  (lift0 (S index) (vass arithmetic_binder Sort.type1 (literal_nat_type key)).(decl_type))).
 exact (type_Rel Σ Γ index _ local lookup).
Qed.

Lemma arithmetic_measure_bound_sorted :
 typing Σ (arithmetic_measure_context key) (arithmetic_measure_bound key bound) (tSort sSProp).
Proof.
 unfold arithmetic_measure_bound.
 eapply (arithmetic_predicate_call_typing view found sprop_valid);
 [exact arithmetic_measure_context_wf| | |].
 - exact (arithmetic_predicate_closed_function wfΣ _ _ bound_typed arithmetic_measure_context_wf).
 - apply arithmetic_measure_variable;[exact arithmetic_measure_context_wf|reflexivity].
 - apply arithmetic_measure_variable;[exact arithmetic_measure_context_wf|reflexivity].
Qed.

Lemma arithmetic_measure_worker_context_wf :
 wf_local Σ (arithmetic_measure_worker_context key bound).
Proof. apply arithmetic_proof_context. exact arithmetic_measure_bound_sorted. Qed.

Lemma arithmetic_measure_worker_signature_sorted :
 typing Σ [] (arithmetic_measure_worker_signature key bound) (tSort Sort.type1).
Proof.
 pose proof arithmetic_measure_worker_context_wf as local.
 pose proof (literal_rule_type_typing _ key md view local found) as result.
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_measure_worker_context key bound)
  [] (literal_nat_type key) Sort.type1 local result) as sorted.
 change (typing Σ [] (arithmetic_measure_worker_signature key bound)
  (tSort (it_sort_of_prod (arithmetic_measure_worker_context key bound) Sort.type1))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_measure_worker_context key bound) Sort.type1 = Sort.type1).
 { unfold arithmetic_measure_worker_context,arithmetic_measure_context.
   rewrite !it_sort_of_prod_cons. cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   try rewrite !sort_of_product_idem;reflexivity. }
 now rewrite sorts in sorted.
Qed.

Lemma arithmetic_measure_predicate_substitution arguments a b :
 subst0 arguments (arithmetic_predicate_call key bound a b) =
 arithmetic_predicate_call key bound (subst0 arguments a) (subst0 arguments b).
Proof.
 assert (closed : closedn 0 bound) by exact (subject_closed bound_typed).
 assert (unchanged : subst0 arguments bound = bound).
 { rewrite subst0_inst. exact (inst_closed0 _ _ closed). }
 unfold arithmetic_predicate_call,arithmetic_apply,arithmetic_predicate_unary_type,literal_nat_type in *.
 cbn [subst0 subst List.map]. now rewrite unchanged.
Qed.

Lemma arithmetic_measure_prefix_arguments Γ fuel m n :
 wf_local Σ Γ -> typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ m (literal_nat_type key) -> typing Σ Γ n (literal_nat_type key) ->
 subslet Σ Γ [n;m;fuel] (arithmetic_measure_context key).
Proof.
 intros local tf tm tn.
 constructor;[constructor;[constructor;[constructor|exact tf]|exact tm]|exact tn].
Qed.

Lemma arithmetic_measure_arguments Γ fuel m n proof :
 wf_local Σ Γ -> typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ m (literal_nat_type key) -> typing Σ Γ n (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound m fuel) ->
 subslet Σ Γ [proof;n;m;fuel] (arithmetic_measure_worker_context key bound).
Proof.
 intros local tf tm tn tp.
 constructor;[exact (arithmetic_measure_prefix_arguments Γ fuel m n local tf tm tn)|].
 change (typing Σ Γ proof (subst0 [n;m;fuel] (arithmetic_predicate_call key bound (tRel 1) (tRel 2)))).
 rewrite arithmetic_measure_predicate_substitution.
 change (typing Σ Γ proof (arithmetic_predicate_call key bound (lift0 0 m) (lift0 0 fuel))).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_measure_application_typing Γ function arguments :
 wf_local Σ Γ -> typing Σ [] function (arithmetic_measure_worker_signature key bound) ->
 subslet Σ Γ (List.rev arguments) (arithmetic_measure_worker_context key bound) ->
 typing Σ Γ (arithmetic_measure_worker_application key bound function arguments) (literal_nat_type key).
Proof.
 intros local typed substituted.
 assert (walk : ctx_inst (typing Σ) Γ arguments (List.rev (arithmetic_measure_worker_context key bound))).
 { eapply (ctx_inst_of_smash (wfΣ := wfΣ)).
   - exact (wf_local_weaken (wfΣ := wfΣ) local arithmetic_measure_worker_context_wf).
   - pose proof (subslet_length substituted) as count. rewrite List.length_rev in count.
     change (List.length arguments = 4) in count |- *. exact count.
   - exact substituted. }
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local typed) as function_here.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local arithmetic_measure_worker_signature_sorted) as sorted.
 exact (type_app_spine_constant (wfΣ := wfΣ) (Γ := Γ)
  (Δ := arithmetic_measure_worker_context key bound) (args := arguments)
  (f := function) (X := literal_nat_type key) (s := Sort.type1) (U := tSort Sort.type1)
  walk function_here sorted).
Qed.

(** Certified data conversions transport the same bound proof. *)
Lemma arithmetic_measure_data_arguments Γ fuel fuel' m m' n n' proof :
 wf_local Σ Γ ->
 convSpec0 typing Σ Γ fuel fuel' (literal_nat_type key) ->
 convSpec0 typing Σ Γ m m' (literal_nat_type key) ->
 convSpec0 typing Σ Γ n n' (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound m fuel) ->
 conv_subslet (Σ := Σ) Γ [proof;n;m;fuel] [proof;n';m';fuel']
  (arithmetic_measure_worker_context key bound).
Proof.
 intros local cfuel cm cn typed.
 pose proof (conv_typing wfΣ _ _ _ _ cfuel) as [tf tf'].
 pose proof (conv_typing wfΣ _ _ _ _ cm) as [tm tm'].
 pose proof (conv_typing wfΣ _ _ _ _ cn) as [tn tn'].
 assert (prefix : conv_subslet (Σ := Σ) Γ [n;m;fuel] [n';m';fuel'] (arithmetic_measure_context key)).
 { apply conv_subslet_ass;[|exact tn|exact tn'|exact cn].
   apply conv_subslet_ass;[|exact tm|exact tm'|exact cm].
   apply conv_subslet_ass;[constructor|exact tf|exact tf'|exact cfuel]. }
 eapply (arithmetic_dependent_argument_sort wfΣ Γ (arithmetic_measure_context key)
  [n;m;fuel] [n';m';fuel'] arithmetic_proof_binder sSProp sSProp
  (arithmetic_measure_bound key bound) proof local arithmetic_measure_bound_sorted prefix).
 unfold arithmetic_measure_bound. rewrite arithmetic_measure_predicate_substitution.
 change (typing Σ Γ proof (arithmetic_predicate_call key bound (lift0 0 m) (lift0 0 fuel))).
 now rewrite !lift0_p.
Qed.

Lemma arithmetic_measure_open_application function :
 typing Σ [] function (arithmetic_measure_worker_signature key bound) ->
 typing Σ (arithmetic_measure_worker_context key bound)
  (arithmetic_measure_worker_application key bound function [tRel 3;tRel 2;tRel 1;tRel 0])
  (literal_nat_type key).
Proof.
 intros typed. pose proof arithmetic_measure_worker_context_wf as local.
 pose proof (ctx_inst_closed_self (wfΣ := wfΣ) (Γ := [])
  (Δ := arithmetic_measure_worker_context key bound) local localenv_nil) as walk.
 exact (type_app_spine_constant (wfΣ := wfΣ) (Γ := arithmetic_measure_worker_context key bound)
  (Δ := arithmetic_measure_worker_context key bound) (args := [tRel 3;tRel 2;tRel 1;tRel 0])
  (f := function) (X := literal_nat_type key) (s := Sort.type1) (U := tSort Sort.type1)
  walk (weaken_ctx (wfΣ := wfΣ) _ local typed)
  (weaken_ctx (wfΣ := wfΣ) _ local arithmetic_measure_worker_signature_sorted)).
Qed.


Lemma arithmetic_measure_bounded_context_wf input upper :
 typing Σ (arithmetic_measure_context key) input (literal_nat_type key) ->
 typing Σ (arithmetic_measure_context key) upper (literal_nat_type key) ->
 wf_local Σ (arithmetic_measure_bounded_context key bound input upper).
Proof.
 intros ti tu. apply arithmetic_proof_context.
 exact (arithmetic_predicate_call_typing view found sprop_valid _ _ _ _
  arithmetic_measure_context_wf
  (arithmetic_predicate_closed_function wfΣ _ _ bound_typed arithmetic_measure_context_wf) ti tu).
Qed.

Lemma arithmetic_measure_bounded_arguments Γ input upper fuel m n proof :
 wf_local Σ Γ -> typing Σ Γ fuel (literal_nat_type key) ->
 typing Σ Γ m (literal_nat_type key) -> typing Σ Γ n (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (subst0 [n;m;fuel] input) (subst0 [n;m;fuel] upper)) ->
 subslet Σ Γ [proof;n;m;fuel] (arithmetic_measure_bounded_context key bound input upper).
Proof.
 intros local tf tm tn typed.
 constructor;[exact (arithmetic_measure_prefix_arguments Γ fuel m n local tf tm tn)|].
 change (typing Σ Γ proof (subst0 [n;m;fuel] (arithmetic_predicate_call key bound input upper))).
 now rewrite arithmetic_measure_predicate_substitution.
Qed.

Lemma arithmetic_measure_bound_conversion Γ a a' b b' :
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

Lemma arithmetic_measure_bound_transport Γ a a' b b' proof :
 convSpec0 typing Σ Γ a a' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound a b) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound a' b').
Proof.
 intros first second typed.
 pose proof (arithmetic_measure_bound_conversion Γ a a' b b' first second) as codes.
 eapply type_Conv;[exact typed| |exact codes].
 exact (conv_typing wfΣ _ _ _ _ codes).2.
Qed.

End Typing.
