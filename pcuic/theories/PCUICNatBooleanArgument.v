(* Distributed under the terms of the MIT license. *)
(** A Nat-valued frame with one Nat and one actual Boolean argument. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICNatBoolean
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedSpine
 PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICClosedTyp PCUICLiftSubst PCUICSubslet PCUICInstConv PCUICCtxInst PCUICTelescopeType PCUICSubstCongr.

Definition arithmetic_nat_boolean_context key boolean :=
 [vass arithmetic_binder Sort.type1 (literal_nat_type boolean);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_nat_boolean_type key boolean :=
 it_mkProd_or_LetIn (arithmetic_nat_boolean_context key boolean) Sort.type1 (literal_nat_type key).
Definition arithmetic_nat_boolean_call key boolean function n b :=
 mkApps function (app_spine (arithmetic_nat_boolean_context key boolean) Sort.type1 (literal_nat_type key) [n;b]).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md boolean bmd}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_boolean_argument_domain Γ : wf_local Σ Γ ->
 lift_typing typing Σ Γ (j_vass_s arithmetic_binder (literal_nat_type boolean) Sort.type1).
Proof.
 intro local. split;[exact tt|]. exists Sort.type1;split.
 - exact (arithmetic_boolean_type_typing bview bfound Γ local).
 - constructor;split;reflexivity.
Qed.
Lemma arithmetic_nat_boolean_context_wf : wf_local Σ (arithmetic_nat_boolean_context key boolean).
Proof.
 apply localenv_cons_abs;[exact (arithmetic_context view found [] localenv_nil)|].
 exact (arithmetic_boolean_argument_domain _ (arithmetic_context view found [] localenv_nil)).
Qed.
Lemma arithmetic_nat_boolean_type_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_nat_boolean_type key boolean) (tSort Sort.type1).
Proof.
 intro local.
 pose proof (literal_rule_type_typing _ key md view arithmetic_nat_boolean_context_wf found) as result.
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_nat_boolean_context key boolean)
  [] (literal_nat_type key) Sort.type1 arithmetic_nat_boolean_context_wf result) as sorted.
 change (typing Σ [] (arithmetic_nat_boolean_type key boolean)
  (tSort (it_sort_of_prod (arithmetic_nat_boolean_context key boolean) Sort.type1))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_nat_boolean_context key boolean) Sort.type1 = Sort.type1).
 { unfold arithmetic_nat_boolean_context. rewrite !it_sort_of_prod_cons.
   cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   now rewrite !sort_of_product_idem. }
 rewrite sorts in sorted. exact (weaken_ctx (wfΣ := wfΣ) Γ local sorted).
Qed.
Lemma arithmetic_nat_boolean_arguments Γ n b : wf_local Σ Γ ->
 typing Σ Γ n (literal_nat_type key) -> typing Σ Γ b (literal_nat_type boolean) ->
 subslet Σ Γ [b;n] (arithmetic_nat_boolean_context key boolean).
Proof.
 intros local tn tb. constructor;[|exact tb].
 constructor;[constructor|exact tn].
Qed.
Lemma arithmetic_nat_boolean_arguments_conversion Γ n b b' : wf_local Σ Γ ->
 typing Σ Γ n (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type boolean) ->
 conv_subslet (Σ := Σ) Γ [b;n] [b';n] (arithmetic_nat_boolean_context key boolean).
Proof.
 intros local tn converted.
 apply conv_subslet_ass;[|exact (conv_typing wfΣ _ _ _ _ converted).1|
  exact (conv_typing wfΣ _ _ _ _ converted).2|exact converted].
 apply conv_subslet_refl. constructor;[constructor|exact tn].
Qed.
Lemma arithmetic_nat_boolean_call_typing Γ function n b : wf_local Σ Γ ->
 typing Σ [] function (arithmetic_nat_boolean_type key boolean) ->
 typing Σ Γ n (literal_nat_type key) -> typing Σ Γ b (literal_nat_type boolean) ->
 typing Σ Γ (arithmetic_nat_boolean_call key boolean function n b) (literal_nat_type key).
Proof.
 intros local typed tn tb. unfold arithmetic_nat_boolean_call.
 assert (walk : ctx_inst (typing Σ) Γ [n;b] (List.rev (arithmetic_nat_boolean_context key boolean))).
 { eapply (ctx_inst_of_smash (wfΣ := wfΣ));
   [exact (wf_local_weaken (wfΣ := wfΣ) local arithmetic_nat_boolean_context_wf)|reflexivity|].
   exact (arithmetic_nat_boolean_arguments Γ n b local tn tb). }
 exact (type_app_spine_constant (wfΣ := wfΣ) (Γ := Γ)
  (Δ := arithmetic_nat_boolean_context key boolean) (args := [n;b])
  (f := function) (X := literal_nat_type key) (s := Sort.type1) (U := tSort Sort.type1)
  walk (weaken_ctx (wfΣ := wfΣ) Γ local typed) (arithmetic_nat_boolean_type_sorted Γ local)).
Qed.
Lemma arithmetic_nat_boolean_open_call function :
 typing Σ [] function (arithmetic_nat_boolean_type key boolean) ->
 typing Σ (arithmetic_nat_boolean_context key boolean)
  (arithmetic_nat_boolean_call key boolean function (tRel 1) (tRel 0)) (literal_nat_type key).
Proof.
 intro typed. apply arithmetic_nat_boolean_call_typing;[exact arithmetic_nat_boolean_context_wf|exact typed| |].
 - exact (type_Rel Σ _ 1 (vass arithmetic_binder Sort.type1 (literal_nat_type key))
   arithmetic_nat_boolean_context_wf eq_refl).
 - exact (type_Rel Σ _ 0 (vass arithmetic_binder Sort.type1 (literal_nat_type boolean))
   arithmetic_nat_boolean_context_wf eq_refl).
Qed.
End Typing.
