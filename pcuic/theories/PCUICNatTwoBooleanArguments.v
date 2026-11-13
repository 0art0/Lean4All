(* Distributed under the terms of the MIT license. *)
(** A Nat-valued frame with one Nat and two actual Boolean arguments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICNatBoolean PCUICNatBooleanArgument
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICAnnotatedSpine
 PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICClosedTyp PCUICLiftSubst PCUICSubslet PCUICInstConv PCUICCtxInst PCUICTelescopeType PCUICSubstCongr.

Definition arithmetic_nat_two_boolean_context key boolean :=
 [vass arithmetic_binder Sort.type1 (literal_nat_type boolean);
  vass arithmetic_binder Sort.type1 (literal_nat_type boolean);
  vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_nat_two_boolean_type key boolean :=
 it_mkProd_or_LetIn (arithmetic_nat_two_boolean_context key boolean) Sort.type1 (literal_nat_type key).
Definition arithmetic_nat_two_boolean_call key boolean function n b c :=
 mkApps function (app_spine (arithmetic_nat_two_boolean_context key boolean) Sort.type1 (literal_nat_type key) [n;b;c]).

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md boolean bmd}
 (view : literal_nat_rule_view key md) (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_nat_two_boolean_context_wf : wf_local Σ (arithmetic_nat_two_boolean_context key boolean).
Proof.
 pose proof (arithmetic_nat_boolean_context_wf view found bview bfound) as local.
 apply localenv_cons_abs;[exact local|].
 exact (arithmetic_boolean_argument_domain bview bfound _ local).
Qed.
Lemma arithmetic_nat_two_boolean_type_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_nat_two_boolean_type key boolean) (tSort Sort.type1).
Proof.
 intro local.
 pose proof (literal_rule_type_typing _ key md view arithmetic_nat_two_boolean_context_wf found) as result.
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_nat_two_boolean_context key boolean)
  [] (literal_nat_type key) Sort.type1 arithmetic_nat_two_boolean_context_wf result) as sorted.
 change (typing Σ [] (arithmetic_nat_two_boolean_type key boolean)
  (tSort (it_sort_of_prod (arithmetic_nat_two_boolean_context key boolean) Sort.type1))) in sorted.
 assert (sorts : it_sort_of_prod (arithmetic_nat_two_boolean_context key boolean) Sort.type1 = Sort.type1).
 { unfold arithmetic_nat_two_boolean_context. rewrite !it_sort_of_prod_cons.
   cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   now rewrite !sort_of_product_idem. }
 rewrite sorts in sorted. exact (weaken_ctx (wfΣ := wfΣ) Γ local sorted).
Qed.
Lemma arithmetic_nat_two_boolean_arguments Γ n b c : wf_local Σ Γ ->
 typing Σ Γ n (literal_nat_type key) -> typing Σ Γ b (literal_nat_type boolean) ->
 typing Σ Γ c (literal_nat_type boolean) ->
 subslet Σ Γ [c;b;n] (arithmetic_nat_two_boolean_context key boolean).
Proof.
 intros local tn tb tc. constructor;[|exact tc].
 constructor;[|exact tb]. constructor;[constructor|exact tn].
Qed.
Lemma arithmetic_nat_two_boolean_arguments_conversion Γ n n' b b' c c' : wf_local Σ Γ ->
 convSpec0 typing Σ Γ n n' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type boolean) ->
 convSpec0 typing Σ Γ c c' (literal_nat_type boolean) ->
 conv_subslet (Σ := Σ) Γ [c;b;n] [c';b';n'] (arithmetic_nat_two_boolean_context key boolean).
Proof.
 intros local numeric first second.
 apply conv_subslet_ass;[|exact (conv_typing wfΣ _ _ _ _ second).1|
  exact (conv_typing wfΣ _ _ _ _ second).2|exact second].
 apply conv_subslet_ass;[|exact (conv_typing wfΣ _ _ _ _ first).1|
  exact (conv_typing wfΣ _ _ _ _ first).2|exact first].
 apply conv_subslet_ass;[|exact (conv_typing wfΣ _ _ _ _ numeric).1|
  exact (conv_typing wfΣ _ _ _ _ numeric).2|exact numeric].
 apply conv_subslet_refl;constructor.
Qed.
Lemma arithmetic_nat_two_boolean_call_typing Γ function n b c : wf_local Σ Γ ->
 typing Σ [] function (arithmetic_nat_two_boolean_type key boolean) ->
 typing Σ Γ n (literal_nat_type key) -> typing Σ Γ b (literal_nat_type boolean) -> typing Σ Γ c (literal_nat_type boolean) ->
 typing Σ Γ (arithmetic_nat_two_boolean_call key boolean function n b c) (literal_nat_type key).
Proof.
 intros local typed tn tb tc. unfold arithmetic_nat_two_boolean_call.
 assert (walk : ctx_inst (typing Σ) Γ [n;b;c] (List.rev (arithmetic_nat_two_boolean_context key boolean))).
 { eapply (ctx_inst_of_smash (wfΣ := wfΣ));
   [exact (wf_local_weaken (wfΣ := wfΣ) local arithmetic_nat_two_boolean_context_wf)|reflexivity|].
   exact (arithmetic_nat_two_boolean_arguments Γ n b c local tn tb tc). }
 exact (type_app_spine_constant (wfΣ := wfΣ) (Γ := Γ)
  (Δ := arithmetic_nat_two_boolean_context key boolean) (args := [n;b;c])
  (f := function) (X := literal_nat_type key) (s := Sort.type1) (U := tSort Sort.type1)
  walk (weaken_ctx (wfΣ := wfΣ) Γ local typed) (arithmetic_nat_two_boolean_type_sorted Γ local)).
Qed.
Lemma arithmetic_nat_two_boolean_open_call function :
 typing Σ [] function (arithmetic_nat_two_boolean_type key boolean) ->
 typing Σ (arithmetic_nat_two_boolean_context key boolean)
  (arithmetic_nat_two_boolean_call key boolean function (tRel 2) (tRel 1) (tRel 0)) (literal_nat_type key).
Proof.
 intro typed. apply arithmetic_nat_two_boolean_call_typing;[exact arithmetic_nat_two_boolean_context_wf|exact typed| | |].
 - exact (type_Rel Σ _ 2 (vass arithmetic_binder Sort.type1 (literal_nat_type key))
   arithmetic_nat_two_boolean_context_wf eq_refl).
 - exact (type_Rel Σ _ 1 (vass arithmetic_binder Sort.type1 (literal_nat_type boolean))
   arithmetic_nat_two_boolean_context_wf eq_refl).
 - exact (type_Rel Σ _ 0 (vass arithmetic_binder Sort.type1 (literal_nat_type boolean))
   arithmetic_nat_two_boolean_context_wf eq_refl).
Qed.
End Typing.
