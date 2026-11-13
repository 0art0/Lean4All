(* Distributed under the terms of the MIT license. *)
(** Dependent handler substitution for finite open choice certificates. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatChoice PCUICNatContinuations PCUICNatLiteralSyntax PCUICNatLiteralShape
 PCUICNatLiteralTyping PCUICWeakeningTyp PCUICTelescopeType PCUICLiftSubst PCUICInstDef PCUICInstConv PCUICSigmaCalculus.

Definition arithmetic_choice_context key P Q :=
 [vass arithmetic_binder Sort.type1 (arithmetic_continuation_type key (lift0 1 Q));
  vass arithmetic_binder Sort.type1 (arithmetic_continuation_type key P)] ++ arithmetic_two_context key.
Definition arithmetic_choice_subst a b yes no n :=
 match n with 0 => no | 1 => yes | 2 => b | 3 => a | S (S (S (S n))) => tRel n end.
Lemma arithmetic_choice_skip a b yes no :
 (↑^2 ∘s arithmetic_choice_subst a b yes no) ≐1 arithmetic_two_subst a b.
Proof. intros [|[|n]]; reflexivity. Qed.
Lemma arithmetic_choice_lift_two a b yes no P :
 (lift0 2 P).[arithmetic_choice_subst a b yes no] = P.[arithmetic_two_subst a b].
Proof. sigma. apply inst_ext; intros [|[|n]]; reflexivity. Qed.

Section Substitution.
Context {cf : checker_flags} {gc : GuardChecker}
 {Σ : global_env_ext} {key : kername}.
Lemma arithmetic_choice_substitution Γ a b yes no P Q :
 typing Σ Γ a (literal_nat_type key) -> typing Σ Γ b (literal_nat_type key) ->
 typing Σ Γ yes (arithmetic_continuation_type key P.[arithmetic_two_subst a b]) ->
 typing Σ Γ no (arithmetic_continuation_type key Q.[arithmetic_two_subst a b]) ->
 well_subst Σ (arithmetic_choice_context key P Q)
  (arithmetic_choice_subst a b yes no) Γ.
Proof.
 intros first second positive negative. split.
 - intros [|[|[|[|n]]]] d lookup;
   cbn [arithmetic_choice_context arithmetic_two_context nth_error List.app] in lookup;
   try (rewrite nth_error_nil in lookup; discriminate).
   all: injection lookup as <-.
   + change (typing Σ Γ no (arithmetic_continuation_type key
       (lift0 1 (lift0 1 Q)).[arithmetic_choice_subst a b yes no])).
     rewrite <- PCUICLiftSubst.simpl_lift0.
     rewrite arithmetic_choice_lift_two. exact negative.
   + change (typing Σ Γ yes (arithmetic_continuation_type key
       (lift0 2 P).[arithmetic_choice_subst a b yes no])).
     rewrite arithmetic_choice_lift_two. exact positive.
   + change (typing Σ Γ b (literal_nat_type key));exact second.
   + change (typing Σ Γ a (literal_nat_type key));exact first.

 - intros [|[|[|[|n]]]] d lookup value body;
   cbn [arithmetic_choice_context arithmetic_two_context nth_error List.app] in lookup;
   try (rewrite nth_error_nil in lookup; discriminate).
   all: injection lookup as <-; cbn [vass decl_body] in body;discriminate.
Qed.
End Substitution.

Definition arithmetic_choice_function_type key P Q :=
 it_mkProd_or_LetIn (arithmetic_choice_context key P Q) Sort.type1 (literal_nat_type key).

Section ContextTyping.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).
Lemma arithmetic_handler_domain Γ A : typing Σ Γ A (tSort Sort.type1) ->
 lift_typing typing Σ Γ (j_vass_s arithmetic_binder A Sort.type1).
Proof. intro typed. split;[exact tt|]. exists Sort.type1;split;[exact typed|]. constructor;split;reflexivity. Qed.
Lemma arithmetic_choice_context_wf P Q :
 typing Σ (arithmetic_two_context key) P (tSort sSProp) ->
 typing Σ (arithmetic_two_context key) Q (tSort sSProp) ->
 wf_local Σ (arithmetic_choice_context key P Q).
Proof.
 intros positive negative.
 pose proof (arithmetic_continuation_sorted view found _ _ positive) as yes_sorted.
 assert (yes_local : wf_local Σ (arithmetic_two_context key ,,
  vass arithmetic_binder Sort.type1 (arithmetic_continuation_type key P))).
 { constructor;[exact (typing_wf_local positive)|now apply arithmetic_handler_domain]. }
 pose proof (weakening (gcc := gcc) Σ (arithmetic_two_context key)
  [vass arithmetic_binder Sort.type1 (arithmetic_continuation_type key P)]
  Q (tSort sSProp) wfΣ yes_local negative) as negative_here.
 pose proof (arithmetic_continuation_sorted view found _ _ negative_here) as no_sorted.
 constructor;[exact yes_local|now apply arithmetic_handler_domain].
Qed.
Lemma arithmetic_choice_function_sorted P Q :
 typing Σ (arithmetic_two_context key) P (tSort sSProp) ->
 typing Σ (arithmetic_two_context key) Q (tSort sSProp) ->
 typing Σ [] (arithmetic_choice_function_type key P Q) (tSort Sort.type1).
Proof.
 intros positive negative.
 pose proof (arithmetic_choice_context_wf P Q positive negative) as local.
 pose proof (literal_rule_type_typing _ key md view local found) as result.
 pose proof (type_it_mkProd_or_LetIn wfΣ (arithmetic_choice_context key P Q)
  [] (literal_nat_type key) Sort.type1 local result) as sorted.
 assert (sorts : it_sort_of_prod (arithmetic_choice_context key P Q) Sort.type1 = Sort.type1).
 { unfold arithmetic_choice_context, arithmetic_two_context.
   rewrite !it_sort_of_prod_cons.
   cbn [sort_of_prod_or_LetIn vass decl_body decl_sort].
   rewrite !sort_of_product_idem. reflexivity. }
 rewrite sorts in sorted. exact sorted.
Qed.
End ContextTyping.

(** Applying an executed open equation to actual arguments does not inspect the
    proof arguments passed to its continuations. *)
Lemma arithmetic_choice_subst_as_list a b yes no body :
 body.[arithmetic_choice_subst a b yes no] = subst0 [no;yes;b;a] body.
Proof.
 rewrite subst0_inst. apply inst_ext.
 intros [|[|[|[|n]]]];try reflexivity.
 rw (@subst_consn_ge term [no;yes;b;a] (S (S (S (S n)))) ids ltac:(cbn;lia)).
 change (tRel n = tRel (S (S (S (S n))) - 4)). f_equal;lia.
Qed.

From MetaRocq.PCUIC Require Import PCUICInstTyp PCUICClosedTyp PCUICAnnotatedCumulTyping.
Section InstantiatedChoice.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma arithmetic_choice_body_typing key P Q body Γ a b yes no :
 typing Σ (arithmetic_choice_context key P Q) body (literal_nat_type key) ->
 wf_local Σ Γ ->
 typing Σ Γ a (literal_nat_type key) -> typing Σ Γ b (literal_nat_type key) ->
 typing Σ Γ yes (arithmetic_continuation_type key P.[arithmetic_two_subst a b]) ->
 typing Σ Γ no (arithmetic_continuation_type key Q.[arithmetic_two_subst a b]) ->
 typing Σ Γ body.[arithmetic_choice_subst a b yes no] (literal_nat_type key).
Proof.
 intros body_typed local first second positive negative.
 pose proof (type_inst (wfΣ := wfΣ) local
  (arithmetic_choice_substitution Γ a b yes no P Q first second positive negative)
  body_typed) as result.
 exact result.
Qed.
Lemma arithmetic_choice_equation_instance key P Q lhs rhs Γ a b yes no :
 convSpec0 typing Σ (arithmetic_choice_context key P Q) lhs rhs (literal_nat_type key) ->
 wf_local Σ Γ ->
 typing Σ Γ a (literal_nat_type key) -> typing Σ Γ b (literal_nat_type key) ->
 typing Σ Γ yes (arithmetic_continuation_type key P.[arithmetic_two_subst a b]) ->
 typing Σ Γ no (arithmetic_continuation_type key Q.[arithmetic_two_subst a b]) ->
 convSpec0 typing Σ Γ lhs.[arithmetic_choice_subst a b yes no]
  rhs.[arithmetic_choice_subst a b yes no] (literal_nat_type key).
Proof.
 intros converted local first second positive negative.
 pose proof (conv_typing wfΣ _ _ _ _ converted).1 as left_typed.
 pose proof (typing_wf_local left_typed) as open_local.
 pose proof (convSpec0_inst (wfΣ := wfΣ) local
  (arithmetic_choice_substitution Γ a b yes no P Q first second positive negative)
  (wf_local_closed_context (wfΣ := wfΣ) open_local) converted) as result.
 exact result.
Qed.
End InstantiatedChoice.

From MetaRocq.PCUIC Require Import PCUICSubstCongr PCUICContextConversionTyp.
Section ArgumentConversion.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).
Lemma arithmetic_choice_instantiation_congruence P Q body Γ a b yes no a' b' yes' no' :
 typing Σ (arithmetic_two_context key) P (tSort sSProp) ->
 typing Σ (arithmetic_two_context key) Q (tSort sSProp) ->
 typing Σ (arithmetic_choice_context key P Q) body (literal_nat_type key) ->
 wf_local Σ Γ ->
 well_subst Σ (arithmetic_choice_context key P Q) (arithmetic_choice_subst a b yes no) Γ ->
 well_subst Σ (arithmetic_choice_context key P Q) (arithmetic_choice_subst a' b' yes' no') Γ ->
 convSpec0 typing Σ Γ a a' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type key) ->
 convSpec0 typing Σ Γ yes yes' (arithmetic_continuation_type key P.[arithmetic_two_subst a b]) ->
 convSpec0 typing Σ Γ no no' (arithmetic_continuation_type key Q.[arithmetic_two_subst a b]) ->
 convSpec0 typing Σ Γ body.[arithmetic_choice_subst a b yes no]
  body.[arithmetic_choice_subst a' b' yes' no'] (literal_nat_type key).
Proof.
 intros positive negative typed local left right first second yes_conv no_conv.
 pose proof (arithmetic_choice_context_wf wfΣ view found P Q positive negative) as source_local.
 assert (related : conv_subst (Σ := Σ) (arithmetic_choice_context key P Q)
   (arithmetic_choice_context key P Q) (arithmetic_choice_subst a b yes no)
   (arithmetic_choice_subst a' b' yes' no') Γ Γ).
 { constructor; try assumption; try (apply conv_ctx_refl;assumption).
   intros [|[|[|[|n]]]] d lookup;
    cbn [arithmetic_choice_context arithmetic_two_context nth_error List.app] in lookup;
    try (rewrite nth_error_nil in lookup;discriminate).
   all: injection lookup as <-.
   - change (convSpec0 typing Σ Γ no no'
      (arithmetic_continuation_type key (lift0 1 (lift0 1 Q)).[arithmetic_choice_subst a b yes no])).
     rewrite <- PCUICLiftSubst.simpl_lift0.
     rewrite arithmetic_choice_lift_two. exact no_conv.
   - change (convSpec0 typing Σ Γ yes yes'
      (arithmetic_continuation_type key (lift0 2 P).[arithmetic_choice_subst a b yes no])).
     rewrite arithmetic_choice_lift_two. exact yes_conv.
   - exact second.
   - exact first. }
 exact ((fst (typing_subst_congr_all (wfΣ := wfΣ))) _ _ _ typed _ _ _ _ _ related).
Qed.
End ArgumentConversion.
