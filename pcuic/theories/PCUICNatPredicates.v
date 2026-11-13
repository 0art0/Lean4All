(* Distributed under the terms of the MIT license. *)
(** Typed proposition-code functions used by conditional arithmetic workers.
    Wellformedness of SProp is supplied by ordinary sort validation; no proof
    of an arithmetic proposition is evaluated or reflected as a data answer. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICWeakeningTyp PCUICLiftSubst PCUICClosedTyp PCUICWfUniverses.

Definition arithmetic_predicate_unary_type key :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key) (tSort sSProp).
Definition arithmetic_predicate_binary_type key :=
 tProd arithmetic_binder Sort.type1 Sort.type1 (literal_nat_type key)
  (arithmetic_predicate_unary_type key).
Definition arithmetic_predicate_call key f a b :=
 arithmetic_apply key (tSort sSProp)
  (arithmetic_apply key (arithmetic_predicate_unary_type key) f a) b.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {key md}
 (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp).

Lemma arithmetic_predicate_unary_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_predicate_unary_type key) (tSort Sort.type1).
Proof.
 intro local. unfold arithmetic_predicate_unary_type.
 replace (tSort Sort.type1) with
  (tSort (Sort.sort_of_product Sort.type1 Sort.type1)) by now rewrite sort_of_product_idem.
 apply type_Prod; [exact (arithmetic_domain view found Γ local)|].
 apply type_Sort; [exact (arithmetic_context view found Γ local)|exact sprop_valid].
Qed.
Lemma arithmetic_predicate_binary_sorted Γ : wf_local Σ Γ ->
 typing Σ Γ (arithmetic_predicate_binary_type key) (tSort Sort.type1).
Proof.
 intro local. unfold arithmetic_predicate_binary_type.
 replace (tSort Sort.type1) with
  (tSort (Sort.sort_of_product Sort.type1 Sort.type1)) by now rewrite sort_of_product_idem.
 apply type_Prod; [exact (arithmetic_domain view found Γ local)|].
 apply arithmetic_predicate_unary_sorted;exact (arithmetic_context view found Γ local).
Qed.
Lemma arithmetic_predicate_call_typing Γ f a b : wf_local Σ Γ ->
 typing Σ Γ f (arithmetic_predicate_binary_type key) ->
 typing Σ Γ a (literal_nat_type key) -> typing Σ Γ b (literal_nat_type key) ->
 typing Σ Γ (arithmetic_predicate_call key f a b) (tSort sSProp).
Proof.
 intros local function first second. unfold arithmetic_predicate_call.
 change (typing Σ Γ (arithmetic_apply key (tSort sSProp)
  (arithmetic_apply key (arithmetic_predicate_unary_type key) f a) b) ((tSort sSProp){0:=b})).
 apply type_App; [exact (arithmetic_domain view found Γ local)| | |exact second].
 - apply type_Sort;[exact (arithmetic_context view found Γ local)|exact sprop_valid].
 - change (typing Σ Γ (arithmetic_apply key (arithmetic_predicate_unary_type key) f a)
   ((arithmetic_predicate_unary_type key){0:=a})).
   apply type_App; [exact (arithmetic_domain view found Γ local)| |exact function|exact first].
   apply arithmetic_predicate_unary_sorted;exact (arithmetic_context view found Γ local).
Qed.
Lemma arithmetic_predicate_closed_function Γ f :
 typing Σ [] f (arithmetic_predicate_binary_type key) -> wf_local Σ Γ ->
 typing Σ Γ f (arithmetic_predicate_binary_type key).
Proof.
 intros typed local.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (now rewrite app_context_nil_l).
 pose proof (weakening (gcc := gcc) Σ [] Γ f (arithmetic_predicate_binary_type key)
  wfΣ extended typed) as lifted.
 rewrite app_context_nil_l in lifted.
 rewrite (lift_closed _ _ _ closed) in lifted.
 cbn [arithmetic_predicate_binary_type arithmetic_predicate_unary_type literal_nat_type lift] in lifted.
 exact lifted.
Qed.
End Typing.
