(* Distributed under the terms of the MIT license. *)
(** * Raising the final sort of an arity (TO_REVIEW note 45b, ruling (c))

    The Template inference computes principal types of erasures, which lie
    below the PCUIC types of a term by lifts: a lift [tUp a b T] erases to
    [T], so its inferred type is the sort [a] of [T] while the term has type
    [tSort b], and a lift under lambdas raises only the final sort of the
    arity.  [Raise Γ X A] relates such types: up to [Chain] they are the same
    telescope of domains, ending either in the same type or in sorts
    [a <= b] (so of the same relevance).

    Ruling (c) compares two terms at the arity of the inferred type of the
    left one, with its final sort replaced by the supremum of the two final
    sorts.  That needs elaborations (terms with the same erasure) typed at
    every arity between the inferred type and the given type.  This file
    starts that development with the relation and the case of an empty
    telescope, where the elaboration is a lift. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICErasureSimulation.

Set Default Goal Selector "!".

Section Raise.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** [Raise Γ X A]: [A] is [X] with the final sort of its arity raised. *)
Inductive Raise (Γ : context) : term -> term -> Type :=
| raise_chain X A : Chain Σ Γ X A -> Raise Γ X A
| raise_sort X A a b :
    Chain Σ Γ X (tSort a) -> Chain Σ Γ (tSort b) A ->
    wf_sort Σ b -> leq_sort (global_ext_constraints Σ) a b -> Raise Γ X A
| raise_prod X A na sD sX sA D X' A' :
    Chain Σ Γ X (tProd na sD sX D X') -> Chain Σ Γ (tProd na sD sA D A') A ->
    Raise (Γ ,, vass na sD D) X' A' -> Raise Γ X A.

Lemma raise_refl Γ X : Raise Γ X X.
Proof. apply raise_chain, chain_nil. Qed.

(** Chains on either side are absorbed. *)
Lemma raise_chain_left {Γ Y X A} : Chain Σ Γ Y X -> Raise Γ X A -> Raise Γ Y A.
Proof.
  intros ch r. destruct r as [X A c|X A a b c c' w l|X A na sD sX sA D X' A' c c' r].
  - exact (raise_chain _ _ _ (chain_trans ch c)).
  - exact (raise_sort _ _ _ a b (chain_trans ch c) c' w l).
  - exact (raise_prod _ _ _ na sD sX sA D X' A' (chain_trans ch c) c' r).
Qed.

Lemma raise_chain_right {Γ X A B} : Raise Γ X A -> Chain Σ Γ A B -> Raise Γ X B.
Proof.
  intros r ch. destruct r as [X A c|X A a b c c' w l|X A na sD sX sA D X' A' c c' r].
  - exact (raise_chain _ _ _ (chain_trans c ch)).
  - exact (raise_sort _ _ _ a b c (chain_trans c' ch) w l).
  - exact (raise_prod _ _ _ na sD sX sA D X' A' c (chain_trans c' ch) r).
Qed.

(** A raised sort keeps its relevance. *)
Lemma raise_sort_relevance {a b rel} :
  leq_sort (global_ext_constraints Σ) a b ->
  relevance_of_sort a = rel -> relevance_of_sort b = rel.
Proof. intros l e. exact (leq_relevance l e). Qed.
End Raise.

Section Elaboration.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** The empty telescope: a code below [tSort c] is lifted to [tSort c]; the
    lift is erased, so the elaboration has the same erasure. *)
Lemma sort_elaboration {Γ t0 X a c} :
  typing Σ Γ t0 X -> Chain Σ Γ X (tSort a) ->
  wf_sort Σ c -> leq_sort (global_ext_constraints Σ) a c ->
  ∑ t', (erase_annotations t' = erase_annotations t0) × typing Σ Γ t' (tSort c).
Proof.
  intros typed ch w l.
  exists (tUp a c t0). split; [reflexivity|].
  apply type_Up; [exact (chain_retype wfΣ ch typed)|exact w|exact l].
Qed.
End Elaboration.
