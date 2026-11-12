(* Distributed under the terms of the MIT license. *)
(** * Towers of explicit lifts

    A type may sit under any number of lifts [tUp].  Its core is what the
    tower stands on.  A term moves between a type and its core by the two
    coherence rules [type_Lower] and [type_Raise], and the type and its core
    are chain related.  Nothing here uses normalization or injectivity
    (TO_REVIEW note 151). *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionBoundary PCUICConversionChain PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Fixpoint up_core (T : term) : term :=
  match T with
  | tUp _ _ A => up_core A
  | _ => T
  end.

Lemma up_core_idem T : up_core (up_core T) = up_core T.
Proof. induction T; try reflexivity. cbn. assumption. Qed.

Lemma up_core_subst_instance u T : up_core T@[u] = (up_core T)@[u].
Proof. induction T; try reflexivity. cbn. assumption. Qed.

Lemma up_core_lift n k T : up_core (lift n k T) = lift n k (up_core T).
Proof.
  induction T in k |- *; cbn; try reflexivity.
  all: try solve [match goal with |- context [Nat.leb ?a ?b] => destruct (Nat.leb a b) end; reflexivity].
  all: match goal with H : forall k, up_core _ = _ |- _ => apply H end.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section LiftTower.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext}.

Lemma up_core_typed {Γ T s} : Σ ;;; Γ |- T : tSort s -> ∑ s0, Σ ;;; Γ |- up_core T : tSort s0.
Proof.
  induction T in s |- *; intro h; try (exists s; exact h).
  cbn. destruct (inversion_tUp h) as [hA _]. exact (IHT _ hA).
Qed.

Lemma tower_lower {Γ t T s} :
  Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- t : T -> Σ ;;; Γ |- t : up_core T.
Proof.
  induction T in s |- *; intros h ht; try exact ht.
  cbn. destruct (inversion_tUp h) as [hA [w l]].
  exact (IHT _ hA (type_Lower _ _ _ _ _ _ ht hA w l)).
Qed.

Lemma tower_raise {Γ t T s} :
  Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- t : up_core T -> Σ ;;; Γ |- t : T.
Proof.
  induction T in s |- *; intros h ht; try exact ht.
  cbn in ht. destruct (inversion_tUp h) as [hA [w l]].
  exact (type_Raise _ _ _ _ _ _ (IHT _ hA ht) hA w l).
Qed.

Lemma chain_to_core {Γ T s} : Σ ;;; Γ |- T : tSort s -> Chain Σ Γ T (up_core T).
Proof.
  induction T in s |- *; intro h; try apply chain_nil.
  cbn. destruct (inversion_tUp h) as [hA [w l]].
  exact (chain_lower hA w l (IHT _ hA)).
Qed.

Lemma chain_from_core {Γ T s} : Σ ;;; Γ |- T : tSort s -> Chain Σ Γ (up_core T) T.
Proof.
  induction T in s |- *; intro h; try apply chain_nil.
  cbn. destruct (inversion_tUp h) as [hA [w l]].
  exact (chain_trans (IHT _ hA) (chain_raise hA w l (chain_nil _ _ _))).
Qed.

(** Two typed towers over one core are chain related. *)
Lemma chain_same_core {Γ T T' s s'} :
  Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- T' : tSort s' -> up_core T = up_core T' ->
  Chain Σ Γ T T'.
Proof.
  intros h h' e.
  refine (chain_trans (chain_to_core h) _). rewrite e. exact (chain_from_core h').
Qed.

End LiftTower.
End AbstractPositivity.
