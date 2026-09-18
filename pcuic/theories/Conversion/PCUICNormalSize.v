(* Distributed under the terms of the MIT license. *)
(** The size of a normalization derivation.

   The closure lemma ([COMPLETENESS_PLAN.md], section 3.2) is proved by
   induction on the size of the derivation of the left instance, then on the
   closure of the head, then on the source derivation. The size counts the
   rules of the derivation. It is defined by tactic, one successor plus the
   sizes of the premises that are derivations, so that it follows the rules of
   [normal_derivation] without listing them. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal.

Set Default Goal Selector "!".

Section Size.
Context {cf : checker_flags} {Σ : global_env_ext}.

Fixpoint nd_size {j} (h : normal_derivation Σ j) {struct h} : nat.
Proof.
  destruct h; refine (Datatypes.S _);
    repeat match goal with
    | H : normal_derivation _ _ |- nat => refine (nd_size _ H + _); clear H
    end;
    exact 0.
Defined.

Lemma nd_size_pos {j} (h : normal_derivation Σ j) : 0 < nd_size h.
Proof using Type. destruct h; cbn; lia. Qed.

(** Two samples that the definition computes as intended. *)
Lemma nd_size_red_step {Γ t u v} (s : normal_derivation Σ (nj_step Γ t u))
    (r : normal_derivation Σ (nj_red Γ u v)) :
  nd_size (dn_red_step Σ Γ t u v s r) = S (nd_size r + (nd_size s + 0)) \/
  nd_size (dn_red_step Σ Γ t u v s r) = S (nd_size s + (nd_size r + 0)).
Proof using Type. cbn. auto. Qed.

Lemma nd_size_red_step_lt {Γ t u v} (s : normal_derivation Σ (nj_step Γ t u))
    (r : normal_derivation Σ (nj_red Γ u v)) :
  nd_size r < nd_size (dn_red_step Σ Γ t u v s r) /\
  nd_size s < nd_size (dn_red_step Σ Γ t u v s r).
Proof using Type. cbn. lia. Qed.

End Size.
