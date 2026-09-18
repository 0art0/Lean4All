(* Distributed under the terms of the MIT license. *)
(** Sources of related closures.

   A source may be replaced by a weak-head reduct of itself: the reduct has
   the same deep normal form ([PCUICNormalTransport]), and it is typed because
   a step of the machine is a declarative conversion ([HeadSound], a theorem
   of the final assembly, taken here as a hypothesis to avoid an import
   cycle) whose endpoints are typed ([CumulTypingStatement]). A neutral
   source does not step. Every source has a weak-head normal form, recorded
   in its derivation. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICCumulTypingCore PCUICConvStatements.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalSound PCUICNormalComplete
  PCUICAlgoConvSound PCUICNormalTransport PCUICNormalClosure.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Sources.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (boundary : CumulTypingStatement Σ).
Context (hHead : HeadSound Σ).

Lemma whred1_whred {Γ t u} : whred1 Σ Γ t u -> whred Σ Γ t u.
Proof using Type. intro h. eapply dn_red_step; [exact h|apply dn_red_refl]. Qed.

(** Subject reduction for one step of the machine. *)
Lemma whred1_typing {Γ t u A} : typing Σ Γ t A -> whred1 Σ Γ t u -> typing Σ Γ u A.
Proof using wfΣ boundary hHead.
  intros ht h.
  exact (cumulSpec0_typing_of_boundary Σ wfΣ boundary _ _ _ _ _ (hHead Γ t u A ht h)).2.
Qed.

Lemma nf_related_step {Ξ Ξ' g g1 g'} :
  whred1 Σ Ξ g g1 -> nf_related Σ Ξ Ξ' g g' -> nf_related Σ Ξ Ξ' g1 g'.
Proof using wfΣ norm boundary hHead.
  intros st [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e|n n' A A' s s' h h' e].
  - eapply nfr_term; [exact p|exact p'| |exact h'|exact e|exact eA].
    pose proof (deep_normal_typing _ _ _ _ _ _ h).2 as ht.
    exact (deep_normal_reduct boundary (whred1_typing ht st) (whred1_whred st) h).
  - eapply nfr_type; [|exact h'|exact e].
    pose proof (deep_type_typing _ _ _ _ _ h) as ht.
    exact (deep_type_reduct boundary (whred1_typing ht st) (whred1_whred st) h).
  - exfalso. pose proof (normal_derivation_neutral_whne h) as hw. cbn in hw.
    exact (deep_whne_nostep_det hw st).
Qed.

(** The weak-head normal form of a source. *)
Lemma nf_related_whnf {Ξ Ξ' g g'} :
  nf_related Σ Ξ Ξ' g g' -> ∑ w, whred Σ Ξ g w × whnf Σ Ξ w.
Proof using wfΣ.
  intros [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e|n n' A A' s s' h h' e].
  - unfold deep_normal in h. depelim h; [discriminate p|].
    depelim h2. exists t'. now split.
  - unfold deep_type in h. depelim h. depelim h1. exists A'. now split.
  - exists g. split; [apply dn_red_refl|].
    apply dn_whnf_ne. exact (normal_derivation_neutral_whne h).
Qed.

End Sources.
