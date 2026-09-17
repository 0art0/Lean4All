(* Distributed under the terms of the MIT license. *)
(** The active and legacy weak-head relations coincide rule by rule, yielding
   unconditional translations of reduction, neutrality, and normality. Their
   normalization assumptions remain separate interfaces. Longer notes:
   [proof-commentary-legacy.md#pcuicnormalbridge]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICNormalLegacy PCUICNormal.

Set Default Goal Selector "!".

(** The legacy reading of a judgment of the new presentation, on the weak head
    fragment, and the unit type elsewhere: the motive [normalization_boundary]
    of Conversion/PCUICNormal.v already uses. *)
Definition legacy_of {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => PCUICNormalLegacy.whred1 Σ Γ t u
  | nj_whne Γ t => PCUICNormalLegacy.whne Σ Γ t
  | nj_whnf Γ t => PCUICNormalLegacy.whnf Σ Γ t
  | _ => unit
  end.

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** ** Every rule embeds directly

    One induction over the whole of [normal_derivation], with the motive above
    returning [unit] outside the weak head fragment, so the sixty odd rules of
    the deep layers cost one [exact tt] each. *)
Theorem normal_derivation_legacy {j} :
  normal_derivation Σ j -> legacy_of Σ j.
Proof using Type.
  induction 1; cbn in *; try exact tt.
  all: solve [econstructor; eauto].
Qed.

(** The three projections, read off the motive. *)
Corollary whred1_legacy {Γ t u} :
  PCUICNormal.whred1 Σ Γ t u -> PCUICNormalLegacy.whred1 Σ Γ t u.
Proof using Type. exact (normal_derivation_legacy (j := nj_step Γ t u)). Qed.

Corollary whne_legacy {Γ t} :
  PCUICNormal.whne Σ Γ t -> PCUICNormalLegacy.whne Σ Γ t.
Proof using Type. exact (normal_derivation_legacy (j := nj_whne Γ t)). Qed.

Corollary whnf_legacy {Γ t} :
  PCUICNormal.whnf Σ Γ t -> PCUICNormalLegacy.whnf Σ Γ t.
Proof using Type. exact (normal_derivation_legacy (j := nj_whnf Γ t)). Qed.

(** ** The converse, and it too is unconditional

    The legacy relations are their own inductives rather than projections of
    one indexed family, so this is three inductions instead of one; every case
    is still the matching constructor. *)
Theorem legacy_whred1 {Γ t u} :
  PCUICNormalLegacy.whred1 Σ Γ t u -> PCUICNormal.whred1 Σ Γ t u.
Proof using Type.
  induction 1; solve [econstructor; eauto].
Qed.

Theorem legacy_whne_whnf Γ :
  (forall t, PCUICNormalLegacy.whne Σ Γ t -> PCUICNormal.whne Σ Γ t)
  × (forall t, PCUICNormalLegacy.whnf Σ Γ t -> PCUICNormal.whnf Σ Γ t).
Proof using Type.
  apply (PCUICNormalLegacy.whne_whnf_mutrect Σ Γ
    (fun t _ => PCUICNormal.whne Σ Γ t) (fun t _ => PCUICNormal.whnf Σ Γ t));
    cbn; intros; solve [econstructor; eauto].
Qed.

Corollary legacy_whne {Γ t} :
  PCUICNormalLegacy.whne Σ Γ t -> PCUICNormal.whne Σ Γ t.
Proof using Type. exact (fst (legacy_whne_whnf Γ) t). Qed.

Corollary legacy_whnf {Γ t} :
  PCUICNormalLegacy.whnf Σ Γ t -> PCUICNormal.whnf Σ Γ t.
Proof using Type. exact (snd (legacy_whne_whnf Γ) t). Qed.

(** ** The three equivalences *)
Corollary whred1_iff {Γ t u} :
  PCUICNormal.whred1 Σ Γ t u <~> PCUICNormalLegacy.whred1 Σ Γ t u.
Proof using Type. split; [exact whred1_legacy|exact legacy_whred1]. Qed.

Corollary whne_iff {Γ t} :
  PCUICNormal.whne Σ Γ t <~> PCUICNormalLegacy.whne Σ Γ t.
Proof using Type. split; [exact whne_legacy|exact legacy_whne]. Qed.

Corollary whnf_iff {Γ t} :
  PCUICNormal.whnf Σ Γ t <~> PCUICNormalLegacy.whnf Σ Γ t.
Proof using Type. split; [exact whnf_legacy|exact legacy_whnf]. Qed.

End Bridge.
