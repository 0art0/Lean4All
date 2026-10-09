(* Distributed under the terms of the MIT license. *)
(** Certificate transport and comparison for contexts differing in binder names. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality
  PCUICLiftSubst PCUICRenameDef PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalRenaming PCUICNormalCertificateRename PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICNormalFormEquality.
From Stdlib Require Import ssreflect ssrbool.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AlphaTransport.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma deep_type_alpha {Γ Δ A n s} :
  wf_local Σ Δ -> eq_context_upto_names Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ A n s.
Proof.
  intros wfΔ alpha cert.
  pose proof (certified_derivation_rename cert Δ ren_id
    (nren_alpha wfΔ alpha)) as moved.
  cbn [nj_rename_goal nj_rename] in moved.
  rw (rename_ren_id A) (rename_nf_id n) in moved. exact moved.
Qed.

Lemma deep_normal_alpha {Γ Δ t n A nA s} :
  wf_local Σ Δ -> eq_context_upto_names Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ t n A nA s.
Proof.
  intros wfΔ alpha cert.
  pose proof (certified_derivation_rename cert Δ ren_id
    (nren_alpha wfΔ alpha)) as moved.
  cbn [nj_rename_goal nj_rename] in moved.
  rw (rename_ren_id t) (rename_ren_id A)
    (rename_nf_id n) (rename_nf_id nA) in moved. exact moved.
Qed.

Lemma deep_neutral_alpha {Γ Δ t n A s} :
  wf_local Σ Δ -> eq_context_upto_names Γ Δ ->
  deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ t n A s.
Proof.
  intros wfΔ alpha cert.
  pose proof (certified_derivation_rename cert Δ ren_id
    (nren_alpha wfΔ alpha)) as moved.
  cbn [nj_rename_goal nj_rename] in moved.
  rw (rename_ren_id t) (rename_ren_id A) (rename_nf_id n) in moved. exact moved.
Qed.
End AlphaTransport.

Section AlphaComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma deep_type_alpha_unique {Γ Δ A n m s s'} :
  eq_context_upto_names Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ A m s' ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intros alpha left right.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  eapply deep_type_unique; [exact wfΣ|exact hNorm|exact hInj| |exact right].
  exact (deep_type_alpha (wfΣ := wfΣ) wfΔ alpha left).
Qed.

Lemma deep_normal_alpha_unique {Γ Δ t n m A nA mA s s'} :
  eq_context_upto_names Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ t m A mA s' ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros alpha left right.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  eapply deep_normal_unique; [exact wfΣ|exact hNorm|exact hInj| |exact right].
  exact (deep_normal_alpha (wfΣ := wfΣ) wfΔ alpha left).
Qed.
(** Declaration types and bodies are arbitrary; only their binder names may differ. *)
Theorem deep_context_alpha_comparison {Γ Ξ Ξ' n m} :
  eq_context_upto_names Ξ Ξ' ->
  deep_context Σ Γ Ξ n -> deep_context Σ Γ Ξ' m ->
  normal_form_eqb Σ n m = true.
Proof.
  intro alpha. induction alpha in n, m |- *; intros left right.
  - unfold deep_context in left, right. depelim left. depelim right.
    apply normal_form_eqb_refl.
  - destruct r; unfold deep_context in left, right; depelim left; depelim right.
    + assert (extended : eq_context_upto_names (Γ ,,, l) (Γ ,,, l')).
      { apply All2_app; [assumption|reflexivity]. }
      pose proof (deep_type_alpha_unique extended left2 right2).1 as ety.
      pose proof (IHalpha _ _ left1 right1) as erest.
      cbn [normal_form_eqb]. unfold eq_binder_annot in e.
      now rw e eqb_refl normal_sort_eqb_refl ety erest.
    + assert (extended : eq_context_upto_names (Γ ,,, l) (Γ ,,, l')).
      { apply All2_app; [assumption|reflexivity]. }
      pose proof (deep_type_alpha_unique extended left2 right2).1 as ety.
      pose proof (deep_normal_alpha_unique extended left3 right3).1 as eb.
      pose proof (IHalpha _ _ left1 right1) as erest.
      cbn [normal_form_eqb]. unfold eq_binder_annot in e.
      now rw e eqb_refl normal_sort_eqb_refl ety eb erest.
Qed.
End AlphaComparison.
