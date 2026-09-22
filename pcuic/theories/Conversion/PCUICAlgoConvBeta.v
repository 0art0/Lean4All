(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICValidity PCUICValidityFull PCUICSubstitution
  PCUICSubslet PCUICConvCheckSound PCUICSortRelevance PCUICTelescopeChain
  PCUICCumulTypingCore.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** [typed_cumul_path], the [Chain] of PCUICSortRelevance.v decorated with the
    target sortings [type_Cumul] supplies, is defined there with its
    structural lemmas; [typed_cumul_path_subst0] and the injectivity statement
    below are in PCUICTelescopeChain.v. Keeping the decoration is what avoids
    assuming specification endpoint typing in the beta proof. *)

(** Lambda generation loses no [type_Cumul] steps. In particular, its
    conclusion does not falsely assert a single conversion at one sort. *)
Lemma typing_lambda_cumul_path {cf : checker_flags} {Σ : global_env_ext}
    Γ t T (ht : typing Σ Γ t T) :
  forall na A b, t = tLambda na A b ->
  ∑ B, lift_typing typing Σ Γ (j_vass na A) *
    typing Σ (Γ ,, vass na A) b B *
    typed_cumul_path Σ Γ (tProd na A B) T.
Proof.
  induction ht; intros na0 A0 b0 he; try discriminate he.
  - inversion he; subst. exists B. split; [split; assumption|apply tcp_refl].
  - destruct (IHht1 _ _ _ he) as [B0 [[hj hb] hp]].
    exists B0. split; [exact (hj, hb)|].
    eapply typed_cumul_path_trans; [exact hp|].
    exact (tcp_cons ht2 c (tcp_refl _)).
Qed.

(** The product-injectivity fact needed by beta is
    [TypedProductPathInjectivity] of PCUICTelescopeChain.v, where it is stated
    beside the undecorated [chain_tProd_inj] and the two bridges between them.
    It concerns only TYPES and their cumulative paths, not reduction or
    algorithmic conversion, and it is a named hypothesis rather than an
    instance or axiom. *)

Section Beta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The transport part is unconditional: when product injectivity has
    supplied these two paths, substitution preserves every edge and its
    sorting witness. This also exposes the exact use of injectivity. *)
Lemma beta_of_component_paths Γ na0 A0 b B0 A B a :
  lift_typing typing Σ Γ (j_vass na0 A0) ->
  typing Σ (Γ ,, vass na0 A0) b B0 -> typing Σ Γ a A ->
  typed_cumul_path Σ Γ A A0 ->
  typed_cumul_path Σ (Γ ,, vass na0 A0) B0 B ->
  typing Σ Γ (b {0 := a}) (B {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na0 A0 b) a)
    (b {0 := a}) (B {0 := a}).
Proof.
  intros hj hb ha hA hB.
  pose proof (typing_along_cumul_path _ _ _ _ hA ha) as ha0.
  pose proof (typed_cumul_path_subst0 _ _ _ _ _ _ ha0 (typing_wf_local hb) hB) as hp.
  split.
  - eapply typing_along_cumul_path; [exact hp|exact (substitution0 hb ha0)].
  - eapply conversion_along_cumul_path; [exact hp|].
    destruct (validity_sort_full hb) as [sB hB0].
    exact (cumul_beta typing Σ Γ Conv na0 A0 b a B0 sB hj hb hB0 ha0).
Qed.

Context (hPi : TypedProductPathInjectivity Σ).

Lemma beta_at_assigned_product_typed Γ na0 A0 b na A B s a :
  typing Σ Γ (tProd na A B) (tSort s) ->
  typing Σ Γ (tLambda na0 A0 b) (tProd na A B) ->
  typing Σ Γ a A ->
  typing Σ Γ (b {0 := a}) (B {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na0 A0 b) a)
    (b {0 := a}) (B {0 := a}).
Proof.
  intros hP hf ha.
  destruct (typing_lambda_cumul_path _ _ _ hf _ _ _ eq_refl)
    as [B0 [[hj hb] hp]].
  pose proof (type_Lambda Σ Γ na0 A0 b B0 hj hb) as hf0.
  destruct (validity_sort_full hf0) as [s0 hP0].
  destruct (hPi _ _ _ _ _ _ _ _ _ hP0 hP hp) as [hA hB].
  exact (beta_of_component_paths _ _ _ _ _ _ _ _ hj hb ha hA hB).
Qed.
End Beta.

(** Beta at ANY assigned application type, including cumulative changes
    above the application as well as above the lambda. No head-reduction
    soundness, normalization, algorithmic completeness, or endpoint-typing
    gap is assumed. *)
Theorem beta_typing_and_conversion_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T ->
  typing Σ Γ (b {0 := a}) T *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) (b {0 := a}) T.
Proof.
  intro ht.
  remember (tApp (tLambda na A b) a) as t eqn:he.
  revert wfΣ hPi na A b a he.
  induction ht; intros wfΣ hPi name0 dom0 body0 arg0 he; try discriminate he.
  - inversion he; subst. eapply beta_at_assigned_product_typed; eassumption.
  - destruct (IHht1 wfΣ hPi _ _ _ _ he) as [hred hc]. split.
    + eapply type_Cumul; [exact hred|exact ht2|exact c].
    + eapply cumul_Cumul; [exact hc|exact ht2|exact c].
Qed.

Corollary beta_obligation_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) : beta_obligation Σ.
Proof.
  intros Γ na A b a T ht.
  exact (snd (beta_typing_and_conversion_of_product_paths hPi _ _ _ _ _ _ ht)).
Qed.

Corollary beta_subject_reduction_of_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T -> typing Σ Γ (b {0 := a}) T.
Proof.
  intro ht.
  exact (fst (beta_typing_and_conversion_of_product_paths hPi _ _ _ _ _ _ ht)).
Qed.

Corollary beta_obligation_of_chain_injectivity {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} (gaps : CumulTypingStatement Σ)
    (hPi : chain_tProd_inj Σ) : beta_obligation Σ.
Proof.
  exact (beta_obligation_of_product_paths
    (typed_product_path_injectivity_of_chain gaps hPi)).
Qed.
