(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICValidity PCUICWfUniverses
  PCUICAlgoConv PCUICAlgoConvSound PCUICRecordEta PCUICAlgoConvHybridRecord
  PCUICAlgoConvHybrid PCUICAlgoConvHybridComplete PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section LetSpines.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

Local Lemma alias_substitution T : (tRel 0) {0 := T} = T.
Proof. cbn. apply lift0_id. Qed.

(** A type alias for a product is traversed before its first argument.
    The zeta comparison is constructed from typing, rather than postulated
    as a soundness oracle. The resulting spine is consumed by application
    congruence, as in inductive and constructor comparison. *)
Example leading_type_alias_application nl na A B s f g a a' :
  lift_typing typing Σ Γ (j_vdef nl (tProd na A B) (tSort s)) ->
  typing Σ Γ (tProd na A B) (tSort s) ->
  typing Σ Γ f (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) ->
  typing Σ Γ a A -> cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv f g
    (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) ->
  cumulSpec0 typing Σ Γ Conv (tApp f a) (tApp g a') (B {0 := a}).
Proof.
  intros hj hP hf ha ca cfg.
  pose proof (All_local_env_snoc (decl := vdef nl (tProd na A B) (tSort s))
    (typing_wf_local hP) hj) as wfext.
  assert (hU : typing Σ (Γ ,, vdef nl (tProd na A B) (tSort s)) (tRel 0) (tSort s)).
  { exact (type_Rel Σ _ 0 _ wfext eq_refl). }
  assert (sp : prod_telescope (Σ := Σ) Γ
    (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) [a] [A] (B {0 := a})).
  { eapply pt_letin; [exact hj|exact hU|]. rewrite alias_substitution. apply pt_prod, pt_nil. }
  assert (hs : conv_spine (fun Δ t u T => cumulSpec0 typing Σ Δ Conv t u T)
    (typing Σ) Γ (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) [a] [a'] (B {0 := a})).
  { eapply prod_telescope_conv_spine; [exact sp|exact hf| |].
    - constructor; [intro; exact ha|constructor].
    - constructor; [exact ca|constructor]. }
  exact (cumul_spine_App hs f g cfg).
Qed.

(** A let after one argument still consumes zero arguments. The substituted
    codomain exposes a type alias whose body depends on the let variable. *)
Example intermediate_type_alias_spine n0 A0 nl na A B s0 s a0 a0' a a' :
  typing Σ Γ (tProd n0 A0
    (lift0 1 (tLetIn nl (tProd na A B) (tSort s) (tRel 0)))) (tSort s0) ->
  lift_typing typing Σ Γ (j_vdef nl (tProd na A B) (tSort s)) ->
  typing Σ Γ (tProd na A B) (tSort s) ->
  cumulSpec0 typing Σ Γ Conv a0 a0' A0 ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  conv_spine (fun Δ t u T => cumulSpec0 typing Σ Δ Conv t u T) (typing Σ) Γ
    (tProd n0 A0 (lift0 1 (tLetIn nl (tProd na A B) (tSort s) (tRel 0))))
    [a0; a] [a0'; a'] (B {0 := a}).
Proof.
  intros hP0 hj hP ca0 ca.
  eapply cs_cons; [exact hP0|exact ca0|].
  unfold subst1. rewrite (simpl_subst_k [a0] _ 0 1 eq_refl).
  pose proof (All_local_env_snoc (decl := vdef nl (tProd na A B) (tSort s))
    (typing_wf_local hP) hj) as wfext.
  assert (hU : typing Σ (Γ ,, vdef nl (tProd na A B) (tSort s)) (tRel 0) (tSort s)).
  { exact (type_Rel Σ _ 0 _ wfext eq_refl). }
  eapply cs_let with (s := s).
  - eapply cumul_zeta with (B := tSort s); [exact hj|exact hU|].
    exact (type_Sort Σ _ s wfext (typing_wf_sort wfΣ hP)).
  - rewrite alias_substitution. exact hP.
  - rewrite alias_substitution. eapply cs_cons; [exact hP|exact ca|apply cs_nil].
Qed.

(** With no arguments left, the hybrid spine can still expose the final
    sort. This constructs the recursive algorithmic zeta comparison from a
    sort comparison; no normalization, injectivity or raw-soundness premise
    appears in the example. *)
Example trailing_type_alias_hybrid_spine nl s :
  wf_local Σ Γ -> wf_sort Σ s ->
  lift_typing typing Σ Γ (j_vdef nl (tSort s) (tSort (Sort.super s))) ->
  conv_spine (fun Δ t u T => hybrid_conv_check Σ Δ Conv t u T) (typing Σ) Γ
    (tLetIn nl (tSort s) (tSort (Sort.super s)) (tRel 0)) [] [] (tSort s).
Proof.
  intros wfΓ ws hj.
  pose proof (All_local_env_snoc (decl := vdef nl (tSort s) (tSort (Sort.super s)))
    wfΓ hj) as wfext.
  eapply hybrid_spine_let with (s := Sort.super s); [exact hj| | |apply cs_nil].
  - exact (type_Rel Σ _ 0 _ wfext eq_refl).
  - cbn. eapply hybrid_whnf_check with (s := Sort.super (Sort.super s)).
    + exact (type_Sort Σ Γ _ wfΓ (wf_sort_super ws)).
    + exact (type_Sort Σ Γ _ wfΓ ws).
    + exact (type_Sort Σ Γ _ wfΓ ws).
    + apply dn_whnf_sort.
    + apply dn_whnf_sort.
    + apply dn_whnf_sort.
    + eapply hcd_Sort; try eassumption; try apply wf_sort_super; try assumption;
        reflexivity.
Qed.
End LetSpines.
