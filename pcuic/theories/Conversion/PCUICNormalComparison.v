(* Distributed under the terms of the MIT license. *)
(** Reduction of term-comparison completeness to type-comparison completeness.
    A fresh variable [P : A -> Prop] turns a conversion [t = u : A] into
    [P t = P u : Prop]. The normal forms of these neutral types retain the
    normal forms of their arguments. Injectivity of weakening then recovers
    the original comparison. No normalization-existence or endpoint-typing
    assumption is used in this bridge: the caller supplies both derivations.

    This does not prove type-comparison completeness from Property 1. That
    remaining obligation is stated explicitly in the theorem's signature. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICRenameDef PCUICSigmaCalculus PCUICTyping PCUICCumulativitySpec PCUICWeakeningTyp
  PCUICClosedTyp PCUICValidityFull.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSound
  PCUICNormalRename PCUICNormalForms.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition probe_arg (s : sort) : aname := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}.
Definition probe_type (A : term) (s : sort) := tProd (probe_arg s) A (tSort sProp).
Definition probe_sort s := Sort.sort_of_product s (Sort.super sProp).
Definition probe_name s : aname := probe_arg (probe_sort s).
Definition probe_context Γ A s := Γ ,, vass (probe_name s) (probe_type A s).
Definition probe_term t := tApp (tRel 0) (lift0 1 t).
Definition probe_nf nA n := nfApp (nfRel 0) (rename_nf (lift_renaming 1 0) nA)
  (nfSort sProp) (rename_nf (lift_renaming 1 0) n).

Section Probe.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma probe_type_sorting Γ A s : typing Σ Γ A (tSort s) ->
  typing Σ Γ (probe_type A s) (tSort (probe_sort s)).
Proof.
  intro hA. unfold probe_type, probe_sort.
  eapply type_Prod.
  - exact (tt, (s; (hA, conj eq_refl eq_refl))).
  - apply type_Sort; [|exact I].
    constructor; [exact (typing_wf_local hA)|]. exact (tt, (s; (hA, conj I eq_refl))).
Qed.

Lemma probe_wf Γ A s : typing Σ Γ A (tSort s) -> wf_local Σ (probe_context Γ A s).
Proof.
  intro hA. constructor; [exact (typing_wf_local hA)|].
  exact (tt, (probe_sort s; (probe_type_sorting _ _ _ hA, conj I eq_refl))).
Qed.

Lemma probe_head Γ A s (hA : typing Σ Γ A (tSort s)) :
  typing Σ (probe_context Γ A s) (tRel 0)
    (tProd (probe_arg s) (lift0 1 A) (tSort sProp)).
Proof. exact (type_Rel Σ _ 0 _ (probe_wf _ _ _ hA) eq_refl). Qed.

Lemma probe_prod Γ A s (hA : typing Σ Γ A (tSort s)) :
  typing Σ (probe_context Γ A s)
    (tProd (probe_arg s) (lift0 1 A) (tSort sProp)) (tSort (probe_sort s)).
Proof. exact (weakening Σ Γ [vass (probe_name s) (probe_type A s)] _ _ wfΣ
  (probe_wf _ _ _ hA) (probe_type_sorting _ _ _ hA)). Qed.

Lemma probe_typing Γ A s (hA : typing Σ Γ A (tSort s)) t :
  typing Σ Γ t A -> typing Σ (probe_context Γ A s) (probe_term t) (tSort sProp).
Proof.
  intro ht. eapply (type_App Σ _ _ (probe_arg s) _ (tSort sProp) (probe_sort s)).
  - exact (probe_prod _ _ _ hA).
  - exact (probe_head _ _ _ hA).
  - exact (weakening Σ Γ [vass (probe_name s) (probe_type A s)] _ _ wfΣ
      (probe_wf _ _ _ hA) ht).
Qed.

Lemma probe_conversion Γ A s (hA : typing Σ Γ A (tSort s)) t u :
  cumulSpec0 typing Σ Γ Conv t u A ->
  cumulSpec0 typing Σ (probe_context Γ A s) Conv (probe_term t) (probe_term u) (tSort sProp).
Proof.
  intro hc. eapply (cumul_App typing Σ _ Conv _ _ _ _ (probe_arg s) _ (tSort sProp) (probe_sort s)).
  - exact (probe_prod _ _ _ hA).
  - apply cumul_Refl. exact (probe_head _ _ _ hA).
  - exact (weakening_cumulSpec0_0 (Γ' := [vass (probe_name s) (probe_type A s)])
      (probe_wf _ _ _ hA) (typing_closed_context hA) hc).
Qed.

Lemma probe_normal Γ A s (hA : typing Σ Γ A (tSort s)) t n nA s' :
  deep_normal Σ Γ t n A nA s' ->
  deep_type Σ (probe_context Γ A s) (probe_term t) (probe_nf nA n) sProp.
Proof.
  intro hn.
  pose proof (hw := probe_wf _ _ _ hA).
  pose proof (ht := (deep_normal_typing _ _ _ _ _ _ hn).2).
  pose proof (hp := probe_typing _ _ _ hA _ ht).
  assert (hn' : deep_normal Σ (probe_context Γ A s) (lift0 1 t)
    (rename_nf (lift_renaming 1 0) n) (lift0 1 A)
    (rename_nf (lift_renaming 1 0) nA) s').
  { rw !lift_rename.
    exact (normal_derivation_rename hn _ _ (nren_weaken (Γ := Γ) (Ξ := [vass (probe_name s) (probe_type A s)]) hw)). }
  assert (wrel : whne Σ (probe_context Γ A s) (tRel 0)) by (apply dn_whne_rel; reflexivity).
  assert (wapp : whne Σ (probe_context Γ A s) (probe_term t))
    by (apply dn_whne_app; [exact wrel|reflexivity]).
  eapply dn_type_red.
  - eapply dn_red_type; [exact hp|apply dn_red_refl|now apply dn_whnf_ne|now apply cumul_Refl].
  - eapply dn_type_neutral with (s' := sProp) (S := Sort.super sProp).
    + exact hp.
    + exact wapp.
    + eapply dn_neutral_app with (na := probe_arg s) (s1 := s') (s2 := Sort.super sProp)
        (S := probe_sort s) (A := lift0 1 A) (B := tSort sProp).
      * exact wapp.
      * reflexivity.
      * eapply dn_neutral_rel with (decl := vass (probe_name s) (probe_type A s));
          [reflexivity|exact wrel|exact (probe_prod _ _ _ hA)].
      * exact (deep_normal_boundary _ _ _ _ _ _ _ hn').
      * assert (hw' : wf_local Σ (probe_context Γ A s ,, vass (probe_arg s) (lift0 1 A))).
        { constructor; [exact hw|].
          pose proof (hAl := weakening Σ Γ [vass (probe_name s) (probe_type A s)] _ _ wfΣ hw hA).
          exact (tt, (s; (hAl, conj I eq_refl))). }
        assert (hP : typing Σ (probe_context Γ A s ,, vass (probe_arg s) (lift0 1 A))
          (tSort sProp) (tSort (Sort.super sProp))) by (apply type_Sort; [exact hw'|exact I]).
        eapply dn_type_red.
        -- eapply dn_red_type; [exact hP|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl].
        -- apply dn_type_sort; [exact hP|apply normal_sort_eqb_refl].
      * exact hn'.
    + apply normal_sort_eqb_refl.
Qed.
End Probe.

Definition NormalComparisonComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ pb t u A n m nA nB s s',
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A nB s' ->
    cumulSpec0 typing Σ Γ pb t u A -> normal_form_eqb Σ n m = true.

Theorem normal_comparison_complete_of_types {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} (hType : DeepTypeComparisonComplete Σ) : NormalComparisonComplete Σ.
Proof.
  intros Γ pb t u A n m nA nB s s' ht hu hc.
  pose proof (hA := (deep_normal_typing _ _ _ _ _ _ ht).1).
  pose proof (nt := probe_normal _ _ _ hA _ _ _ _ ht).
  pose proof (nu := probe_normal _ _ _ hA _ _ _ _ hu).
  pose proof (cc := probe_conversion _ _ _ hA _ _
    (cumulSpec0_change_pb _ _ _ _ _ _ _ hc Conv)).
  pose proof (ee := hType _ _ _ _ _ _ nt nu cc).
  cbn [probe_nf normal_form_eqb] in ee. move/andP: ee => [_ ee].
  now rw (rename_nf_eqb _ _ _ _ (lift_renaming_injective 1)) in ee.
Qed.
