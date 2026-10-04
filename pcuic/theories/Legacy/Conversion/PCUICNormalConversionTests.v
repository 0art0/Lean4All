(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICNormalReduction PCUICNormalSound
  PCUICNormalInjectivity PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition ambiguity_binder : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition ambiguity_family_type (s : sort) :=
  tProd ambiguity_binder (tSort sSProp) (tSort s).
Definition ambiguity_type (f p : nat) :=
  tProd ambiguity_binder (tApp (tRel f) (tRel p)) (tSort sSProp).
Definition ambiguity_form (f p : nat) (s : sort) :=
  nfProd Relevant
    (nfApp (nfRel f) (nfSort sSProp) (nfSort s) (nfRel p)) (nfSort sSProp).

Section Conversion.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.
Context (wfΓ : wf_local Σ Γ).

Local Lemma prop_binder :
  lift_typing typing Σ Γ (j_vass_s ambiguity_binder (tSort sSProp) (Sort.super sSProp)).
Proof.
  split; [exact tt|]. exists (Sort.super sSProp). split.
  - apply type_Sort; [exact wfΓ|exact I].
  - split; reflexivity.
Qed.

Local Lemma prop_context : wf_local Σ (Γ ,, vass ambiguity_binder (tSort sSProp)).
Proof.
  constructor; [exact wfΓ|]. split; [exact tt|].
  exists (Sort.super sSProp). split.
  - apply type_Sort; [exact wfΓ|exact I].
  - split; [exact I|reflexivity].
Qed.

Lemma ambiguity_family_sorted s : wf_sort Σ s ->
  typing Σ Γ (ambiguity_family_type s)
    (tSort (Sort.sort_of_product (Sort.super sSProp) (Sort.super s))).
Proof.
  intro ws. apply type_Prod; [exact prop_binder|].
  apply type_Sort; [exact prop_context|exact ws].
Qed.

(** Reassigning a neutral family requires equal universe levels. *)
Lemma ambiguity_family_conversion lo hi f :
  wf_sort Σ lo -> wf_sort Σ hi -> eq_sort Σ lo hi ->
  typing Σ Γ f (ambiguity_family_type lo) ->
  typing Σ Γ f (ambiguity_family_type hi).
Proof.
  intros wl wh le hf.
  eapply type_Cumul; [exact hf|exact (ambiguity_family_sorted hi wh)|].
  eapply cumul_Prod; [reflexivity|exact prop_binder| |].
  - apply cumul_Refl, type_Sort; [exact wfΓ|exact I].
  - apply cumul_Sort; [exact prop_context|exact wl|exact wh|exact le].
Qed.

Local Lemma sort_deep s (ws : wf_sort Σ s) :
  deep_type Σ Γ (tSort s) (nfSort s) (Sort.super s).
Proof.
  eapply dn_type_red; [|eapply dn_type_sort; [now apply type_Sort|apply normal_sort_eqb_refl]].
  apply dn_red_type; [now apply type_Sort|apply dn_red_refl|apply dn_whnf_sort|].
  apply cumul_Refl. now apply type_Sort.
Qed.

Local Lemma proposition_variable_normal p na :
  nth_error Γ p = Some (vass na (tSort sSProp)) -> whne Σ Γ (tRel p) ->
  deep_normal Σ Γ (tRel p) (nfRel p) (tSort sSProp) (nfSort sSProp) (Sort.super sSProp).
Proof.
  intros hdecl wp.
  assert (hProp : typing Σ Γ (tSort sSProp) (tSort (Sort.super sSProp)))
    by (apply type_Sort; [exact wfΓ|exact I]).
  assert (hp : typing Σ Γ (tRel p) (tSort sSProp))
    by exact (type_Rel Σ Γ p _ wfΓ hdecl).
  pose proof (dn_neutral_rel Σ Γ p _ (Sort.super sSProp) hdecl wp hProp) as hne.
  cbn [decl_type lift] in hne.
  eapply dn_normal_red with (A' := tSort sSProp) (t' := tRel p).
  - apply dn_red_type; [exact hProp|apply dn_red_refl|apply dn_whnf_sort|].
    now apply cumul_Refl.
  - apply dn_red_term; [exact hProp|exact hp|apply dn_red_refl| |].
    + now apply dn_whnf_ne.
    + now apply cumul_Refl.
  - eapply dn_normal_neutral.
    + exact hp.
    + eapply dn_type_sort; [exact hProp|apply normal_sort_eqb_refl].
    + exact I.
    + intros i u args md id e hd.
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [eh _]. discriminate eh.
    + exact hne.
    + exact (sort_deep sSProp I).
    + apply normal_form_eqb_refl.
  - reflexivity.
Qed.

(** The application [f p] has its type INFERRED from the declaration of
    [f]: the codomain sort [s0] is what the normal form records, whatever
    sort [s] identified with it the application is normalized at. *)
Lemma ambiguity_application_normal f p s s0 na na' :
  wf_sort Σ s -> wf_sort Σ s0 -> normal_sort_eqb Σ s s0 = true ->
  nth_error Γ f = Some (vass na (ambiguity_family_type s0)) ->
  nth_error Γ p = Some (vass na' (tSort sSProp)) ->
  whne Σ Γ (tRel f) -> whne Σ Γ (tRel p) ->
  deep_type Σ Γ (tApp (tRel f) (tRel p))
    (nfApp (nfRel f) (nfSort sSProp) (nfSort s0) (nfRel p)) s.
Proof.
  intros ws ws0 es hfdecl hpdecl wf wp.
  pose proof (ambiguity_family_sorted s0 ws0) as hPi.
  assert (hf : typing Σ Γ (tRel f) (ambiguity_family_type s0))
    by exact (type_Rel Σ Γ f _ wfΓ hfdecl).
  assert (hp : typing Σ Γ (tRel p) (tSort sSProp))
    by exact (type_Rel Σ Γ p _ wfΓ hpdecl).
  assert (ht0 : typing Σ Γ (tApp (tRel f) (tRel p)) (tSort s0)).
  { exact (type_App Σ Γ (tRel f) ambiguity_binder (tSort sSProp) (tSort s0)
      _ (tRel p) hPi hf hp). }
  assert (ht : typing Σ Γ (tApp (tRel f) (tRel p)) (tSort s)).
  { eapply type_Cumul; [exact ht0|now apply type_Sort|].
    apply cumul_Sort; [exact wfΓ|exact ws0|exact ws|].
    apply normal_sort_eqb_spec in es. now symmetry. }
  assert (wt : whne Σ Γ (tApp (tRel f) (tRel p)))
    by (apply dn_whne_app; [exact wf|reflexivity]).
  pose proof (dn_neutral_rel Σ Γ f _
    (Sort.sort_of_product (Sort.super sSProp) (Sort.super s0)) hfdecl wf hPi) as hnf.
  cbn [decl_type lift] in hnf. change (lift 0 (S f) (tSort s0)) with (tSort s0) in hnf.
  eapply dn_type_red.
  - apply dn_red_type; [exact ht|apply dn_red_refl|now apply dn_whnf_ne|].
    now apply cumul_Refl.
  - eapply dn_type_neutral; [exact ht|exact wt| |exact es].
    change (tSort s0) with ((tSort s0) {0 := tRel p}).
    eapply dn_neutral_app with (na := ambiguity_binder)
      (A := tSort sSProp) (B := tSort s0) (s1 := Sort.super sSProp).
    + exact wt.
    + reflexivity.
    + exact hnf.
    + exact (sort_deep sSProp I).
    + eapply dn_type_red.
      * apply dn_red_type; [|apply dn_red_refl|apply dn_whnf_sort|].
        -- apply type_Sort; [exact prop_context|exact ws0].
        -- apply cumul_Refl, type_Sort; [exact prop_context|exact ws0].
      * eapply dn_type_sort; [apply type_Sort; [exact prop_context|exact ws0]|].
        apply normal_sort_eqb_refl.
    + exact (proposition_variable_normal p na' hpdecl wp).
Qed.
End Conversion.

(** The former cumulativity counterexample, with the legal conversion
    premise. The family [f] is declared at [lo]; the product normalizes at
    the sort its components compute, and its application annotation records
    the declared codomain sort. *)
Theorem ambiguity_product_normal_form {cf : checker_flags} {Σ : global_env_ext}
    {Γ : context} (wfΓ : wf_local Σ Γ) (lo : Universe.t) f p na na' :
  wf_sort Σ (sType lo) ->
  nth_error Γ f = Some (vass na (ambiguity_family_type (sType lo))) ->
  nth_error Γ p = Some (vass na' (tSort sSProp)) ->
  whne Σ Γ (tRel f) -> whne Σ Γ (tRel p) ->
  let S := Sort.sort_of_product (sType lo) (Sort.super sSProp) in
  deep_type_whnf Σ Γ (ambiguity_type f p) (ambiguity_form f p (sType lo)) S.
Proof.
  intros wl hfdecl hpdecl wf wp S.
  pose proof (ambiguity_application_normal wfΓ f p (sType lo) (sType lo) na na'
    wl wl (normal_sort_eqb_refl _ _) hfdecl hpdecl wf wp) as nl.
  pose proof (deep_type_typing _ _ _ _ _ nl) as hApp.
  assert (hj : lift_typing typing Σ Γ
    (j_vass_s ambiguity_binder (tApp (tRel f) (tRel p)) (sType lo))).
  { exact (tt, existT _ (sType lo) (hApp, conj eq_refl eq_refl)). }
  assert (wfP : wf_local Σ (Γ ,, vass ambiguity_binder (tApp (tRel f) (tRel p)))).
  { constructor; [exact wfΓ|]. exact (tt, existT _ (sType lo) (hApp, conj I eq_refl)). }
  assert (hProp : typing Σ (Γ ,, vass ambiguity_binder (tApp (tRel f) (tRel p)))
    (tSort sSProp) (tSort (Sort.super sSProp))) by (apply type_Sort; [exact wfP|exact I]).
  pose proof (type_Prod Σ Γ ambiguity_binder _ _ _ _ hj hProp) as hP.
  pose proof (sort_deep wfP sSProp I) as nProp.
  eapply dn_type_prod; [exact hP|apply normal_sort_eqb_refl|exact nl|exact nProp].
Qed.

Lemma ambiguity_forms_equal phi f p lo hi :
  eq_sort phi lo hi ->
  normal_form_eqb phi (ambiguity_form f p lo) (ambiguity_form f p hi) = true.
Proof.
  intro e. unfold ambiguity_form. cbn [normal_form_eqb].
  assert (es : normal_sort_eqb phi sSProp sSProp = true)
    by (apply normal_sort_eqb_spec; reflexivity).
  assert (ed : normal_sort_eqb phi lo hi = true)
    by (now apply normal_sort_eqb_spec).
  rw !eqb_refl es ed. reflexivity.
Qed.

(** The legacy [Cumul] tag cannot reintroduce a universe increase through
    transitivity or a change of assigned type. This uses exactly the intended
    type-constructor injectivity assumption, with no normalization premise. *)
Theorem strict_universe_conversion_impossible {cf : checker_flags}
    {Σ : global_env_ext} (hInj : DeepTypeCtorInjStatement Σ)
    {Γ : context} (wfΓ : wf_local Σ Γ) pb lo hi S :
  wf_sort Σ lo -> wf_sort Σ hi -> ~ eq_sort Σ lo hi ->
  cumulSpec0 typing Σ Γ pb (tSort lo) (tSort hi) (tSort S) -> False.
Proof.
  intros wl wh ne h. apply ne.
  apply (deep_sort_agreement (Γ := Γ) (pb := Conv)).
  apply (hInj Γ Conv _ _ (Sort.super lo) (Sort.super hi) S).
  - apply dn_whnf_sort.
  - apply dn_whnf_sort.
  - now apply type_Sort.
  - now apply type_Sort.
  - eapply cumulSpec0_change_pb. exact h.
Qed.
