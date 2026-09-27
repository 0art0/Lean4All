(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICClosedTyp
  PCUICValidity PCUICValidityFull PCUICWfUniverses PCUICSubstitution
  PCUICConvCheck PCUICConvCheckSound PCUICIndSpine PCUICRecordEta.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma All3_app_intro {A B C} {P : A -> B -> C -> Type}
    {xs ys zs xs' ys' zs'} :
  All3 P xs ys zs -> All3 P xs' ys' zs' ->
  All3 P (xs ++ xs') (ys ++ ys') (zs ++ zs').
Proof. induction 1; intro h; cbn; [exact h|constructor; auto]. Qed.

Section TelescopeSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Let gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).

(** Declarative congruence along a typed telescope, including let entries.
    The left argument typings are conditional on their types being sorted;
    the walk obtains those sortings from validity of its current head.
    No algorithmic soundness or specification-validity assumption is used. *)
Lemma prod_telescope_conv_spine Γ T args typs U
    (sp : prod_telescope (Σ := Σ) Γ T args typs U) :
  forall f args',
    typing Σ Γ f T ->
    All2 (fun a A => (∑ s, typing Σ Γ A (tSort s)) -> typing Σ Γ a A) args typs ->
    All3 (fun a a' A => cumulSpec0 typing Σ Γ Conv a a' A) args args' typs ->
    conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      (typing Σ) Γ T args args' U.
Proof.
  induction sp as [T|na A B a args typs U sp IH|na a A T s args typs U hj hT sp IH].
  - intros f args' hf ha hc. depelim hc. apply cs_nil.
  - intros f args' hf ha hc. depelim ha. depelim hc.
    destruct (validity_mod gv hf) as [_ [s [hP _]]]. cbn in hP.
    pose proof (t (inversion_Prod_dom hP)) as ht.
    eapply cs_cons; [exact hP|eassumption|].
    eapply IH; [|exact ha|exact hc].
    exact (type_App Σ Γ f na A B s a hP hf ht).
  - intros f args' hf ha hc.
    assert (hsub : typing Σ Γ (T {0 := a}) (tSort s))
      by exact (substitution_let hT).
    assert (hz : cumulSpec0 typing Σ Γ Conv (tLetIn na a A T) (T {0 := a}) (tSort s)).
    { eapply cumul_zeta with (B := tSort s); [exact hj|exact hT|].
      exact (type_Sort Σ _ s (typing_wf_local hT) (typing_wf_sort wfΣ hT)). }
    eapply cs_let; [exact (type_LetIn_sort hj hT)|exact hsub|].
    eapply IH; [|exact ha|exact hc].
    eapply type_Cumul; [exact hf|exact hsub|now apply spec_conv_pb].
Qed.

(** The same generic spine now serves the record proof and the inductive
    comparison rules. In particular, let entries need no separate traversal
    in the application-congruence proof. *)
Lemma cumulSpec_mkApps_telescope Γ T args typs U
    (sp : prod_telescope (Σ := Σ) Γ T args typs U) :
  forall f g args',
    typing Σ Γ f T ->
    All2 (fun a A => (∑ s, typing Σ Γ A (tSort s)) -> typing Σ Γ a A) args typs ->
    All3 (fun a a' A => cumulSpec0 typing Σ Γ Conv a a' A) args args' typs ->
    cumulSpec0 typing Σ Γ Conv f g T ->
    cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g args') U.
Proof.
  intros f g args' hf ha hc hfg.
  exact (cumul_spine_App (prod_telescope_conv_spine _ _ _ _ _ sp f args' hf ha hc)
    f g hfg).
Qed.

(** The only declaration-shape premises still needed for this record proof.
    Inductive-spine inversion is already proved from validity. *)
Context (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ).

Lemma eta_record_cumul_pairwise Γ pb t u p mdecl idecl cdecl pdecl univ args :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  typing Σ Γ t (mkApps (tInd p.(proj_ind) univ) args) ->
  typing Σ Γ u (mkApps (tInd p.(proj_ind) univ) args) ->
  Alli (fun i pd => cumulSpec0 typing Σ Γ Conv
    (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
    (tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
    (subst0 (t :: List.rev args) pd.(proj_type)@[univ])) 0 idecl.(ind_projs) ->
  cumulSpec0 typing Σ Γ pb t u (mkApps (tInd p.(proj_ind) univ) args).
Proof.
  intros hd hlen ht hu hproj.
  pose proof (@PCUICIndSpine.ind_spine_inversion cf Σ wfΣ gv
    Γ p.(proj_ind) univ args mdecl idecl t (proj1 (proj1 hd)) ht) as [hcu _].
  destruct (hParams Γ p mdecl idecl cdecl pdecl univ args t hd hlen ht)
    as [ptys [T [hpar hargs]]].
  pose proof (hProjs Γ p mdecl idecl cdecl pdecl univ args t ptys T
    hd hlen ht hpar) as hfields.
  eapply cumul_η_record; [exact hd|exact ht|exact hu|].
  eapply cumulSpec_mkApps_telescope with (sp := prod_telescope_app hpar hfields).
  - exact (type_Construct Σ Γ p.(proj_ind) 0 univ mdecl idecl cdecl
      (typing_wf_local ht) (proj1 hd) hcu).
  - apply All2_app.
    + eapply All2_impl; [exact hargs|]. intros ? ? h _. exact h.
    + exact (type_projections hd hlen ht).
  - apply All3_app_intro.
    + clear -hargs. induction hargs; constructor; auto. now apply cumul_Refl.
    + exact (Alli_mapi_rec_All3 hproj).
  - apply cumul_Refl.
    exact (type_Construct Σ Γ p.(proj_ind) 0 univ mdecl idecl cdecl
      (typing_wf_local ht) (proj1 hd) hcu).
Qed.
End TelescopeSoundness.
