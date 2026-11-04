(* Distributed under the terms of the MIT license. *)
(** Typing the annotated abstractions and applications used by eliminators. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICConversionBoundary PCUICSubstitution
  PCUICWfUniverses PCUICClosedTyp PCUICCtxInst PCUICTelescopeWf PCUICContextSubst PCUICCaseInstantiation PCUICCases.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Set Default Goal Selector "!".

(** Telescope spine structure is independent of typing. *)
Lemma map_app_spine_tel_args tel s T σ args :
  #|args| = context_assumptions tel ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; intro hlen.
  - destruct args; [reflexivity|discriminate hlen].
  - cbn in hlen |- *. now apply ih.
  - destruct args as [|a args]; [discriminate hlen|].
    cbn in hlen |- *. f_equal. apply ih. lia.
Qed.

Lemma app_spine_tel_arguments telescope s ty values args substitution :
  make_context_subst telescope args values = Some substitution ->
  map aa_arg (app_spine_tel telescope s ty values args) = args.
Proof.
  intro made. apply map_app_spine_tel_args.
  exact (make_context_subst_assumption_count _ _ _ _ made).
Qed.

Lemma app_spine_tel_split outer inner s result values args substitution rest :
  make_context_subst outer args values = Some substitution ->
  app_spine_tel (outer ++ inner) s result values (args ++ rest) =
    app_spine_tel outer (it_sort_of_prod (List.rev inner) s)
      (it_mkProd_or_LetIn (List.rev inner) s result) values args ++
    app_spine_tel inner s result substitution rest.
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in values, args |- *.
  - destruct args; cbn [make_context_subst]; [|discriminate].
    intros [= <-]. reflexivity.
  - cbn [make_context_subst app app_spine_tel decl_body]. exact (ih _ _).
  - destruct args as [|arg args]; cbn [make_context_subst]; [discriminate|].
    intro made. cbn [app app_spine_tel decl_body decl_name decl_sort decl_type].
    rw List.rev_app_distr it_sort_of_prod_app it_mkProd_or_LetIn_app.
    f_equal. exact (ih _ _ made).
Qed.

(** The annotation selected after a complete telescope prefix records its
    substituted domain, remaining codomain and supplied argument. *)
Lemma app_spine_tel_selected_annotation before d after s result values args sub arg rest :
  make_context_subst before args values = Some sub ->
  d.(decl_body) = None ->
  nth_error (app_spine_tel (before ++ d :: after) s result values
    (args ++ arg :: rest)) #|args| =
  Some (mk_app_annot d.(decl_name) d.(decl_sort)
    (it_sort_of_prod (List.rev after) s) (subst sub 0 d.(decl_type))
    (subst sub 1 (it_mkProd_or_LetIn (List.rev after) s result)) arg).
Proof.
  intros made assumption.
  rw (app_spine_tel_split _ _ _ _ _ _ _ _ made).
  assert (count : #|app_spine_tel before (it_sort_of_prod (List.rev (d :: after)) s)
    (it_mkProd_or_LetIn (List.rev (d :: after)) s result) values args| = #|args|).
  { pose proof (f_equal (@List.length term)
      (app_spine_tel_arguments before (it_sort_of_prod (List.rev (d :: after)) s)
        (it_mkProd_or_LetIn (List.rev (d :: after)) s result) values args sub made)) as count.
    now rw length_map in count. }
  rw nth_error_app_ge; [lia|]. rw count Nat.sub_diag.
  cbn [app_spine_tel]. rw assumption. reflexivity.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section Spines.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma type_annotated_prod {Γ Δ T s} :
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ s T : tSort (it_sort_of_prod Δ s).
Proof using wfΣ gc gcc positivity_stable.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s |- *; cbn.
  - trivial.
  - intro hT. apply ih.
    pose proof (typing_wf_local hT) as hw.
    pose proof (typing_wf_sort wfΣ hT) as hs.
    eapply type_LetIn; [exact (All_local_env_tip hw).2| |exact hT].
    apply type_Sort; [exact hw|exact hs].
  - intro hT. apply ih.
    eapply type_Prod; [exact (All_local_env_tip (typing_wf_local hT)).2|exact hT].
Qed.

Lemma type_annotated_lambda {Γ Δ t T s} :
  Σ ;;; Γ ,,, Δ |- t : T -> Σ ;;; Γ ,,, Δ |- T : tSort s ->
  (Σ ;;; Γ |- it_mkLambda_or_LetIn Δ T s t
    : (it_type_of_lambda_or_LetIn Δ (T,s)).1) ×
  (Σ ;;; Γ |- (it_type_of_lambda_or_LetIn Δ (T,s)).1
    : tSort (it_type_of_lambda_or_LetIn Δ (T,s)).2).
Proof using wfΣ gc gcc positivity_stable.
  induction Δ as [|[na [b|] A sd] Δ ih] in t, T, s |- *; cbn.
  - auto.
  - intros ht hT. apply ih.
    + eapply type_LetIn; [exact (All_local_env_tip (typing_wf_local ht)).2|exact hT|exact ht].
    + exact (substitution_let hT).
  - intros ht hT. apply ih.
    + eapply type_Lambda; [exact (All_local_env_tip (typing_wf_local ht)).2|exact hT|exact ht].
    + eapply type_Prod; [exact (All_local_env_tip (typing_wf_local ht)).2|exact hT].
Qed.

Lemma cumul_annotated_prod {Γ Δ T T' s} :
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  Σ ;;; Γ ,,, Δ |- T' : tSort s ->
  cumulSpec0 typing Σ (Γ ,,, Δ) Conv T T' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv (it_mkProd_or_LetIn Δ s T)
    (it_mkProd_or_LetIn Δ s T') (tSort (it_sort_of_prod Δ s)).
Proof using wfΣ gc gcc positivity_stable.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, T', s |- *; cbn.
  - auto.
  - intros hT hT' hc.
    pose proof (hw := typing_wf_local hT).
    pose proof (hj := (All_local_env_tip hw).2).
    pose proof (hs := typing_wf_sort wfΣ hT).
    assert (hss : Σ ;;; Γ ,,, Δ ,, vdef na sd b A |- tSort s : tSort (Sort.super s))
      by now apply type_Sort.
    assert (hss' : Σ ;;; Γ ,,, Δ ,, vdef na sd b A |- tSort (Sort.super s)
      : tSort (Sort.super (Sort.super s)))
      by (apply type_Sort; [exact hw|now apply wf_sort_super']).
    apply ih.
    + eapply type_LetIn; eassumption.
    + eapply type_LetIn; eassumption.
    + eapply cumul_LetIn;
        [reflexivity|apply compare_sort_refl
        |exact (typing_wf_sort wfΣ (unlift_TypUniv hj))|exact hj| | | |exact hc].
      * apply cumul_Refl. exact (unlift_TermTyp hj).
      * apply cumul_Refl. exact (unlift_TypUniv hj).
      * apply cumul_Refl. exact hss.
  - intros hT hT' hc.
    pose proof (hj := (All_local_env_tip (typing_wf_local hT)).2).
    apply ih.
    + now eapply type_Prod.
    + now eapply type_Prod.
    + eapply cumul_Prod;
        [reflexivity|apply compare_sort_refl
        |exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
        |apply compare_sort_refl|exact (typing_wf_sort wfΣ hT)
        |exact hj| |exact hc].
      apply cumul_Refl. exact (unlift_TypUniv hj).
Qed.

Lemma annotated_lambda_sort Δ T s :
  (it_type_of_lambda_or_LetIn Δ (T,s)).2 = it_sort_of_prod Δ s.
Proof using Type.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s |- *; cbn; auto.
Qed.

Lemma annotated_lambda_type_prod {Γ Δ T s} :
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  cumulSpec0 typing Σ Γ Conv (it_type_of_lambda_or_LetIn Δ (T,s)).1
    (it_mkProd_or_LetIn Δ s T) (tSort (it_sort_of_prod Δ s)).
Proof using wfΣ gc gcc positivity_stable.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s |- *; cbn.
  - intro ht. now apply cumul_Refl.
  - intro hT.
    pose proof (hw := typing_wf_local hT).
    pose proof (hj := (All_local_env_tip hw).2).
    pose proof (hs := typing_wf_sort wfΣ hT).
    pose proof (hsub := substitution_let hT).
    assert (hraw : Σ ;;; Γ ,,, Δ |- tLetIn na sd b A T (tSort s) : tSort s).
    { eapply type_LetIn; [exact hj| |exact hT]. now apply type_Sort. }
    eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local (type_annotated_prod (Γ := Γ) (Δ := vdef na sd b A :: Δ) hT)))| |].
    + exact (ih _ _ hsub).
    + apply (cumul_annotated_prod (Δ := Δ) (T := T{0 := b})
        (T' := tLetIn na sd b A T (tSort s)) (s := s)); [exact hsub|exact hraw|].
      apply cumul_Sym. eapply cumul_zeta; [exact hj|exact hT|].
      now apply type_Sort.
  - intro hT. apply ih.
    eapply type_Prod; [exact (All_local_env_tip (typing_wf_local hT)).2|exact hT].
Qed.

Lemma type_annotated_lambda_prod {Γ Δ t T s} :
  Σ ;;; Γ ,,, Δ |- t : T -> Σ ;;; Γ ,,, Δ |- T : tSort s ->
  Σ ;;; Γ |- it_mkLambda_or_LetIn Δ T s t : it_mkProd_or_LetIn Δ s T.
Proof using wfΣ gc gcc positivity_stable.
  intros ht hT.
  eapply type_Cumul; [exact (type_annotated_lambda ht hT).1| |].
  - exact (type_annotated_prod hT).
  - exact (annotated_lambda_type_prod hT).
Qed.

Lemma annotated_prod_decl {Γ na sA sB A B U} :
  Σ ;;; Γ |- tProd na sA sB A B : U ->
  lift_typing typing Σ Γ (j_vass_s na A sA).
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

Lemma annotated_let_body {Γ na sd b A t T U} :
  Σ ;;; Γ |- tLetIn na sd b A t T : U ->
  lift_typing typing Σ Γ (Judge (Some b) A (Some sd) (Some na.(binder_relevance))) ×
  (Σ ;;; Γ ,, vdef na sd b A |- t : T).
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

Lemma annotated_app_head {Γ na sA sB A B f a U} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  Σ ;;; Γ |- f : tProd na sA sB A B.
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

Lemma annotated_app_argument {Γ na sA sB A B f a U} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U -> Σ ;;; Γ |- a : A.
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

Lemma annotated_mkApps_head {Γ args f T} :
  Σ ;;; Γ |- mkApps f args : T -> ∑ U, Σ ;;; Γ |- f : U.
Proof using Type.
  induction args as [|a args ih] in f, T |- *; intro ht.
  - now exists T.
  - cbn in ht. destruct (ih _ _ ht) as [U hU].
    eexists. exact (annotated_app_head hU).
Qed.

(** The annotations also let us recover the telescope walk from a typed
    application. This avoids an injectivity argument for the head's type. *)
Lemma ctx_inst_of_app_spine_tel {Γ tel} :
  forall σ args f s T U,
  #|args| = context_assumptions tel ->
  Σ ;;; Γ |- mkApps f (app_spine_tel tel s T σ args) : U ->
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel).
Proof using Type.
  induction tel as [|[na [b|] A sd] tel ih]; intros σ args f s T U hlen ht.
  - destruct args; [constructor|discriminate hlen].
  - rw subst_telescope_cons. cbn in hlen |- *. constructor.
    rw -(subst_app_telescope [subst0 σ b] σ 0 tel).
    eapply ih; [exact hlen|exact ht].
  - destruct args as [|a args]; [discriminate hlen|].
    cbn in ht, hlen. rw subst_telescope_cons. cbn.
    constructor.
    + destruct (annotated_mkApps_head ht) as [V hV].
      exact (annotated_app_argument hV).
    + rw -(subst_app_telescope [a] σ 0 tel).
      eapply ih; [lia|exact ht].
Qed.

Lemma ctx_inst_of_app_spine {Γ Δ args f s T U} :
  #|args| = context_assumptions Δ ->
  Σ ;;; Γ |- mkApps f (app_spine Δ s T args) : U ->
  ctx_inst (typing Σ) Γ args (List.rev Δ).
Proof using Type.
  intros hlen ht.
  pose proof (h := ctx_inst_of_app_spine_tel (Γ := Γ) (tel := List.rev Δ) [] args f s T U).
  rw subst_telescope_empty context_assumptions_rev in h.
  exact (h hlen ht).
Qed.

Lemma type_app_spine_tel Γ tel :
  forall s T σ args f U,
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
  Σ ;;; Γ |- f : subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) ->
  Σ ;;; Γ |- subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) : U ->
  ∑ τ, make_context_subst tel args σ = Some τ ×
    (Σ ;;; Γ |- mkApps f (app_spine_tel tel s T σ args) : subst0 τ T).
Proof using wfΣ gc gcc positivity_stable.
  induction tel as [|[na [b|] A sd] tel ih]; intros s T σ args f U hc hf hP.
  - cbn in hc. depelim hc. exists σ. split; [reflexivity|exact hf].
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn [List.rev] in hf, hP.
    rw it_mkProd_or_LetIn_app in hf. rw it_mkProd_or_LetIn_app in hP.
    cbn in hf, hP.
    destruct (annotated_let_body hP) as [hj hB].
    pose proof (hB' := substitution_let hB).
    assert (hfn : Σ ;;; Γ |- f :
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ b}).
    { eapply type_Cumul; [exact hf|exact hB'|].
      eapply cumul_zeta; [exact hj|exact hB|].
      apply type_Sort; [exact (typing_wf_local hB)|exact (typing_wf_sort wfΣ hB)]. }
    rw /subst1 -(subst_app_simpl [subst0 σ b] σ 0) in hfn.
    change (Σ ;;; Γ |- (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
      {0 := subst0 σ b} : tSort (it_sort_of_prod (List.rev tel) s)) in hB'.
    rw /subst1 -(subst_app_simpl [subst0 σ b] σ 0) in hB'.
    rw -(subst_app_telescope [subst0 σ b] σ 0 tel) in hc.
    destruct (ih s T _ _ f _ hc hfn hB') as [τ [hτ ht]].
    exists τ. split; [exact hτ|exact ht].
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn [List.rev] in hf, hP.
    rw it_mkProd_or_LetIn_app in hf. rw it_mkProd_or_LetIn_app in hP.
    cbn in hf, hP.
    pose proof (hj := annotated_prod_decl hP).
    pose proof (hB := inversion_Prod_codom hP).
    pose proof (hB' := substitution0 hB t0).
    assert (hfn : Σ ;;; Γ |-
      tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i
      : (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := i}).
    { eapply type_App; eassumption. }
    rw /subst1 -(subst_app_simpl [i] σ 0) in hfn.
    change (Σ ;;; Γ |- (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
      {0 := i} : tSort (it_sort_of_prod (List.rev tel) s)) in hB'.
    rw /subst1 -(subst_app_simpl [i] σ 0) in hB'.
    rw -(subst_app_telescope [i] σ 0 tel) in hc.
    destruct (ih s T _ _ _ _ hc hfn hB') as [τ [hτ ht]].
    exists τ. split; [exact hτ|exact ht].
Qed.

(** Congruence for the application built by a telescope walk.  Let entries
    change the residual type without consuming an argument. *)
Lemma cumul_app_spine_tel Γ tel :
  forall s T σ args f f' U,
  ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
  Σ ;;; Γ |- f : subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) ->
  Σ ;;; Γ |- f' : subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) ->
  Σ ;;; Γ |- subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) : U ->
  cumulSpec0 typing Σ Γ Conv f f'
    (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) ->
  ∑ τ, make_context_subst tel args σ = Some τ ×
    cumulSpec0 typing Σ Γ Conv
      (mkApps f (app_spine_tel tel s T σ args))
      (mkApps f' (app_spine_tel tel s T σ args)) (subst0 τ T).
Proof using wfΣ gc gcc positivity_stable.
  induction tel as [|[na [b|] A sd] tel ih]; intros s T σ args f f' U hc hf hf' hP he.
  - cbn in hc. depelim hc. exists σ. split; [reflexivity|exact he].
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn [List.rev] in hf, hf', hP, he.
    rw it_mkProd_or_LetIn_app in hf, hf', hP, he. cbn in hf, hf', hP, he.
    destruct (annotated_let_body hP) as [hj hB].
    pose proof (hB' := substitution_let hB).
    assert (hz : cumulSpec0 typing Σ Γ Conv
      (tLetIn na sd (subst0 σ b) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
        (tSort (it_sort_of_prod (List.rev tel) s)))
      ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ b})
      (tSort (it_sort_of_prod (List.rev tel) s))).
    { eapply cumul_zeta; [exact hj|exact hB|].
      apply type_Sort; [exact (typing_wf_local hB)|exact (typing_wf_sort wfΣ hB)]. }
    destruct (conv_boundary_Cumul (hf, hf') hB' hz) as [hfn hfn'].
    assert (hen : cumulSpec0 typing Σ Γ Conv f f'
      ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := subst0 σ b}))
      by (eapply cumul_Cumul; eassumption).
    change (Σ ;;; Γ |- (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
      {0 := subst0 σ b} : tSort (it_sort_of_prod (List.rev tel) s)) in hB'.
    rw /subst1 -(subst_app_simpl [subst0 σ b] σ 0) in hfn, hfn', hen, hB'.
    rw -(subst_app_telescope [subst0 σ b] σ 0 tel) in hc.
    exact (ih s T _ _ f f' _ hc hfn hfn' hB' hen).
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn [List.rev] in hf, hf', hP, he.
    rw it_mkProd_or_LetIn_app in hf, hf', hP, he. cbn in hf, hf', hP, he.
    pose proof (hj := annotated_prod_decl hP).
    pose proof (hB := inversion_Prod_codom hP).
    pose proof (hB' := substitution0 hB t0).
    assert (hfn : Σ ;;; Γ |-
      tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i
      : (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := i})
      by (eapply type_App; eassumption).
    assert (hfn' : Σ ;;; Γ |-
      tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f' i
      : (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := i})
      by (eapply type_App; eassumption).
    assert (hen : cumulSpec0 typing Σ Γ Conv
      (tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i)
      (tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f' i)
      ((subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)){0 := i})).
    { eapply cumul_App;
        [reflexivity|apply compare_sort_refl
        |exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
        |apply compare_sort_refl|exact (typing_wf_sort wfΣ hB')
        |exact hj| | |exact he|].
      - apply cumul_Refl. exact (unlift_TypUniv hj).
      - now apply cumul_Refl.
      - now apply cumul_Refl. }
    change (Σ ;;; Γ |- (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
      {0 := i} : tSort (it_sort_of_prod (List.rev tel) s)) in hB'.
    rw /subst1 -(subst_app_simpl [i] σ 0) in hfn, hfn', hen, hB'.
    rw -(subst_app_telescope [i] σ 0 tel) in hc.
    exact (ih s T _ _ _ _ _ hc hfn hfn' hB' hen).
Qed.

Lemma type_app_spine_sort {Γ Δ args f s ps U} :
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  Σ ;;; Γ |- f : it_mkProd_or_LetIn Δ s (tSort ps) ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ s (tSort ps) : U ->
  Σ ;;; Γ |- mkApps f (app_spine Δ s (tSort ps) args) : tSort ps.
Proof using wfΣ gc gcc positivity_stable.
  intros hc hf hP.
  pose proof (h := type_app_spine_tel Γ (List.rev Δ) s (tSort ps) [] args f U).
  rw List.rev_involutive subst_telescope_empty !subst_empty in h.
  destruct (h hc hf hP) as [τ [hτ ht]]. exact ht.
Qed.

(** A telescope application can return a type from the ambient context.
    Lifting that type past the telescope makes the result independent of
    its arguments, including arguments for let-bound declarations. *)
Lemma type_app_spine_constant {Γ Δ args f X s U} :
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  Σ ;;; Γ |- f : it_mkProd_or_LetIn Δ s (lift0 #|Δ| X) ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ s (lift0 #|Δ| X) : U ->
  Σ ;;; Γ |- mkApps f (app_spine Δ s (lift0 #|Δ| X) args) : X.
Proof using wfΣ gc gcc positivity_stable.
  intros walk typed sorted.
  pose proof (type_app_spine_tel Γ (List.rev Δ) s (lift0 #|Δ| X) [] args f U) as applySpine.
  rw List.rev_involutive subst_telescope_empty !subst_empty in applySpine.
  destruct (applySpine walk typed sorted) as [τ [made result]].
  pose proof (make_context_subst_length _ _ _ _ made) as lengthSubstitution.
  rw List.length_rev Nat.add_0_r in lengthSubstitution.
  now rw (simpl_subst_k τ X 0 #|Δ| (eq_sym lengthSubstitution)) in result.
Qed.

Lemma case_type_sorting {Γ ci p c indices ps md id} :
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p) ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- case_type (case_predicate_context ci.(ci_ind) md id p) p indices c : tSort ps.
Proof using wfΣ gc gcc positivity_stable.
  intros hd hret hside hc.
  pose proof (hci := case_predicate_ctx_inst (typing_wf_local hc) hd hside hc).
  assert (he : p.(psort) = ps) by (destruct hside; assumption).
  assert (hss : Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) md id p |-
    tSort ps : tSort (Sort.super ps)).
  { apply type_Sort; [exact (typing_wf_local hret)|exact (typing_wf_sort wfΣ hret)]. }
  unfold case_type, case_motive. rw he.
  eapply type_app_spine_sort; [exact hci| |].
  - exact (type_annotated_lambda_prod hret hss).
  - exact (type_annotated_prod hss).
Qed.

End Spines.

End AbstractPositivity.

Set Default Goal Selector "!".
