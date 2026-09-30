(* Distributed under the terms of the MIT license. *)
(** Conversion of annotated telescope applications to substitution. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICEndpointTyping
  PCUICSubstitution PCUICSubslet PCUICCtxInst PCUICContextSubst
  PCUICInstConv PCUICSigmaCalculus PCUICClosedTyp PCUICWfUniverses
  PCUICCases PCUICCaseInstantiation PCUICSubstCongr PCUICContextConversionTyp
  PCUICUnivSubstitutionConv PCUICEquality.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Lemma subst_annotated_lambda σ k Δ T s t :
  subst σ k (it_mkLambda_or_LetIn Δ T s t) =
  it_mkLambda_or_LetIn (subst_context σ k Δ)
    (subst σ (#|Δ| + k) T) s (subst σ (#|Δ| + k) t).
Proof.
  rw subst_inst' inst_it_mkLambda_or_LetIn -subst_context_inst_context.
  now rw -!Upn_Upn -!subst_inst'.
Qed.

Section BetaStep.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_beta_step {Γ Δ na sd A t T s a} :
  Σ ;;; (Γ ,, vass na sd A) ,,, Δ |- t : T ->
  Σ ;;; (Γ ,, vass na sd A) ,,, Δ |- T : tSort s ->
  Σ ;;; Γ |- a : A ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sd (it_sort_of_prod Δ s) A (it_mkProd_or_LetIn Δ s T)
      (it_mkLambda_or_LetIn (Δ ++ [vass na sd A]) T s t) a)
    ((it_mkLambda_or_LetIn Δ T s t){0 := a})
    ((it_mkProd_or_LetIn Δ s T){0 := a}).
Proof using wfΣ.
  intros ht hT ha.
  pose proof (hw := typing_wf_local ht).
  pose proof (hwd := (All_local_env_app_inv hw).1).
  pose proof (hj := (All_local_env_tip hwd).2).
  pose proof (hP := type_annotated_prod hT).
  destruct (type_annotated_lambda ht hT) as [hL hC].
  rw annotated_lambda_sort in hC.
  pose proof (hCP := annotated_lambda_type_prod hT).
  pose proof (hPa := substitution0 hP ha).
  pose proof (hCPa := substitution_cumulSpec0_0 (subslet_ass_tip ha) hwd hCP).
  assert (hfun : Σ ;;; Γ |- it_mkLambda_or_LetIn (Δ ++ [vass na sd A]) T s t
    : tProd na sd (it_sort_of_prod Δ s) A (it_mkProd_or_LetIn Δ s T)).
  { assert (ht' : Σ ;;; Γ ,,, (Δ ++ [vass na sd A]) |- t : T).
    { rw /app_context /snoc -app_assoc. exact ht. }
    assert (hT' : Σ ;;; Γ ,,, (Δ ++ [vass na sd A]) |- T : tSort s).
    { rw /app_context /snoc -app_assoc. exact hT. }
    pose proof (hh := type_annotated_lambda_prod ht' hT').
    now rw it_mkProd_or_LetIn_app in hh. }
  rw it_mkLambda_or_LetIn_app /= annotated_lambda_sort in hfun |- *.
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local ha))| |].
  - eapply cumul_App;
      [reflexivity|apply compare_sort_refl
      |exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
      |apply compare_sort_refl|exact (typing_wf_sort wfΣ hP)
      |exact hj| | | |].
    + apply cumul_Refl. exact (unlift_TypUniv hj).
    + apply cumul_Sym. exact hCP.
    + apply cumul_Refl. exact hfun.
    + now apply cumul_Refl.
  - eapply cumul_Cumul; [|exact hPa|exact hCPa].
    eapply cumul_beta; eassumption.
Qed.

End BetaStep.

Lemma subst_annotated_lambda_type σ k Δ T s :
  it_type_of_lambda_or_LetIn (subst_context σ k Δ)
    (subst σ (#|Δ| + k) T, s) =
  (subst σ k (it_type_of_lambda_or_LetIn Δ (T,s)).1,
    (it_type_of_lambda_or_LetIn Δ (T,s)).2).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s |- *; cbn.
  - reflexivity.
  - rw subst_context_snoc /= /subst_decl /map_decl /type_of_lambda_or_LetIn /=.
    pose proof (distr_subst σ [b] T (#|Δ| + k)) as he. cbn in he.
    rw -he. exact (ih (T{0 := b}) s).
  - rw subst_context_snoc /= /subst_decl /map_decl /type_of_lambda_or_LetIn /=. specialize (ih (tProd na sd s A T)
      (Sort.sort_of_product sd s)). cbn in ih. exact ih.
Qed.

Lemma subst_annotated_prod_sort σ k Δ s :
  it_sort_of_prod (subst_context σ k Δ) s = it_sort_of_prod Δ s.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in s |- *; cbn; auto;
    rw subst_context_snoc /=; apply ih.
Qed.

Lemma rev_subst_telescope σ k tel :
  List.rev (subst_telescope σ k tel) = subst_context σ k (List.rev tel).
Proof.
  pose proof (f_equal (@List.rev context_decl)
    (subst_telescope_subst_context σ k (List.rev tel))) as he.
  now rw !List.rev_involutive in he.
Qed.

Lemma app_spine_tel_acc σ τ tel s T args :
  app_spine_tel (subst_telescope σ #|τ| tel) s
    (subst σ (#|τ| + #|tel|) T) τ args =
  app_spine_tel tel s T (τ ++ σ) args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in τ, args |- *.
  - reflexivity.
  - rw subst_telescope_cons /=.
    rw -subst_app_simpl.
    replace (#|τ| + S #|tel|) with (S (#|τ| + #|tel|)) by lia.
    exact (ih (_ :: τ) args).
  - rw subst_telescope_cons /=. destruct args as [|a args]; [reflexivity|].
    f_equal.
    + f_equal.
      * rw rev_subst_telescope.
        apply subst_annotated_prod_sort.
      * now rw -subst_app_simpl.
      * rw rev_subst_telescope.
        replace (#|τ| + S #|tel|) with (#|List.rev tel| + S #|τ|) by (rw List.length_rev; lia).
        rw -subst_it_mkProd_or_LetIn.
        symmetry. apply subst_app_simpl.
    + replace (#|τ| + S #|tel|) with (S (#|τ| + #|tel|)) by lia.
      exact (ih (a :: τ) args).
Qed.

Lemma app_spine_subst_acc σ Δ s T args :
  app_spine (subst_context σ 0 Δ) s (subst σ #|Δ| T) args =
  app_spine_tel (List.rev Δ) s T σ args.
Proof.
  unfold app_spine.
  rw -subst_telescope_subst_context.
  pose proof (app_spine_tel_acc σ [] (List.rev Δ) s T args) as he.
  cbn in he. now rw List.length_rev in he.
Qed.

Lemma subst_mkApps_app_spine σ Δ s T f args :
  subst0 σ (mkApps f (app_spine Δ s T args)) =
  mkApps (subst0 σ f)
    (app_spine (subst_context σ 0 Δ) s (subst σ #|Δ| T)
      (map (subst0 σ) args)).
Proof.
  rw subst0_inst inst_mkApps inst_app_spine -subst_context0_inst_context.
  rw -subst_inst' -subst0_inst. f_equal. f_equal.
  apply map_ext. intro x. symmetry. apply subst0_inst.
Qed.

Section BetaTelescope.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_zeta_step {Γ Δ na sd b A t T s} :
  Σ ;;; (Γ ,, vdef na sd b A) ,,, Δ |- t : T ->
  Σ ;;; (Γ ,, vdef na sd b A) ,,, Δ |- T : tSort s ->
  cumulSpec0 typing Σ Γ Conv
    (it_mkLambda_or_LetIn (Δ ++ [vdef na sd b A]) T s t)
    ((it_mkLambda_or_LetIn Δ T s t){0 := b})
    ((it_mkProd_or_LetIn Δ s T){0 := b}).
Proof using wfΣ.
  intros ht hT.
  pose proof (hw := (All_local_env_app_inv (typing_wf_local ht)).1).
  destruct (type_annotated_lambda ht hT) as [hL hC].
  rw annotated_lambda_sort in hC.
  pose proof (hP := type_annotated_prod hT).
  pose proof (hCP := annotated_lambda_type_prod hT).
  pose proof (hb := unlift_TermTyp (All_local_env_tip hw).2).
  pose proof (hCPb := substitution_cumulSpec0_0 (subslet_def_tip hb) hw hCP).
  rw it_mkLambda_or_LetIn_app /= annotated_lambda_sort.
  eapply cumul_Cumul; [|exact (substitution_let hP)|exact hCPb].
  eapply cumul_zeta; [exact (All_local_env_tip hw).2|exact hL|exact hC].
Qed.

Lemma annotated_beta_telescope {Γ Δ args t T s} :
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  Σ ;;; Γ ,,, Δ |- t : T ->
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  ∑ τ, make_context_subst (List.rev Δ) args [] = Some τ ×
    cumulSpec0 typing Σ Γ Conv
      (mkApps (it_mkLambda_or_LetIn Δ T s t) (app_spine Δ s T args))
      (subst0 τ t) (subst0 τ T).
Proof using wfΣ.
  revert args t T s.
  refine (PCUICInduction.ctx_length_rev_ind (fun Δ => forall args t T s,
    ctx_inst (typing Σ) Γ args (List.rev Δ) ->
    Σ ;;; Γ ,,, Δ |- t : T -> Σ ;;; Γ ,,, Δ |- T : tSort s ->
    ∑ τ, make_context_subst (List.rev Δ) args [] = Some τ ×
      cumulSpec0 typing Σ Γ Conv
        (mkApps (it_mkLambda_or_LetIn Δ T s t) (app_spine Δ s T args))
        (subst0 τ t) (subst0 τ T)) _ _ Δ).
  all: clear Δ.
  - intros args t T s hc ht hT. cbn in hc. depelim hc. exists []. rw !subst_empty.
    split; [reflexivity|now apply cumul_Refl].
  - intros d Δ ih args t T s hc ht hT. destruct d as [na [b|] A sd].
    + rw rev_app_distr /= in hc. depelim hc.
      assert (ht0 : Σ ;;; (Γ ,, vdef na sd b A) ,,, Δ |- t : T).
      { rw /app_context /snoc -app_assoc in ht. exact ht. }
      assert (hT0 : Σ ;;; (Γ ,, vdef na sd b A) ,,, Δ |- T : tSort s).
      { rw /app_context /snoc -app_assoc in hT. exact hT. }
      pose proof (hw := (All_local_env_app_inv (typing_wf_local ht0)).1).
      pose proof (hb := unlift_TermTyp (All_local_env_tip hw).2).
      pose proof (hsub := subslet_def_tip (na := na) (sT := sd) hb).
      pose proof (ht1 := substitution hsub ht0).
      pose proof (hT1 := substitution hsub hT0).
      pose proof (hz := annotated_zeta_step ht0 hT0).
      pose proof (hP := type_annotated_prod hT0).
      pose proof (hP1 := substitution_let hP).
      pose proof (hL1 := substitution_let (type_annotated_lambda_prod ht0 hT0)).
      pose proof (hLP := annotated_lambda_type_prod hT0).
      pose proof (hLP1 := substitution_cumulSpec0_0 hsub hw hLP).
      assert (hf : Σ ;;; Γ |- it_mkLambda_or_LetIn (Δ ++ [vdef na sd b A]) T s t
        : (it_mkProd_or_LetIn Δ s T){0 := b}).
      { eapply type_Cumul; [|exact hP1|exact hLP1].
        rw it_mkLambda_or_LetIn_app /= annotated_lambda_sort.
        eapply type_LetIn; [exact (All_local_env_tip hw).2| |].
        - pose proof (hh := (type_annotated_lambda ht0 hT0).2).
          now rw annotated_lambda_sort in hh.
        - exact (type_annotated_lambda ht0 hT0).1. }
      pose proof (hwalk := cumul_app_spine_tel (Σ := Σ) Γ (List.rev Δ) s T [b] args).
      rw List.rev_involutive in hwalk.
      destruct (hwalk _ _ _ hc hf hL1 hP1 hz) as [τ [hτ hconv]].
      specialize (ih (subst_context [b] 0 Δ) ltac:(now rw subst_context_length)).
      rw subst_telescope_subst_context in hc.
      destruct (ih _ _ _ _ hc ht1 hT1) as [τ' [hτ' he]].
      assert (hτ'' : make_context_subst (List.rev Δ) args [b] = Some (τ' ++ [b])).
      { apply (make_context_subst_tele [] [b]).
        rw subst_telescope_subst_context. exact hτ'. }
      assert (hτeq : τ = τ' ++ [b]) by congruence. subst τ.
      exists (τ' ++ [b]). split.
      * rw rev_app_distr /= subst_empty. exact hτ''.
      * rw /app_spine rev_app_distr /= subst_empty.
        eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hb))|exact hconv|].
        rw app_spine_subst_acc in he.
        rw /subst1 subst_annotated_lambda Nat.add_0_r.
        pose proof (hlen := make_context_subst_length _ _ _ _ hτ').
        rw List.length_rev subst_context_length Nat.add_0_r in hlen.
        pose proof (et := subst_app_simpl τ' [b] 0 t).
        pose proof (eT := subst_app_simpl τ' [b] 0 T).
        cbn in et, eT. rw hlen in et, eT.
        rw -et -eT in he. exact he.
    + rw rev_app_distr /= in hc. depelim hc.
      assert (ht0 : Σ ;;; (Γ ,, vass na sd A) ,,, Δ |- t : T).
      { rw /app_context /snoc -app_assoc in ht. exact ht. }
      assert (hT0 : Σ ;;; (Γ ,, vass na sd A) ,,, Δ |- T : tSort s).
      { rw /app_context /snoc -app_assoc in hT. exact hT. }
      pose proof (hw := (All_local_env_app_inv (typing_wf_local ht0)).1).
      pose proof (hj := (All_local_env_tip hw).2).
      pose proof (hsub := subslet_ass_tip (na := na) (sT := sd) t1).
      pose proof (ht1 := substitution hsub ht0).
      pose proof (hT1 := substitution hsub hT0).
      pose proof (hb := annotated_beta_step ht0 hT0 t1).
      pose proof (hP := type_annotated_prod hT0).
      pose proof (hP1 := substitution0 hP t1).
      pose proof (hL1 := substitution0 (type_annotated_lambda_prod ht0 hT0) t1).
      pose proof (hfun := type_annotated_lambda_prod ht hT).
      rw it_mkProd_or_LetIn_app /= in hfun.
      assert (hf : Σ ;;; Γ |-
        tApp na sd (it_sort_of_prod Δ s) A (it_mkProd_or_LetIn Δ s T)
          (it_mkLambda_or_LetIn (Δ ++ [vass na sd A]) T s t) i
        : (it_mkProd_or_LetIn Δ s T){0 := i}).
      { eapply type_App; [exact hj|exact hP|exact hfun|exact t1]. }
      pose proof (hwalk := cumul_app_spine_tel (Σ := Σ) Γ (List.rev Δ) s T [i] inst).
      rw List.rev_involutive in hwalk.
      destruct (hwalk _ _ _ hc hf hL1 hP1 hb) as [τ [hτ hconv]].
      specialize (ih (subst_context [i] 0 Δ) ltac:(now rw subst_context_length)).
      rw subst_telescope_subst_context in hc.
      destruct (ih _ _ _ _ hc ht1 hT1) as [τ' [hτ' he]].
      assert (hτ'' : make_context_subst (List.rev Δ) inst [i] = Some (τ' ++ [i])).
      { apply (make_context_subst_tele [] [i]).
        rw subst_telescope_subst_context. exact hτ'. }
      assert (hτeq : τ = τ' ++ [i]) by congruence. subst τ.
      exists (τ' ++ [i]). split.
      * rw rev_app_distr /=. exact hτ''.
      * rw /app_spine rev_app_distr /= !subst_empty List.rev_involutive.
        eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local t1))|exact hconv|].
        rw app_spine_subst_acc in he.
        rw /subst1 subst_annotated_lambda Nat.add_0_r.
        pose proof (hlen := make_context_subst_length _ _ _ _ hτ').
        rw List.length_rev subst_context_length Nat.add_0_r in hlen.
        pose proof (et := subst_app_simpl τ' [i] 0 t).
        pose proof (eT := subst_app_simpl τ' [i] 0 T).
        cbn in et, eT. rw hlen in et, eT.
        rw -et -eT in he. exact he.
Qed.

End BetaTelescope.

(** ** Equal universe instances under a substitution *)

Section Instances.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Two instantiations of one term at equal universe instances are equal terms
    modulo universes, so the alpha rule relates them once both are typed, and
    the relation survives a substitution.  This is the shape every comparison
    of two sides that record their own instance ends at: the field type of a
    projection, and the body of a let in an instantiated telescope. *)
Lemma subst_instance_conv {Γ} (ss : list term) (X A : term) {u v} :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  Σ ;;; Γ |- subst0 ss X@[u] : A ->
  Σ ;;; Γ |- subst0 ss X@[v] : A ->
  cumulSpec0 typing Σ Γ Conv (subst0 ss X@[u]) (subst0 ss X@[v]) A.
Proof using Type.
  intros hi hl hr.
  eapply cumul_Alpha; [exact hl|exact hr|].
  apply subst_eq_term. now apply eq_term_univ_instances.
Qed.

End Instances.

Section CaseResult.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma case_type_beta {Γ ci p c indices ps md id τ} :
  let Δ := case_predicate_context ci.(ci_ind) md id p in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, Δ |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices Δ ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  context_subst Δ (indices ++ [c]) τ ->
  cumulSpec0 typing Σ Γ Conv (case_type Δ p indices c)
    (subst0 τ p.(preturn)) (tSort ps).
Proof using wfΣ.
  intros Δ hd hp hs hc hτ.
  pose proof (hw := typing_wf_local hc).
  pose proof (hi := case_predicate_ctx_inst hw hd hs hc).
  assert (hps : p.(psort) = ps) by (destruct hs; assumption).
  assert (hsort : Σ ;;; Γ ,,, Δ |- tSort ps : tSort (Sort.super ps)).
  { apply type_Sort; [exact (typing_wf_local hp)|exact (typing_wf_sort wfΣ hp)]. }
  destruct (annotated_beta_telescope hi hp hsort) as [σ [hσ he]].
  apply make_context_subst_spec in hσ. rw List.rev_involutive in hσ.
  pose proof (context_subst_fun hτ hσ) as ->.
  unfold case_type, case_motive. rw hps. exact he.
Qed.

Lemma case_type_scrutinee_conv {Γ ci p c c' indices ps md id} :
  let Δ := case_predicate_context ci.(ci_ind) md id p in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, Δ |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices Δ ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  cumulSpec0 typing Σ Γ Conv c c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  cumulSpec0 typing Σ Γ Conv (case_type Δ p indices c)
    (case_type Δ p indices c') (tSort ps).
Proof using wfΣ.
  intros Δ hd hp hs hc hc' he.
  pose proof (hw := typing_wf_local hc).
  pose proof (hcl := wf_local_closed_context hw).
  destruct (case_predicate_spine_subst_split hw hd hs hc)
    as [na [sd [ty [Δidx [sind [hΔ [hcs [hci [hsub [halpha hty]]]]]]]]]].
  assert (hcs0 : context_subst Δ (indices ++ [c]) (c :: sind))
    by (unfold Δ; rw hΔ; now constructor).
  assert (hcs1 : context_subst Δ (indices ++ [c']) (c' :: sind))
    by (unfold Δ; rw hΔ; now constructor).
  assert (hconv : conv_subslet (Σ := Σ) Γ (c :: sind) (c' :: sind) Δ).
  { unfold Δ. rw hΔ. constructor; [exact (conv_subslet_refl hsub)| | |]; now rw hty. }
  eapply cumul_Trans; [exact hcl|exact (case_type_beta hd hp hs hc hcs0)|].
  eapply cumul_Trans; [exact hcl|exact (typing_subst_congr_list hw hconv hp)|].
  apply cumul_Sym. exact (case_type_beta hd hp hs hc' hcs1).
Qed.

(** The result type of a case when every component is compared: the two sides
    beta-reduce to their returns under their own spines, the returns are
    related in the left predicate context, and the two spines are related by
    the substitution congruence. *)
Lemma case_result_type_conv {Γ ci p p' c c' indices indices' ps ps' md id
    sind sind' Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let predctx' := case_predicate_context ci.(ci_ind) md id p' in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    indices' predctx' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ indices') ->
  context_subst predctx (indices ++ [c]) (c :: sind) ->
  context_subst predctx' (indices' ++ [c']) (c' :: sind') ->
  conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind') predctx Ξ ->
  Σ ;;; Γ ,,, Ξ |- p'.(preturn) : tSort ps' ->
  cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  cumul_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn) (tSort ps) ->
  compare_sort Σ Conv ps' ps ->
  cumulSpec0 typing Σ Γ Conv
    (case_type predctx p indices c) (case_type predctx' p' indices' c')
    (tSort ps).
Proof using wfΣ.
  intros predctx predctx' hd hret hside hc hret' hside' hc' hτ hτ' hsub
    hretΞ hcc hcc2 cret es.
  pose proof (hw := typing_wf_local hc).
  pose proof (hcl := wf_local_closed_context hw).
  pose proof (hwΔ := typing_wf_local hret).
  pose proof (hwΔ' := typing_wf_local hretΞ).
  pose proof (ws := typing_wf_sort wfΣ hret).
  pose proof (ws' := typing_wf_sort wfΣ hret').
  pose proof (cL := case_type_beta hd hret hside hc hτ).
  pose proof (cR := case_type_beta hd hret' hside' hc' hτ').
  assert (hret'L : Σ ;;; Γ ,,, predctx |- p'.(preturn) : tSort ps).
  { eapply type_Cumul;
      [exact (context_cumulativity_typing hcc2 hwΔ hretΞ)|
       apply type_Sort; [exact hwΔ|exact ws]|].
    apply cumul_Sort; [exact hwΔ|exact ws'|exact ws|exact es]. }
  pose proof (c3a := conv_subslet_subst_conv hw hwΔ
    (conv_subslet2_left hsub) cret).
  pose proof (c3b := typing_subst_congr_list2 hw hwΔ' hcc hsub hret'L).
  cbn in c3a, c3b.
  assert (cRps : cumulSpec0 typing Σ Γ Conv
    (case_type predctx' p' indices' c') (subst0 (c' :: sind') (preturn p'))
    (tSort ps)).
  { eapply cumul_Cumul; [exact cR|apply type_Sort; [exact hw|exact ws]|].
    apply cumul_Sort; [exact hw|exact ws'|exact ws|exact es]. }
  eapply cumul_Trans; [exact hcl|exact cL|].
  eapply cumul_Trans; [exact hcl|exact c3a|].
  eapply cumul_Trans; [exact hcl|exact c3b|].
  now apply cumul_Sym.
Qed.

(** The right case typed at the LEFT result type: the endpoint premise of the
    case congruence, which the dependent motive makes an obligation of its own.
    It is the congruence above plus the right case's own typing. *)
Lemma case_endpoint_typing {Γ ci p p' c c' brs' indices indices' ps ps' md id
    sind sind' Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let predctx' := case_predicate_context ci.(ci_ind) md id p' in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    indices' predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ indices') ->
  context_subst predctx (indices ++ [c]) (c :: sind) ->
  context_subst predctx' (indices' ++ [c']) (c' :: sind') ->
  conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind') predctx Ξ ->
  Σ ;;; Γ ,,, Ξ |- p'.(preturn) : tSort ps' ->
  cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  cumul_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn) (tSort ps) ->
  compare_sort Σ Conv ps' ps ->
  Σ ;;; Γ |- tCase ci p' c' brs' : case_type predctx p indices c.
Proof using wfΣ.
  intros predctx predctx' hd hret hside hc hret' hside' hbr' hc'
    hτ hτ' hsub hretΞ hcc hcc2 cret es.
  pose proof (hsortR := case_type_sorting hd hret' hside' hc').
  pose proof (ht' := type_Case Σ Γ ci p' c' brs' indices' ps' md id
    hd hret' hc' hside' hbr' hsortR).
  pose proof (ccong := case_result_type_conv hd hret hside hc hret' hside' hc'
    hτ hτ' hsub hretΞ hcc hcc2 cret es).
  eapply type_Cumul;
    [exact ht'|exact (case_type_sorting hd hret hside hc)|].
  now apply cumul_Sym.
Qed.

(** The case congruence from the comparisons of its components.  Every premise
    of [cumul_Case] is either one of those comparisons, data of one of the two
    sides, or the endpoint typing above. *)
Lemma case_comparison_step {Γ ci p p' c c' brs brs' indices indices'
    ps ps' md id sind sind' typs Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let predctx' := case_predicate_context ci.(ci_ind) md id p' in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_motive predctx p) brs ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    indices' predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' md id
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ indices') ->
  compare_sort Σ Conv ps ps' ->
  cumul_predicate (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    (compare_universe Σ Conv) Γ p p'
    (List.rev (ind_telescope md id p.(puinst))) ps ->
  cumulSpec0 typing Σ Γ Conv c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
  cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    Γ p brs brs' typs ->
  context_subst predctx (indices ++ [c]) (c :: sind) ->
  context_subst predctx' (indices' ++ [c']) (c' :: sind') ->
  conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind') predctx Ξ ->
  Σ ;;; Γ ,,, Ξ |- p'.(preturn) : tSort ps' ->
  cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  cumul_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn) (tSort ps) ->
  compare_sort Σ Conv ps' ps ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs')
    (case_type predctx p indices c).
Proof using wfΣ.
  intros predctx predctx' hd hret hside hbr hc hret' hside' hbr' hc'
    esort cpred cscrut cbrs hτ hτ' hsub hretΞ hcc hcc2 cret es.
  eapply cumul_Case;
    [exact hd|exact esort|exact hret|exact hside|exact hbr|
     exact (case_type_sorting hd hret hside hc)|
     exact hret'|exact hside'|exact hbr'|exact cpred|exact cscrut|exact cbrs|].
  exact (case_endpoint_typing hd hret hside hc hret' hside' hbr' hc'
    hτ hτ' hsub hretΞ hcc hcc2 cret es).
Qed.

End CaseResult.
