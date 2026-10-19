(* Distributed under the terms of the MIT license. *)
(** * Sort validity supplied by source typing *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
 PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary
 PCUICConversionChain PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
 PCUICAnnotatedSpine PCUICWfUniverses PCUICClosedTyp PCUICCtxInst
 PCUICSubslet PCUICSubstitution PCUICContextSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
 PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICComputationalNormalComparison
 PCUICComputationalReductionTyping.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification
  PCUICProjectionRetyping.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationFuel
  PCUICNormalizationTotalFuel PCUICNormalizationTermFuel PCUICSafeConversion.
Import ComputationalCertification ComputationalSoundness ComputationalComparison.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypedValidity.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Definition source_sort_validity j (h : normal_derivation Σ j) : Prop :=
  match j with
  | nj_step Γ t _ | nj_red Γ t _ | nj_whne Γ t | nj_whnf Γ t =>
      forall T, typing Σ Γ t T -> certificate_sort_validity _ h
  | nj_red_type Γ A _ s => typing Σ Γ A (tSort s) -> certificate_sort_validity _ h
  | nj_red_term Γ t _ A s => typing Σ Γ A (tSort s) -> typing Σ Γ t A -> certificate_sort_validity _ h
  | nj_type Γ A _ _ | nj_type_whnf Γ A _ _ =>
      forall s0, typing Σ Γ A (tSort s0) -> certificate_sort_validity _ h
  | nj_normal Γ t _ A _ s | nj_normal_whnf Γ t _ A _ s =>
      typing Σ Γ A (tSort s) -> typing Σ Γ t A -> certificate_sort_validity _ h
  | nj_neutral Γ t _ _ _ => forall T, typing Σ Γ t T -> certificate_sort_validity _ h
  | nj_spine Γ h0 T args _ _ => forall U,
      typing Σ Γ (mkApps h0 args) U -> typing Σ Γ h0 T -> certificate_sort_validity _ h
  | nj_args Γ args Δ _ => certification_args_typing (Σ := Σ) Γ args Δ -> certificate_sort_validity _ h
  | nj_context Γ Δ _ => wf_local Σ (Γ ,,, Δ) -> certificate_sort_validity _ h
  | nj_branches Γ ci md id p k ctors brs _ =>
      comp_branch_typings (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p) k ctors brs ->
      certificate_sort_validity _ h
  | nj_mfix Γ Ξ defs _ => wf_local Σ (Γ ,,, Ξ) ->
      All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) defs -> certificate_sort_validity _ h
  end.

Local Ltac finish_validity :=
  try (multimatch goal with H : PCUICTyping.lift_typing0 _ _ |- _ =>
    let D := fresh "domainTyped" in pose proof (unlift_TypUniv H) as D end);
  try (multimatch goal with H : PCUICTyping.lift_typing0 _ _ |- _ =>
    let B := fresh "bodyTyped" in pose proof (unlift_TermTyp H) as B end);
  cbn beta in *;
  cbv beta iota zeta delta [certificate_sort_validity normal_derivation_rect];
  repeat split;
  eauto 5 using typing_wf_sort, typing_wf_local, conv_boundary_Sort_wf, certification_ind_args, certification_args_typing_of_ctx_inst,
    wf_local_fix_context;
  try (multimatch goal with child : normal_derivation Σ ?j |- _ =>
    change (certificate_sort_validity j child);
    multimatch goal with V : context [certificate_sort_validity _ child] |- _ =>
      solve [eapply V; eauto 5 using typing_wf_sort, typing_wf_local, certification_ind_args,
        certification_args_typing_of_ctx_inst, wf_local_fix_context]
    end
  end).

Lemma computational_source_sort_validity j (h : normal_derivation Σ j) :
  source_sort_validity _ h.
Proof.
  induction h;
    repeat match goal with IH : source_sort_validity _ ?child |- _ =>
      let V := fresh "validChild" in rename IH into V; cbn [source_sort_validity] in V;
      pose proof (computational_derivation_certification wfΣ hInj child) as IH
    end;
    cbn [source_sort_validity certification_property] in *.
  - (* dn_beta *)
    intros.
    finish_validity.
  - (* dn_zeta *)
    intros.
    finish_validity.
  - (* dn_rel *)
    intros.
    finish_validity.
  - (* dn_delta *)
    intros.
    finish_validity.
  - (* dn_iota *)
    intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    finish_validity.
  - (* dn_iota_irrel *)
    intros T ht.
    pose proof (certification_case_data_typing_from_source wfΣ d ht) as hdty.
    destruct hdty as [scrutinee [irrelevant [caseTyped [ctxWF [leftTyped rightTyped]]]]].
    finish_validity.
  - (* dn_cofix_proj *)
    intros T ht.
    finish_validity.
  - (* dn_proj *)
    intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    finish_validity.
  - (* dn_fix *)
    intros T ht.
    destruct (annotated_mkApps_argument ht e1) as [ha hA].
    finish_validity.
  - (* dn_fix_arg *)
    intros T ht.
    assert (hnth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e0 nth_error_app2; [lia|]. rw Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_argument ht hnth) as [ha hA].
    finish_validity.
  - (* dn_step_app *)
    intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    finish_validity.
  - (* dn_step_case *)
    intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    finish_validity.
  - (* dn_step_proj *)
    intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    finish_validity.
  - (* dn_red_refl *)
    intros.
    finish_validity.
  - (* dn_red_step *)
    intros T ht.
    pose proof (computation_step_sound wfΣ hInj h1 ht).1 as hu.
    finish_validity.
  - (* dn_whne_rel *)
    intros.
    finish_validity.
  - (* dn_whne_const *)
    intros.
    finish_validity.
  - (* dn_whne_app *)
    intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    finish_validity.
  - (* dn_whne_case *)
    intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    finish_validity.
  - (* dn_whne_case_irrel *)
    intros T ht.
    pose proof (certification_case_data_typing_from_source wfΣ d ht) as hdty.
    destruct hdty as [scrutinee [irrelevant [caseTyped [ctxWF [leftTyped rightTyped]]]]].
    finish_validity.
  - (* dn_whne_case_empty *)
    intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    finish_validity.
  - (* dn_whne_proj *)
    intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    finish_validity.
  - (* dn_whne_fix_undef *)
    intros.
    finish_validity.
  - (* dn_whne_fix_short *)
    intros.
    finish_validity.
  - (* dn_whne_fix_stuck *)
    intros T ht.
    cbv beta iota zeta delta [certificate_sort_validity normal_derivation_rect].
    destruct (nth_error args narg) as [a0|] eqn:ea.
    + rw nth_error_map ea in e0. cbn in e0. noconf e0.
      pose proof (annotated_mkApps_argument ht ea).1 as ha. finish_validity.
    + rw nth_error_map ea in e0. discriminate e0.
  - (* dn_whne_fix_irrel *)
    intros T ht.
    destruct (annotated_mkApps_argument ht e0) as [ha hA].
    finish_validity.
  - (* dn_whnf_ne *)
    intros T ht.
    finish_validity.
  - (* dn_whnf_sort *)
    intros.
    finish_validity.
  - (* dn_whnf_prod *)
    intros.
    finish_validity.
  - (* dn_whnf_lambda *)
    intros.
    finish_validity.
  - (* dn_whnf_ind *)
    intros.
    finish_validity.
  - (* dn_whnf_construct *)
    intros.
    finish_validity.
  - (* dn_whnf_cofix *)
    intros.
    finish_validity.
  - (* dn_whnf_cofix_app *)
    intros.
    finish_validity.
  - (* dn_red_type *)
    intros hA.
    destruct (computation_red_sound wfΣ hInj h1 hA) as [hA' hc].
    finish_validity.
  - (* dn_red_term *)
    intros hA ht.
    destruct (computation_red_sound wfΣ hInj h1 ht) as [ht' hc].
    finish_validity.
  - (* dn_type_red *)
    intros s0 hA.
    destruct (computation_type_red_sound wfΣ hInj h1 hA) as [hA'0 hc].
    destruct (IHh2 _ hA'0) as [hA' hcert].
    pose proof (conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ hc) hA') as hback.
    pose proof (cumul_typing wfΣ _ _ _ _ _ hback).2 as hAs.
    finish_validity.
  - (* dn_type_sort *)
    intros s0 hsort.
    assert (hcanonical : typing Σ Γ (tSort s) (tSort (Sort.super s)))
      by exact (type_Sort Σ Γ s (typing_wf_local hsort) w).
    pose proof (typing_retype_sort_eqb wfΣ w0 e hcanonical) as hS.
    finish_validity.
  - (* dn_type_prod *)
    intros s0 hprod.
    destruct (inversion_tProd hprod) as [hj hB].
    pose proof (unlift_TypUniv hj) as hDomain.
    pose proof (typing_retype_sort_eqb wfΣ w e0
      (type_Prod Σ Γ na A B sA sB hj hB)) as hS.
    finish_validity.
  - (* dn_type_ind *)
    intros s0 ht.
    pose proof (typing_retype_sort_eqb wfΣ w e (annotated_ind_node_sort wfΣ d ht)) as hS.
    finish_validity.
  - (* dn_type_neutral *)
    intros s0 ht.
    destruct (IHh2 _ ht) as [hAs' [hTs' hcert]].
    pose proof (typing_retype_sort_eqb wfΣ w e0 hAs') as hAs.
    finish_validity.
  - (* dn_normal_red *)
    intros hA ht.
    destruct (computation_type_red_sound wfΣ hInj h1 hA) as [hA' hcA].
    pose proof (type_Cumul Σ Γ t A A' s ht hA' hcA) as htA'.
    destruct (computation_term_red_sound wfΣ hInj h2 htA') as [ht' hc].
    finish_validity.
  - (* dn_normal_proof *)
    intros hA ht.
    finish_validity.
  - (* dn_normal_sort *)
    intros hA ht.
    finish_validity.
  - (* dn_normal_prod *)
    intros hA ht.
    destruct (inversion_tProd ht) as [hj hB].
    finish_validity.
  - (* dn_normal_fun *)
    intros hA ht.
    destruct (inversion_tProd hA) as [hj hB].
    pose proof (comp_eta_expansion_typing wfΣ hA ht) as hBody.
    finish_validity.
  - (* dn_normal_ind *)
    intros hA ht.
    finish_validity.
  - (* dn_normal_construct *)
    intros hA ht.
    pose proof (constructor_telescope_typing wfΣ d ht) as hc.
    pose proof (type_Construct Σ Γ i k u args mdecl idecl cdecl
      (typing_wf_local ht) d c hc) as hcanonical.
    destruct (annotated_typing_boundary hcanonical) as [s0 hT].
    pose proof (certification_args_typing_of_ctx_inst wfΣ
      (conv_boundary_cstr_telescope (typing_wf_local ht) d c) hc) as hArgs.
    finish_validity.
  - (* dn_normal_record *)
    intros hA ht.
    pose proof (comp_record_eta_instantiation wfΣ Γ ind mdecl idecl cdecl
      u params t s d e hA ht) as hc.
    pose proof (annotated_scrutinee_instance (proj1 d) ht) as cu.
    pose proof (certification_args_typing_of_ctx_inst wfΣ
      (conv_boundary_cstr_telescope (typing_wf_local ht) d cu) hc) as hArgs.
    finish_validity.
  - (* dn_normal_cofix *)
    intros hA ht.
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_cofix_block hhead) as [hg [htys [hbods hwf]]].
    pose proof (wf_local_fix_context (typing_wf_local ht) hbods) as hFixContext.
    pose proof (type_CoFix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf) as hh.
    destruct (IHh3 _ ht hh) as [htT hsp].
    destruct (annotated_typing_boundary htT) as [s0 hT].
    finish_validity.
  - (* dn_normal_neutral *)
    intros hA ht.
    destruct (IHh2 _ ht) as [htA' [hA' hn]].
    finish_validity.
  - (* dn_neutral_rel *)
    intros T ht.
    pose proof (type_Rel Σ Γ i decl (typing_wf_local ht) e) as hc.
    pose proof (All_local_env_nth_error_weaken wfΣ (typing_wf_local ht) e) as declaredTyping.
    pose proof (unlift_TypUniv declaredTyping) as declaredTypeSorted.
    destruct (annotated_typing_boundary hc) as [s0 hA].
    destruct (IHh2 _ hA) as [hAs hcert].
    finish_validity.
  - (* dn_neutral_const *)
    intros T ht.
    pose proof (type_Const Σ Γ c u decl (typing_wf_local ht) d c0) as hc.
    destruct (annotated_typing_boundary hc) as [s0 hA].
    destruct (IHh2 _ hA) as [hAs hcert].
    finish_validity.
  - (* dn_neutral_app *)
    intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    destruct (IHh2 _ hf) as [hfT [hTf hn]].
    pose proof (hProd := type_Prod Σ Γ na A B sA sB hj hB).
    (* the argument also has the head product's domain as a type *)
    assert (compatible : cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B)
      (tProd na' sA' sB' A' B') (tSort (Sort.sort_of_product sA sB))).
    { apply (chain_comparison_at_sort wfΣ);
        [exact (typing_unique wfΣ Γ f _ _ hf hfT)|exact hProd]. }
    destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
      _ _ _ hProd hTf compatible) as [_ [_ [_ [_ [_ [cA _]]]]]].
    destruct (inversion_tProd (wfΣ := wfΣ) hTf) as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_Cumul Σ Γ a A A' sA ha (cumul_typing wfΣ _ Conv _ _ _ cA).2 cA).
    pose proof (type_App Σ Γ f na A B sA sB a hj hB hf ha) as hc.
    pose proof (substitution0 hB ha) as hres.
    pose proof (unlift_TypUniv hj) as domainTypedA.
    finish_validity.
  - (* dn_neutral_proj *)
    intros T ht.
    destruct (annotated_projection_inversion ht)
      as [md [id [cd [pd [hd [cu [hc [hlen [hip [hs [heq hr]]]]]]]]]]].
    destruct (annotated_projection_unique hd d) as [-> [-> [-> ->]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh4 _ hc) as [hcTc [hTc hn]].
    pose proof (conv_boundary_cstr_telescope (typing_wf_local ht)
      (declared_projection_constructor' d) cu) as hwpars.
    unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    pose proof (All_local_env_app_inv hwpars).1 as hwP.
    pose proof (certification_args_typing_of_ctx_inst wfΣ hwP hip) as hArgs.
    pose proof (conv_boundary_ind_telescope (typing_wf_local ht) (proj1 d) cu).2 as storedSortValid.
    pose proof (type_Proj Σ Γ p c u mdecl idecl cdecl pdecl params s
      d cu hc hlen hip hs heq) as hcanonical.
    destruct (projection_retyping_sorted wfΣ hInj hcanonical hs d hcTc) as [hread hreadSorted].
    finish_validity.
  - (* dn_neutral_case *)
    intros T ht.
    destruct (certification_case_parts wfΣ d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh7 _ hc) as [hcTc [hTc hn]].
    pose proof (annotated_scrutinee_instance d hc) as instanceValid.
    pose proof (conv_boundary_ind_telescope (typing_wf_local ht) d instanceValid).2 as storedSortValid.
    pose proof (certification_ind_args wfΣ d hI) as hArgs.
    pose proof hb as hbranches.
    rw -(ncc_sort _ _ _ _ _ _ n) in hbranches.
    pose proof (certification_case_branches hbranches) as hbt.
    finish_validity.
  - (* dn_neutral_case_irrel *)
    intros T ht.
    pose proof (certification_case_data_typing_from_source wfΣ d ht) as hdty.
    destruct hdty as [scrutinee [irrelevant [caseTyped [ctxWF [leftTyped rightTyped]]]]].
    destruct (certification_case_parts wfΣ (ic_declared d) n ht)
      as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort wfΣ (ic_declared d) (ic_relevance d) hI) as hProp.
    pose proof (certification_ind_args wfΣ (ic_declared d) hI) as hArgs.
    assert (hbt : comp_branch_typings (Σ := Σ) Γ ci d.(ic_mdecl) d.(ic_idecl) p
      (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) 0 [d.(ic_cdecl)] [d.(ic_branch)]).
    { destruct hb as [_ hall].
      assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
      { rw (ic_one_constructor d). reflexivity. }
      assert (hbr : nth_error brs 0 = Some d.(ic_branch))
        by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
      destruct (All2i_nth_error hall hcd hbr) as [_ htbr].
      unfold comp_branch_typings. constructor.
      - rw (ncc_sort _ _ _ _ _ _ n). exact htbr.
      - constructor. }
    finish_validity.
  - (* dn_neutral_case_empty *)
    intros T ht.
    destruct (certification_case_parts wfΣ d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort wfΣ d e0 hI) as hProp.
    finish_validity.
  - (* dn_neutral_fix *)
    intros T ht.
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_fix_block hhead) as [hg [htys [hbods hwf]]].
    pose proof (wf_local_fix_context (typing_wf_local ht) hbods) as hFixContext.
    pose proof (type_Fix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf) as hh.
    destruct (IHh3 _ ht hh) as [htA hsp].
    destruct (annotated_typing_boundary htA) as [s0 hA].
    destruct (IHh4 _ hA) as [hAs hcert].
    finish_validity.
  - (* dn_neutral_red *)
    intros T ht.
    destruct (IHh1 _ ht) as [htA [hA hn]].
    destruct (computation_type_red_sound wfΣ hInj h2 hA) as [hA' hc].
    pose proof (type_Cumul Σ Γ t A A' s htA hA' hc) as htA'.
    finish_validity.
  - (* dn_spine_nil *)
    intros.
    finish_validity.
  - (* dn_spine_cons *)
    intros U ht hh.
    destruct (annotated_typing_boundary hh) as [incomingSort incomingTypeSorted].
    change (typing Σ Γ (mkApps
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h1 a.(aa_arg)) args) U) in ht.
    destruct (annotated_mkApps_head ht) as [V happ].
    destruct (inversion_App_parts happ) as [hj [hB [hf ha]]].
    pose proof (type_App Σ Γ h1 a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) a.(aa_arg) hj hB hf ha) as hc.
    (* the step's application is also typed at the codomain of the product
       the incoming type reduces to, at which the spine continues *)
    destruct (IHh1 _ incomingTypeSorted) as [hTs _].
    destruct (computation_type_red_sound wfΣ hInj h6 hTs) as [hP' hcP].
    pose proof (hfP := type_Cumul Σ Γ _ _ _ _ hh hP' hcP).
    pose proof (hProd := type_Prod Σ Γ a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) hj hB).
    assert (compatible : cumulSpec0 typing Σ Γ Conv (tProd na' sA' sB' A' B')
      (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
      (tSort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)))).
    { apply cumul_Sym. apply (chain_comparison_at_sort wfΣ);
        [exact (typing_unique wfΣ Γ h1 _ _ hf hfP)|exact hProd]. }
    destruct (property1_product_injective hInj Γ a.(aa_name) na' a.(aa_sdom) sA'
      a.(aa_scod) sB' a.(aa_dom) A' a.(aa_cod) B'
      _ _ _ hProd hP' (cumul_Sym typing Σ Γ Conv _ _ _ compatible))
      as [_ [_ [_ [_ [_ [cA cB]]]]]].
    destruct (inversion_tProd (wfΣ := wfΣ) hP') as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_Cumul Σ Γ _ _ _ _ ha (cumul_typing wfΣ _ Conv _ _ _ cA).2 cA).
    assert (cBa : cumulSpec0 typing Σ Γ Conv (a.(aa_cod){0 := a.(aa_arg)})
      (B'{0 := a.(aa_arg)}) (tSort a.(aa_scod))).
    { exact (substitution_cumulSpec0_0 (wfΣ := wfΣ)
        (Γ' := [vass a.(aa_name) a.(aa_sdom) a.(aa_dom)])
        (subslet_ass_tip ha) (typing_wf_local hB) cB). }
    pose proof (hc' := type_Cumul Σ Γ _ _ _ _ hc (cumul_typing wfΣ _ Conv _ _ _ cBa).2 cBa).
    destruct (IHh8 _ ht hc') as [htT' hsp].
    pose proof (unlift_TypUniv hj) as domainTypedA.
    finish_validity.
  - (* dn_args_nil *)
    intros.
    finish_validity.
  - (* dn_args_ass *)
    intro hc. depelim hc.
    finish_validity.
  - (* dn_args_def *)
    intro hc. depelim hc.
    finish_validity.
  - (* dn_context_nil *)
    intros.
    finish_validity.
  - (* dn_context_assum *)
    intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    finish_validity.
  - (* dn_context_def *)
    intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    finish_validity.
  - (* dn_branches_nil *)
    intros.
    finish_validity.
  - (* dn_branches_cons *)
    intro hb. unfold comp_branch_typings in hb. depelim hb.
    destruct p0 as [hw [ht hT]].
    destruct (IHh2 _ hT) as [hTs hcert].
    finish_validity.
  - (* dn_mfix_nil *)
    intros.
    finish_validity.
  - (* dn_mfix_cons *)
    intros hw htys hbods. depelim htys. depelim hbods.
    pose proof (unlift_TypUniv o) as hT.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ hw hT) as hTl.
    pose proof (unlift_TermTyp o0) as hBody.
    finish_validity.
Qed.

Corollary computational_normal_sort_validity Γ t n A nA s
    (cert : deep_normal Σ Γ t n A nA s) :
  typing Σ Γ A (tSort s) -> typing Σ Γ t A -> certificate_sort_validity _ cert.
Proof. exact (computational_source_sort_validity _ cert). Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Source typing discharges every sort-validity constraint in the joint
    fuel theorem. The computational certificate supplies the finite tree of
    recursive calls; no type-fuel or normalization-existence premise is used. *)
Theorem computational_normal_typed_fuel Γ t n A nA s
    (cert : deep_normal Σ Γ t n A nA s) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros typed sorted.
  apply (computational_normal_total_fuel wfΣ guards _ _ _ _ _ _ cert).
  exact (computational_normal_sort_validity _ _ _ _ _ _ cert sorted typed).
Defined.

Theorem computational_type_typed_fuel Γ A nA s
    (cert : deep_type Σ Γ A nA s) r :
  typing Σ Γ A (tSort r) -> query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intro typed.
  apply (computational_type_total_fuel wfΣ guards _ _ _ _ cert).
  exact (computational_source_sort_validity _ cert r typed).
Defined.

(** A well-typed computational weak-head certificate bounds the replay of
    its guard checks. This needs no global head or type termination premise. *)
Lemma computational_whnf_typed_fuel Γ t A (normal : whnf Σ Γ t) :
  typing Σ Γ t A -> query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intro typed.
  exact (computational_total_fuel wfΣ guards _ normal
    (computational_source_sort_validity _ normal A typed)).
Defined.

Lemma computational_head_reduction_typed_fuel Γ t u A
    (red : whred Σ Γ t u) (normal : whnf Σ Γ u) :
  typing Σ Γ t A -> query_fuel_bound wfΣ guards (task_head Γ t).
Proof.
  intro typed.
  pose proof (computation_red_sound wfΣ hInj red typed).1 as endpointTyped.
  exact (computational_total_fuel wfΣ guards _ red
    (computational_source_sort_validity _ red A typed)
    (computational_whnf_typed_fuel _ _ _ normal endpointTyped)).
Defined.

(** Term-entry termination is preserved in both directions by a certified
    computational weak-head reduction. Typing supplies the guard validity
    needed to replay the source and endpoint. *)
Theorem typed_entry_fuel_head_reduction Γ t u A s
    (red : whred Σ Γ t u) (normal : whnf Σ Γ u) :
  typing Σ Γ t A ->
  ({fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None} ->
   {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u A s <> None}) *
  ({fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u A s <> None} ->
   {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}).
Proof.
  intro typed.
  pose proof (computation_red_sound wfΣ hInj red typed).1 as endpointTyped.
  split.
  - apply (entry_fuel_after_head_reduction wfΣ guards _ _ _ _ _ red normal).
    exact (computational_whnf_typed_fuel _ _ _ normal endpointTyped).
  - apply (entry_fuel_before_head_reduction wfΣ guards _ _ _ _ _ red normal).
    exact (computational_head_reduction_typed_fuel _ _ _ _ red normal typed).
Defined.

(** Source typing supplies the head bounds for both reductions. The recursive
    endpoint entry supplies its type cache, so no separate source-type fuel
    premise is needed. *)
Theorem typed_reduction_entry_fuel Γ t u A B s
    (typeRed : deep_red_type Σ Γ A B s)
    (termRed : deep_red_term Σ Γ t u B s) :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u B s <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros typed sorted endpoint.
  pose proof typeRed as typeReduction. depelim typeReduction.
  destruct (computation_red_sound wfΣ hInj typeReduction1 sorted)
    as [sortedB typesConvertible].
  assert (typedB : typing Σ Γ t B).
  { eapply type_Cumul; [exact typed|exact sortedB|exact typesConvertible]. }
  pose proof termRed as termReduction. depelim termReduction.
  pose proof (computational_head_reduction_typed_fuel _ _ _ _
    typeReduction1 typeReduction2 sorted) as typeHead.
  pose proof (computational_head_reduction_typed_fuel _ _ _ _
    termReduction1 termReduction2 typedB) as termHead.
  destruct (normalize_with_fuel_bound wfΣ guards Γ u B s endpoint)
    as [fuel [nB [hB [nf [cert [typeSuccess termSuccess]]]]]].
  pose proof (type_fuel_before_reduction wfΣ guards Γ A B s typeRed typeHead
    (existT _ fuel (existT _ (existT _ nB hB) typeSuccess))) as typeBound.
  exact (reduction_entry_fuel wfΣ guards Γ t u A B s
    typeRed termRed typeBound termHead endpoint).
Defined.

(** At a function endpoint, the recursive eta-body entry and the product
    type query suffice. Source typing discharges the head replay checks. *)
Theorem typed_function_eta_entry_fuel Γ f na sa sb A B S
    (normal : whnf Σ Γ f) :
  typing Σ Γ f (tProd na sa sb A B) ->
  query_fuel_bound wfΣ guards (task_type Γ (tProd na sa sb A B) S) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B sb <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ f (tProd na sa sb A B) S <> None}.
Proof.
  intros typed typeBound body.
  exact (function_entry_fuel_from_body wfΣ guards Γ f f (tProd na sa sb A B)
    na sa sb A B S
    (dn_red_type Σ Γ _ _ S (dn_red_refl Σ Γ _) (dn_whnf_prod Σ Γ na sa sb A B))
    (dn_red_refl Σ Γ f) normal typeBound
    (computational_whnf_typed_fuel _ _ _ normal typed) body).
Defined.

(** Record eta likewise uses the cache returned by its type query. The
    arguments are the parameters followed by the recovered projections. *)
Theorem typed_record_eta_entry_fuel Γ t i u params md id cd s
    (normal : whnf Σ Γ t) :
  typing Σ Γ t (tInd i u params) ->
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  query_fuel_bound wfΣ guards (task_type Γ (tInd i u params) s) ->
  query_fuel_bound wfΣ guards (task_args Γ
    (params ++ PCUICCumulativitySpec.record_projections i md id u params t)
    (List.rev (cstr_telescope i md cd u))) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t (tInd i u params) s <> None}.
Proof.
  intros typed constructor eta [typeFuel [[nI cache] typeSuccess]] arguments.
  depelim cache.
  assert (endpoint : A' = tInd i u params).
  { exact (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ cache1 _ _
      (dn_red_type Σ Γ _ _ s (dn_red_refl Σ Γ _) (dn_whnf_ind Σ Γ i u params))). }
  subst A'.
  exact (record_entry_fuel wfΣ guards Γ t t (tInd i u params)
    i u params md id cd nI s cache1 cache2 constructor eta
    (dn_red_refl Σ Γ t) normal
    (existT _ typeFuel (existT _ (existT _ nI
      (dn_type_red Σ Γ _ _ nI s cache1 cache2)) typeSuccess))
    (computational_whnf_typed_fuel _ _ _ normal typed) arguments).
Defined.

(** A total producer of computational certificates entails termination of
    the syntax evaluator, even if the producer uses another algorithm. *)
Theorem normalization_termination_from_computational_normalization
    (normalize : annotation_normalization_function (Σ := Σ)) :
  normalization_termination (sq wfΣ) guards.
Proof.
  intros Γ t A s typed sorted.
  (* the normalizer runs on squashed certificates now *)
  destruct (normalize Γ t A s (sq typed) (sq sorted)) as [n nA cert].
  exact (computational_normal_typed_fuel _ _ _ _ _ _ cert typed sorted).
Defined.

End TypedValidity.
