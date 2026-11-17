(* Distributed under the terms of the MIT license. *)
(** * Certification of computational normalization

    Source typing supplies the typing evidence required by each certified
    constructor. Certification preserves the computational term and type
    forms. It uses well-formedness and [DeepTypeCtorInjStatement]. *)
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
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICProjectionRetyping
 PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound PCUICNormalInjectivity
  PCUICQuotReductRetyping
 PCUICComputationalNormalSound PCUICComputationalNormalComparison
 PCUICComputationalReductionTyping PCUICChainCollapse.
From Stdlib Require Import ssreflect ssrbool.
(** Certification preserves both the term form and its recorded type form.
    Source typing and sorting are external premises of the computational
    relation. This contract does not assert normalization existence. *)
Definition ComputationalNormalCertification
    {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  forall Γ t A n nA s,
    typing Σ Γ t A ->
    typing Σ Γ A (tSort s) ->
    PCUICDeepNormal.normal_derivation Σ
      (PCUICDeepNormal.nj_normal Γ t n A nA s) ->
    TypingCertificates.deep_normal Σ Γ t n A nA s.

Module ComputationalCertification.
Module C := TypingCertificates.


Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Import ComputationalSoundness ComputationalComparison.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Certification.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ).
Let hQuot : QuotReductRetyping Σ := quot_reduct_retyping wfΣ hNorm hInj hHeads.

(** Telescope entries retain their declared sorts, including local
    definitions, whose bodies may be substituted into later entries. *)
Inductive certification_args_typing (Γ : context) : list term -> context -> Type :=
| cargs_nil : certification_args_typing Γ [] []
| cargs_ass na s A a args Δ :
  typing Σ Γ A (tSort s) -> typing Σ Γ a A ->
  certification_args_typing Γ args (subst_telescope [a] 0 Δ) ->
  certification_args_typing Γ (a :: args) (vass na s A :: Δ)
| cargs_def na s b A args Δ :
  typing Σ Γ A (tSort s) -> typing Σ Γ b A ->
  certification_args_typing Γ args (subst_telescope [b] 0 Δ) ->
  certification_args_typing Γ args (vdef na s b A :: Δ).
Derive Signature for certification_args_typing.

Lemma certification_args_typing_aux (tel : context) :
  forall Γ Δ ss args,
  wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
  subslet Σ Γ ss Δ ->
  ctx_inst (typing Σ) Γ args (subst_telescope ss 0 tel) ->
  certification_args_typing Γ args (subst_telescope ss 0 tel).
Proof.
  induction tel as [|[na [b|] T sd] tel ih]; intros Γ Δ ss args hw hsub hc.
  - cbn in hc |- *. depelim hc. constructor.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (substitution (Δ := []) hsub (unlift_TermTyp hj)) as hbs. cbn in hbs.
    pose proof (substitution (Δ := []) hsub (unlift_TypUniv hj)) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (subst0 ss b :: ss) (Δ ,, vdef na sd b T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vdef na sd b T) (subst0 ss b :: ss) args hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|exact hbs|].
    rw -(subst_app_telescope [subst0 ss b] ss 0 tel). exact ihres.
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (substitution (Δ := []) hsub (unlift_TypUniv hj)) as hTs. cbn in hTs.
    assert (hsub' : subslet Σ Γ (i :: ss) (Δ ,, vass na sd T)).
    { constructor; eassumption. }
    rw -(subst_app_telescope [i] ss 0 tel) in hc.
    pose proof (ih Γ (Δ ,, vass na sd T) (i :: ss) inst hw hsub' hc) as ihres.
    rw subst_telescope_cons. cbn. constructor; [exact hTs|eassumption|].
    rw -(subst_app_telescope [i] ss 0 tel). exact ihres.
Qed.

Lemma certification_args_typing_of_ctx_inst {Γ Ξ args} :
  wf_local Σ (Γ ,,, Ξ) -> ctx_inst (typing Σ) Γ args (List.rev Ξ) ->
  certification_args_typing Γ args (List.rev Ξ).
Proof.
  intros hw hc.
  pose proof (certification_args_typing_aux (List.rev Ξ) Γ [] [] args) as h.
  rw subst_telescope_empty List.rev_involutive in h. cbn in h.
  apply h; [exact hw| |exact hc]. constructor.
Qed.

(** The induction also certifies types, neutrals, and auxiliary walks.
    A neutral reconstructs its inferred type from any source typing. A spine
    keeps typing of the full application so its arguments can be recovered. *)
Definition certification_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => forall T, typing Σ Γ t T -> C.whred1 Σ Γ t u
  | nj_red Γ t u => forall T, typing Σ Γ t T -> C.whred Σ Γ t u
  | nj_whne Γ t => forall T, typing Σ Γ t T -> C.whne Σ Γ t
  | nj_whnf Γ t => forall T, typing Σ Γ t T -> C.whnf Σ Γ t
  | nj_red_type Γ A A' s => typing Σ Γ A (tSort s) -> C.deep_red_type Σ Γ A A' s
  | nj_red_term Γ t t' A s => typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
      C.deep_red_term Σ Γ t t' A s
  | nj_type Γ A n s => forall s0, typing Σ Γ A (tSort s0) ->
      typing Σ Γ A (tSort s) × C.deep_type Σ Γ A n s
  | nj_type_whnf Γ A n s => forall s0, typing Σ Γ A (tSort s0) ->
      typing Σ Γ A (tSort s) × C.deep_type_whnf Σ Γ A n s
  | nj_normal Γ t n A nA s => typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
      C.deep_normal Σ Γ t n A nA s
  | nj_normal_whnf Γ t n A nA s => typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
      C.deep_normal_whnf Σ Γ t n A nA s
  | nj_neutral Γ t n A s => forall T, typing Σ Γ t T ->
      typing Σ Γ t A × typing Σ Γ A (tSort s) × C.deep_neutral Σ Γ t n A s
  | nj_spine Γ h T args n T' => forall U, typing Σ Γ (mkApps h args) U -> typing Σ Γ h T ->
      typing Σ Γ (mkApps h args) T' × C.deep_spine Σ Γ h T args n T'
  | nj_args Γ args Δ n => certification_args_typing Γ args Δ -> C.deep_args Σ Γ args Δ n
  | nj_prims Γ A nA s values n => typing Σ Γ A (tSort s) -> All (fun v => typing Σ Γ v A) values -> C.deep_prims Σ Γ A nA s values n
  | nj_context Γ Δ n => wf_local Σ (Γ ,,, Δ) -> C.deep_context Σ Γ Δ n
  | nj_branches Γ ci md id p k ctors brs n =>
      comp_branch_typings (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p) k ctors brs ->
      C.deep_branches Σ Γ ci md id p k ctors brs n
  | nj_mfix Γ Ξ defs n => wf_local Σ (Γ ,,, Ξ) ->
      All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
      All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) defs -> C.deep_mfix Σ Γ Ξ defs n
  end.

(** Computational conversion transports source typing along reduction. *)
Lemma computation_red_sound {Γ t u T} (hr : whred Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  exact (comp_residuals_whred_sound wfΣ hNorm hInj hr
    (normal_derivation_comp_residuals wfΣ hNorm hInj hHeads hr)).
Qed.

Lemma computation_step_sound {Γ t u T} (hr : whred1 Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof. exact (computation_red_sound (dn_red_step Σ Γ t u u hr (dn_red_refl Σ Γ u))). Qed.

Lemma computation_type_red_sound {Γ A B s s0}
    (hr : deep_red_type Σ Γ A B s) :
  typing Σ Γ A (tSort s0) ->
  typing Σ Γ B (tSort s0) × convSpec0 typing Σ Γ  A B (tSort s0).
Proof.
  exact (comp_deep_red_type_conv wfΣ hNorm hInj hr
    (normal_derivation_comp_residuals wfΣ hNorm hInj hHeads hr)).
Qed.

Lemma computation_term_red_sound {Γ t u A s T}
    (hr : deep_red_term Σ Γ t u A s) :
  typing Σ Γ t T -> typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  exact (comp_deep_red_term_conv wfΣ hNorm hInj hr
    (normal_derivation_comp_residuals wfΣ hNorm hInj hHeads hr)).
Qed.

Lemma certification_ind_args {Γ i u args md id T} :
  declared_inductive Σ i md id -> typing Σ Γ (tInd i u args) T ->
  certification_args_typing Γ args (List.rev (ind_telescope md id u)).
Proof.
  intros hd ht.
  destruct (typing_ind_args ht i u args eq_refl) as [md' [id' [hd' [cu hc]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  exact (certification_args_typing_of_ctx_inst
    (conv_boundary_ind_telescope (typing_wf_local ht) hd cu).1 hc).
Qed.

Lemma certification_case_parts {Γ ci p c brs T md id ps} :
  declared_inductive Σ ci.(ci_ind) md id ->
  normal_case_constraints Σ ci p ps md id ->
  typing Σ Γ (tCase ci p c brs) T ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ×
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
    (case_predicate_context ci.(ci_ind) md id p) ×
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_predicate_term ci md id p) brs ×
  typing Σ Γ (case_result_type ci md id p p.(pindices) c) (tSort ps) ×
  typing Σ Γ (tCase ci p c brs) (case_result_type ci md id p p.(pindices) c).
Proof.
  intros hd hn ht.
  destruct (annotated_case_parts ht) as [ps0 [md0 [id0 [hd0 [hp [hc [hs hb]]]]]]].
  assert (md0 = md /\ id0 = id) as [-> ->].
  { pose proof hd as hg. pose proof hd0 as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (eps0 : p.(psort) = ps0) by (destruct hs; assumption).
  assert (eps : ps0 = ps) by (rw -eps0; exact (ncc_sort _ _ _ _ _ _ hn)). subst ps0.
  pose proof (case_type_sorting hd hp hs hc) as hr.
  rw (ncc_sort _ _ _ _ _ _ hn) in hp, hs, hb, hr.
  refine (hp, (hc, (hs, (hb, (hr, _))))).
  exact (type_Case Σ Γ ci p c brs p.(pindices) ps md id hd hp hc (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) hr).
Qed.

Lemma certification_case_branches {Γ ci p md id brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
    (case_predicate_term ci md id p) brs ->
  comp_branch_typings (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p)
    0 id.(ind_ctors) brs.
Proof.
  intros [_ hall]. unfold comp_branch_typings.
  eapply All2i_impl; [exact hall|]. intros i cd br hx. exact hx.2.
Qed.

Lemma certification_irrelevant_ind_sort {Γ ind u args md id T} :
  declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tInd ind u args) T -> typing Σ Γ (tInd ind u args) (tSort sSProp).
Proof.
  intros hd hr ht.
  destruct (annotated_ind_declared_relevance wfΣ hd hr ht) as [s [hs [he]]].
  destruct s; [exact hs|discriminate he|discriminate he].
Qed.

Definition certification_case_data_typing {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs) : Type :=
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
  typing Σ Γ (tCase ci p c brs)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ×
  wf_local Σ (ic_context d) ×
  typing Σ (ic_context d) (ic_left d) (tSort p.(psort)) ×
  typing Σ (ic_context d) (ic_right d) (tSort p.(psort)).

Lemma certification_case_data_typing_from_source {Γ ci p c brs T}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ Γ (tCase ci p c brs) T -> certification_case_data_typing d.
Proof.
  intro ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = ic_mdecl d /\ id = ic_idecl d) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hs; assumption). subst ps.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (type_Case Σ Γ ci p c brs p.(pindices) p.(psort)
    d.(ic_mdecl) d.(ic_idecl) hd hp hc (case_side_conditions_c_of hs) (case_branch_typing_c_of hb) hsort) as hsource.
  pose proof (annotated_typing_boundary hc) as [r hI].
  pose proof (annotated_ind_is_irrelevant wfΣ hd (ic_relevance d) hI) as hirr.
  destruct hb as [_ hall].
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl)).
  { rw (ic_one_constructor d). reflexivity. }
  assert (hbr : nth_error brs 0 = Some d.(ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)). }
  destruct (All2i_nth_error hall hcd hbr) as [_ [hwbr [hbbr hbrsort]]].
  pose proof (weakening Σ Γ
    (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1
    _ _ wfΣ hwbr hsort) as hl.
  cbn in hl.
  unfold certification_case_data_typing.
  refine (hc, (hirr, (hsource, (hwbr, (hl, hbrsort))))).
Qed.

(** Keep the guard context, terms, and reduct identical to the
    computational record while adding their recovered typing evidence. *)
Definition certified_case_data {Γ ci p c brs}
    (d : irrelevant_case_data Σ Γ ci p c brs)
    (ht : certification_case_data_typing d) : C.irrelevant_case_data Σ Γ ci p c brs :=
  {| C.ic_mdecl := d.(ic_mdecl); C.ic_idecl := d.(ic_idecl);
     C.ic_cdecl := d.(ic_cdecl); C.ic_branch := d.(ic_branch);
     C.ic_sort := p.(psort); C.ic_declared := d.(ic_declared);
     C.ic_relevance := d.(ic_relevance); C.ic_elimination := d.(ic_elimination);
     C.ic_scrutinee := ht.1; C.ic_irrelevant := ht.2.1;
     C.ic_one_constructor := d.(ic_one_constructor); C.ic_one_branch := d.(ic_one_branch);
     C.ic_case_typing := ht.2.2.1; C.ic_context_wf := ht.2.2.2.1;
     C.ic_left_typing := ht.2.2.2.2.1; C.ic_right_typing := ht.2.2.2.2.2 |}.

(** The head's product and the stored one have comparing normal forms at the
    product sort, so comparison soundness converts them there. *)
Lemma certification_app_compatible {Γ na sA sB A B na' sA' sB' A' B' S nTf nA nB} :
  wf_sort Σ S -> isSortRel sA na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_derivation Σ (nj_type Γ (tProd na' sA' sB' A' B') nTf S) ->
  normal_derivation Σ (nj_type Γ A nA sA) ->
  normal_derivation Σ (nj_type (Γ ,, vass na sA A) B nB sB) ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sA sB nA nB) = true ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort S) ->
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)) ->
  convSpec0 typing Σ Γ  (tProd na' sA' sB' A' B') (tProd na sA sB A B)
    (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros w r e hT hA hB eq t1 t2.
  pose (hp := dn_type_prod Σ Γ na sA sB A B S nA nB w r e hA hB).
  pose (hd := dn_type_red Σ Γ _ _ _ S
    (dn_red_type Σ Γ _ _ S (dn_red_refl Σ Γ _) (dn_whnf_prod Σ Γ na sA sB A B)) hp).
  pose proof (normal_derivation_comp_comparison_sound wfΣ hNorm hInj hT) as hs.
  cbn [comp_comparison_property] in hs. destruct hs as [hs _].
  pose proof (t2' := typing_retype_sort_eqb wfΣ w e t2).
  pose proof (hs Γ Γ _ _ _ S S (normal_ctx_bridge_refl (typing_wf_local t1)) hT hd t1 t2' eq
    (normal_derivation_comp_residuals wfΣ hNorm hInj hHeads hT)
    (normal_derivation_comp_residuals wfΣ hNorm hInj hHeads hd)) as c.
  apply conv_Sym. exact (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ c) t2).
Qed.

(** A term of a certified type whose normal form is a sort up to lifts is a
    type of that sort: the type reduces to a chain of lifts over the sort,
    and [type_Lower] peels the lifts (TO_REVIEW 1.12, note 17). *)
Lemma certification_type_whnf_sort_el {Γ W n S} :
  C.deep_type_whnf Σ Γ W n S ->
  forall t u s, typing Σ Γ t W -> wf_sort Σ s ->
  normal_type_el_eqb Σ u (nfSort s) S n = true -> typing Σ Γ t (tSort s).
Proof.
  induction n in Γ, W, S |- *; unfold C.deep_type_whnf; intros h t u s0 ht ws hel.
  all: depelim h; try (cbn in hel; discriminate hel);
    try match goal with H : _ = _ |- _ => discriminate H end;
    try match goal with H : nfSort _ = nfSort _ |- _ => injection H; intros; subst end;
    try match goal with H : nfUp _ _ _ = nf_up _ _ _ |- _ => symmetry in H end;
    try match goal with H : nf_up _ _ _ = nfUp _ _ _ |- _ =>
      destruct (nf_up_nfUp_inv _ _ _ _ _ _ H) as [[? [? ?]] _]; clear H; subst end.
  all: try (match goal with
    | H : C.certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ H) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  all: try nf_up_absurd.
  all: try (cbn in hel; rw andb_false_r in hel; discriminate hel).
  - cbn in hel. apply andb_true_iff in hel. destruct hel as [_ hel].
    exact (typing_retype_sort_eqb wfΣ ws hel ht).
  - rw normal_type_el_eqb_up_r in hel.
    match goal with H : typing Σ Γ (tUp _ _ _) (tSort _) |- _ =>
      destruct (inversion_tUp H) as [hX [wb lab]] end.
    eapply IHn; [eassumption| |exact ws|exact hel].
    exact (type_Lower _ _ _ _ _ _ ht hX wb lab).
Qed.

Lemma certification_type_sort_el {Γ A n S} :
  C.deep_type Σ Γ A n S ->
  forall t u s, typing Σ Γ t A -> wf_sort Σ s ->
  normal_type_el_eqb Σ u (nfSort s) S n = true -> typing Σ Γ t (tSort s).
Proof.
  unfold C.deep_type. intros h u u0 s0 hu ws hel.
  depelim h. depelim h1.
  pose proof (conv_typing wfΣ _  _ _ _ c).2 as hA'.
  exact (certification_type_whnf_sort_el h2 u u0 s0
    (type_Conv Σ Γ u A A' S hu hA' c) ws hel).
Qed.

Theorem computational_derivation_certification {j} (h : normal_derivation Σ j) :
  certification_property j.
Proof.
  induction h; cbn [certification_property] in *.
  all: try solve [intros; econstructor; eauto].
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_iota with (mdecl := mdecl) (idecl := idecl) (indices := p.(pindices)) (T := T); eassumption. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    change (C.whred1 Σ Γ (tCase ci p c brs) (C.ic_reduct dc)).
    destruct (annotated_typing_boundary hdty.1) as [s0 hI].
    eapply C.dn_iota_irrel with (nl := nl) (nr := nr).
    - exact (IHh1 _ hdty.2.2.2.2.1).2.
    - exact (IHh2 _ hdty.2.2.2.2.2).2.
    - exact e.
    - exact (IHh3 (certification_ind_args (ic_declared d) hI)). }
  1:{ intros T ht. eapply C.dn_cofix_proj.
    - exact ht.
    - exact (cofix_projection_reduct_typing wfΣ ht e).
    - exact e. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    eapply C.dn_proj.
    - exact ht.
    - exact (projected_field_retyping wfΣ hNorm hInj Γ p u pars s args u' arg e e0 T ht).
    - exact e.
    - exact hd.
    - eapply (constructor_telescope_at_compared_instance wfΣ
        (declared_projection_constructor' hd) hc cu).
      apply (proj1 (normal_instance_eqb_spec Σ _ _)).
      exact (normal_form_eqb_sym Σ _ _ e0).
    - exact e0. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht e1) as [ha hA].
    eapply C.dn_fix; try eassumption.
    exists a.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht.
    assert (hnth : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e0 nth_error_app2; [lia|]. rw Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_argument ht hnth) as [ha hA].
    eapply C.dn_fix_arg; try eassumption.
    - exists a.(aa_sdom). split; [assumption|now constructor].
    - exact (IHh _ ha). }
  (* the quotient reductions: the matched node's typing is read off the spine
     and the reduct's off the retyping statement *)
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_quot_lift with (Tq := n6.(aa_dom));
      [| | | | |exact ha| | | |exact ht|]; [| | | |eassumption| |eassumption|eassumption|];
      [eassumption|eassumption|eassumption|eassumption| |].
    - exists n6.(aa_sdom). split; [assumption|now constructor].
    - eapply (fst hQuot); [| | | | | |exact ht]; [| | | |eassumption|]; eassumption. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_quot_lift_arg with (Tq := n6.(aa_dom));
      [eassumption|eassumption|exact ha| |exact (IHh _ ha)].
    exists n6.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_quot_ind with (Tq := n5.(aa_dom));
      [| | | | | |exact ha| | |exact ht|]; try eassumption.
    - exists n5.(aa_sdom). split; [assumption|now constructor].
    - eapply (snd hQuot); [| | | | | | |exact ht]; [| | | |eassumption| |]; eassumption. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_quot_ind_arg with (Tq := n5.(aa_dom));
      [eassumption|eassumption|exact ha| |exact (IHh _ ha)].
    exists n5.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    apply C.dn_step_app. exact (IHh _ hf). }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_step_case; [exact d|exact e|exact hc|exact (IHh _ hc)]. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    apply C.dn_step_proj. exact (IHh _ hc). }
  1:{ intros T ht. eapply C.dn_red_step.
    - exact (IHh1 _ ht).
    - exact (IHh2 _ (computation_step_sound h1 ht).1). }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    apply C.dn_whne_app; [exact (IHh _ hf)|exact e|exact e0]. }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_whne_case; [exact d|exact e|exact hc|exact (IHh _ hc)]. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    destruct (annotated_typing_boundary hdty.1) as [s0 hI].
    eapply C.dn_whne_case_irrel with (d := dc) (nl := nl) (nr := nr).
    - exact (IHh1 _ hdty.2.2.2.2.1).2.
    - exact (IHh2 _ hdty.2.2.2.2.2).2.
    - exact e.
    - exact (IHh3 (certification_ind_args (ic_declared d) hI)). }
  1:{ intros T ht.
    destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
    eapply C.dn_whne_case_empty with (mdecl := mdecl) (idecl := idecl); eassumption. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc _]]]]]]].
    apply C.dn_whne_proj. exact (IHh _ hc). }
  1:{ intros T ht.
    destruct (nth_error args narg) as [a0|] eqn:ea.
    - rw nth_error_map ea in e0. cbn in e0. noconf e0.
      pose proof (annotated_mkApps_argument ht ea).1 as ha.
      eapply C.dn_whne_fix_stuck; [exact e| |exact (IHh _ ha)].
      rw nth_error_map ea. reflexivity.
    - rw nth_error_map ea in e0. discriminate e0. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht e0) as [ha hA].
    eapply C.dn_whne_fix_irrel; try eassumption.
    exists a.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht.
    pose proof (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl).1 as ha.
    eapply C.dn_whne_quot_lift_stuck; [eassumption|eassumption|exact (IHh _ ha)|eassumption]. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply C.dn_whne_quot_lift_irrel with (Tq := n6.(aa_dom));
      [eassumption|eassumption|exact ha|].
    exists n6.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht.
    pose proof (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl).1 as ha.
    eapply C.dn_whne_quot_ind_stuck; [eassumption|eassumption|exact (IHh _ ha)|eassumption]. }
  1:{ intros T ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply C.dn_whne_quot_ind_irrel with (Tq := n5.(aa_dom));
      [eassumption|eassumption|exact ha|].
    exists n5.(aa_sdom). split; [assumption|now constructor]. }
  1:{ intros T ht. apply C.dn_whnf_ne. exact (IHh _ ht). }
  1:{ intros hA.
    destruct (computation_red_sound h1 hA) as [hA' hc].
    apply C.dn_red_type; [exact hA|exact (IHh1 _ hA)|exact (IHh2 _ hA')|exact hc]. }
  1:{ intros hA ht.
    destruct (computation_red_sound h1 ht) as [ht' hc].
    apply C.dn_red_term; [exact hA|exact ht|exact (IHh1 _ ht)|exact (IHh2 _ ht')|exact hc]. }
  1:{ intros s0 hA.
    destruct (computation_type_red_sound h1 hA) as [hA'0 hc].
    destruct (IHh2 _ hA'0) as [hA' hcert].
    pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ hc) hA') as hback.
    pose proof (conv_typing wfΣ _  _ _ _ hback).2 as hAs.
    split; [exact hAs|].
    eapply C.dn_type_red; [exact (IHh1 hAs)|exact hcert]. }
  1:{ intros s0 hsort.
    assert (hcanonical : typing Σ Γ (tSort s) (tSort (Sort.super s)))
      by exact (type_Sort Σ Γ s (typing_wf_local hsort) w).
    pose proof (typing_retype_sort_eqb wfΣ w0 e hcanonical) as hS.
    split; [exact hS|]. eapply C.dn_type_sort; eassumption. }
  1:{ intros s0 hprod.
    destruct (inversion_tProd hprod) as [hj hB].
    pose proof (typing_retype_sort_eqb wfΣ w e0
      (type_Prod Σ Γ na A B sA sB hj hB)) as hS.
    split; [exact hS|]. eapply C.dn_type_prod.
    - exact hS.
    - exact e0.
    - exact (IHh1 _ (unlift_TypUniv hj)).2.
    - exact (IHh2 _ hB).2. }
  1:{ intros s0 ht.
    pose proof (typing_retype_sort_eqb wfΣ w e0 (annotated_ind_node_sort wfΣ d ht)) as hS.
    split; [exact hS|]. eapply C.dn_type_ind.
    - exact d.
    - exact e.
    - exact hS.
    - exact e0.
    - exact (IHh (certification_ind_args d ht)). }
  1:{ intros s0 ht.
    pose proof (typing_retype_sort_eqb wfΣ w e0 (annotated_ind_node_sort wfΣ d ht)) as hS.
    split; [exact hS|]. eapply C.dn_type_indV.
    - exact d.
    - exact e.
    - exact hS.
    - exact e0.
    - exact (IHh (certification_ind_args d ht)). }
  1:{ intros s0 ht.
    destruct (IHh3 _ ht) as [htA' [hA'S hcert]].
    destruct (IHh1 _ hA'S) as [_ hcertT].
    pose proof (certification_type_sort_el hcertT A _ s htA' w e) as hAs.
    split; [exact hAs|]. eapply C.dn_type_neutral.
    - exact hAs.
    - exact (IHh2 _ ht).
    - exact hcert.
    - exact hcertT.
    - exact e. }
  1:{ intros hA ht.
    destruct (computation_type_red_sound h1 hA) as [hA' hcA].
    pose proof (type_Conv Σ Γ t A A' s ht hA' hcA) as htA'.
    destruct (computation_term_red_sound h2 htA') as [ht' hc].
    eapply C.dn_normal_red.
    - exact (IHh1 hA).
    - exact (IHh2 hA' htA').
    - exact (IHh3 hA' ht').
    - exact e. }
  1:{ intros hA ht. apply C.dn_normal_proof; [exact ht|exact (IHh _ hA).2]. }
  1:{ intros hA ht. apply C.dn_normal_sort.
    - exact ht.
    - exact (IHh _ hA).2.
    - exact e. }
  1:{ intros hA ht.
    destruct (inversion_tProd ht) as [hj hB].
    eapply C.dn_normal_prod.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact e0.
    - exact (IHh2 _ (unlift_TypUniv hj)).2.
    - exact (IHh3 _ hB).2. }
  1:{ intros hA ht.
    destruct (inversion_tProd hA) as [hj hB].
    eapply C.dn_normal_fun.
    - exact ht.
    - exact hA.
    - exact e0.
    - exact (IHh2 _ (unlift_TypUniv hj)).2.
    - exact (IHh3 _ hB).2.
    - exact (IHh4 hB (comp_eta_expansion_typing wfΣ hA ht)). }
  1:{ intros hA ht.
    eapply C.dn_normal_ind.
    - exact d.
    - exact e.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact e0.
    - exact (IHh2 (certification_ind_args d ht)). }
  1:{ intros hA ht.
    eapply C.dn_normal_indV.
    - exact d.
    - exact e.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact e0.
    - exact (IHh2 (certification_ind_args d ht)). }
  1:{ intros hA ht.
    pose proof (constructor_telescope_typing wfΣ d ht) as hc.
    pose proof (type_Construct Σ Γ i k u args mdecl idecl cdecl
      (typing_wf_local ht) d c hc) as hcanonical.
    destruct (annotated_typing_boundary hcanonical) as [s0 hT].
    eapply C.dn_normal_construct.
    - exact d.
    - exact e.
    - exact e0.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact (IHh2 (certification_args_typing_of_ctx_inst
        (conv_boundary_cstr_telescope (typing_wf_local ht) d c) hc)).
    - exact (IHh3 _ hT).2.
    - exact e1.
    - exact e2. }
  1:{ intros hA ht.
    pose proof (constructor_telescope_typing wfΣ d ht) as hc.
    pose proof (type_Construct Σ Γ i k u args mdecl idecl cdecl
      (typing_wf_local ht) d c hc) as hcanonical.
    destruct (annotated_typing_boundary hcanonical) as [s0 hT].
    eapply C.dn_normal_constructV.
    - exact d.
    - exact e.
    - exact e0.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact (IHh2 (certification_args_typing_of_ctx_inst
        (conv_boundary_cstr_telescope (typing_wf_local ht) d c) hc)).
    - exact (IHh3 _ hT).2.
    - exact e1. }
  1:{ intros hA ht. eapply C.dn_normal_prim_int; [exact e|exact ht|exact (IHh _ hA).2]. }
  1:{ intros hA ht. eapply C.dn_normal_prim_float; [exact e|exact ht|exact (IHh _ hA).2]. }
  1:{ intros hA ht. eapply C.dn_normal_prim_string; [exact e|exact ht|exact (IHh _ hA).2]. }
  1:{ intros hA ht.
    destruct (prim_typing_hyps_of ht) as (c1 & cd1 & _ & _ & _ & hyps).
    depelim hyps.
    eapply C.dn_normal_prim_array; [exact e|exact ht|exact (IHh1 _ hA).2| | |].
    - exact (IHh2 _ hty).2.
    - exact (IHh3 hty hdef).
    - exact (IHh4 hty hvalue). }
  1:{ intros hA ht.
    pose proof (comp_record_eta_instantiation wfΣ Γ ind mdecl idecl cdecl
      u params t s d e hA ht) as hc.
    pose proof (annotated_scrutinee_instance (proj1 d) ht) as cu.
    eapply C.dn_normal_record.
    - exact d.
    - exact e.
    - exact ht.
    - exact (IHh2 _ hA).2.
    - exact (IHh3 (certification_args_typing_of_ctx_inst
        (conv_boundary_cstr_telescope (typing_wf_local ht) d cu) hc)). }
  1:{ intros hA ht.
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_cofix_block hhead) as [hg [htys [hbods hwf]]].
    pose proof (type_CoFix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf) as hh.
    destruct (IHh3 _ ht hh) as [htT hsp].
    destruct (annotated_typing_boundary htT) as [s0 hT].
    eapply C.dn_normal_cofix.
    - exact e.
    - exact d.
    - exact e0.
    - exact ht.
    - exact hg.
    - exact htys.
    - exact hbods.
    - exact hwf.
    - exact (IHh1 _ hA).2.
    - exact (IHh2 (wf_local_fix_context (typing_wf_local ht) hbods) htys hbods).
    - exact hsp.
    - exact (IHh4 _ hT).2.
    - exact e1.
    - exact e2. }
  1:{ intros hA ht.
    destruct (IHh2 _ ht) as [htA' [hA' hn]].
    eapply C.dn_normal_neutral.
    - exact ht.
    - exact (IHh1 _ hA).2.
    - exact y.
    - exact e0.
    - exact hn.
    - exact (IHh3 _ hA').2.
    - exact e1.
    - exact e. }
  1:{ intros T ht.
    pose proof (type_Rel Σ Γ i decl (typing_wf_local ht) e) as hc.
    destruct (annotated_typing_boundary hc) as [s0 hA].
    destruct (IHh2 _ hA) as [hAs hcert].
    refine (hc, (hAs, _)). eapply C.dn_neutral_rel.
    - exact e.
    - exact (IHh1 _ ht).
    - exact hAs.
    - exact e0. }
  1:{ intros T ht.
    pose proof (type_Const Σ Γ c u decl (typing_wf_local ht) d c0) as hc.
    destruct (annotated_typing_boundary hc) as [s0 hA].
    destruct (IHh2 _ hA) as [hAs hcert].
    refine (hc, (hAs, _)). eapply C.dn_neutral_const.
    - exact d.
    - exact hc.
    - exact (IHh1 _ ht).
    - exact hAs. }
  1:{ intros T ht.
    destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
    destruct (IHh2 _ hf) as [hfT [hTf hn]].
    pose proof (hProd := type_Prod Σ Γ na A B sA sB hj hB).
    assert (compatible : convSpec0 typing Σ Γ  (tProd na' sA' sB' A' B')
      (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB))).
    { eapply certification_app_compatible; eassumption. }
    (* the head's product and the stored one have convertible components, so
       the argument also has the head's domain as a type, and the result type
       read off the head's product is convertible to the stored codomain's *)
    destruct (type_ctor_inj_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
      _ _ _ hProd hTf (conv_Sym typing Σ Γ  _ _ _ compatible))
      as [_ [_ [_ [_ [_ [cA cB]]]]]].
    destruct (inversion_tProd hTf) as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_chain_with_sortings cA (chain_target_sortings_of wfΣ cA) _ ha).
    pose proof (type_App Σ Γ f na A B sA sB a hj hB hf ha) as hc.
    pose proof (hres := substitution0 (wfΣ := wfΣ) hB' ha').
    pose proof (cBa := chain_substitution_0 wfΣ ha cB).
    pose proof (hc' := type_chain_with_sortings cBa
      (chain_target_sortings_of wfΣ cBa) _ hc).
    refine (hc', (hres, _)). eapply C.dn_neutral_app.
    - exact (IHh1 _ ht).
    - exact e.
    - exact hj.
    - exact compatible.
    - exact hn.
    - exact (IHh4 _ (unlift_TypUniv hj)).2.
    - exact (IHh5 _ hB).2.
    - exact (IHh6 (unlift_TypUniv hj) ha).
    - exact e1.
    - exact (IHh3 _ hTf).2.
    - exact (IHh7 hA' ha').
    - exact hc'.
    - exact hres. }
  1:{ intros T ht.
    destruct (annotated_projection_inversion ht)
      as [md [id [cd [pd [hd [cu [hc [hlen [hip [hs [heq hr]]]]]]]]]]].
    destruct (annotated_projection_unique hd d) as [-> [-> [-> ->]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh4 _ hc) as [hcTc [hTc hn]].
    pose proof (conv_boundary_cstr_telescope (typing_wf_local ht)
      (declared_projection_constructor' d) cu) as hwpars.
    unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    pose proof (All_local_env_app_inv hwpars).1 as hwP.
    pose proof (type_Proj Σ Γ p c u mdecl idecl cdecl pdecl params s
      d cu hc hlen hip hs heq) as hcanonical.
    destruct (projection_retyping_sorted wfΣ hNorm hInj hcanonical hs d hcTc) as [hread hreadsorted].
    refine (hread, (hreadsorted, _)). eapply C.dn_neutral_proj.
    - exact d.
    - exact cu.
    - exact hlen.
    - exact (IHh1 _ ht).
    - exact (IHh2 _ hI).2.
    - exact (IHh3 (certification_args_typing_of_ctx_inst hwP hip)).
    - apply conv_Sym. destruct (chain_ind_collapse wfΣ hNorm hInj (IHh2 _ hI).1
        (typing_unique wfΣ Γ c _ _ hc hcTc)) as [heads|lifted]; [exact heads|].
      exfalso. exact (var_nodes_projection_absurd wfΣ d lifted).
    - exact hn.
    - exact (IHh6 _ hs).2.
    - exact heq.
    - assumption.
    - exact (IHh5 _ hTc).2.
    - exact (projection_retyping wfΣ hNorm hInj hcanonical d hcTc).1.
    - exact (IHh7 _ hreadsorted).2.
    - exact hread. }
  1:{ intros T ht.
    destruct (certification_case_parts d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    destruct (IHh7 _ hc) as [hcTc [hTc hn]].
    pose proof hb as hbranches.
    rw -(ncc_sort _ _ _ _ _ _ n) in hbranches.
    pose proof (certification_case_branches hbranches) as hbt.
    refine (hcanonical, (hR, _)). eapply C.dn_neutral_case.
    - exact d.
    - exact e.
    - exact hcanonical.
    - exact hc.
    - exact hs.
    - exact hb.
    - exact (IHh1 _ ht).
    - exact (IHh2 (certification_ind_args d hI)).
    - exact (IHh3 (typing_wf_local hp)).
    - exact (IHh4 _ hp).2.
    - exact (IHh5 hbt).
    - exact (IHh6 _ hI).2.
    - exact hn.
    - exact (IHh8 _ hTc).2.
    - exact e1.
    - exact y.
    - exact e0. }
  1:{ intros T ht.
    pose proof (certification_case_data_typing_from_source d ht) as hdty.
    set (dc := certified_case_data d hdty).
    destruct (certification_case_parts (ic_declared d) n ht)
      as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort (ic_declared d) (ic_relevance d) hI) as hProp.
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
    refine (hcanonical, (hR, _)).
    eapply C.dn_neutral_case_irrel with (d := dc).
    - exact (IHh1 _ hdty.2.2.2.2.1).2.
    - exact (IHh2 _ hdty.2.2.2.2.2).2.
    - exact e.
    - exact hs.
    - exact hb.
    - exact (IHh3 (certification_ind_args (ic_declared d) hI)).
    - exact (IHh4 (typing_wf_local hp)).
    - exact (IHh5 _ hp).2.
    - exact (IHh6 hbt).
    - exact (IHh7 hProp hc). }
  1:{ intros T ht.
    destruct (certification_case_parts d n ht) as [hp [hc [hs [hb [hR hcanonical]]]]].
    destruct (annotated_typing_boundary hc) as [s0 hI].
    pose proof (certification_irrelevant_ind_sort d e0 hI) as hProp.
    refine (hcanonical, (hR, _)). eapply C.dn_neutral_case_empty.
    - exact d.
    - exact e.
    - exact e0.
    - exact hcanonical.
    - exact hc.
    - exact hs.
    - exact hb.
    - exact (IHh1 (certification_ind_args d hI)).
    - exact (IHh2 (typing_wf_local hp)).
    - exact (IHh3 _ hp).2.
    - exact (IHh4 hProp hc). }
  1:{ intros T ht.
    destruct (annotated_mkApps_head ht) as [U hhead].
    destruct (typing_fix_block hhead) as [hg [htys [hbods [hwf hobs]]]].
    pose proof (type_Fix Σ Γ mfix idx decl (typing_wf_local ht)
      hg e htys hbods hwf hobs) as hh.
    destruct (IHh3 _ ht hh) as [htA hsp].
    destruct (annotated_typing_boundary htA) as [s0 hA].
    destruct (IHh4 _ hA) as [hAs hcert].
    refine (htA, (hAs, _)). eapply C.dn_neutral_fix.
    - exact e.
    - exact htA.
    - exact hAs.
    - exact hg.
    - exact htys.
    - exact hbods.
    - exact hwf.
    - exact hobs.
    - exact (IHh1 _ ht).
    - exact (IHh2 (wf_local_fix_context (typing_wf_local ht) hbods) htys hbods).
    - exact hsp. }
  1:{ (* a lowering of the neutral's lifted inductive type (note 44) *)
    intros T ht.
    destruct (IHh _ ht) as [htU [hU hn]].
    destruct (inversion_tUp hU) as [hI [hw hl]].
    refine (type_Lower _ _ _ _ _ _ htU hI hw hl, (hI, _)).
    eapply C.dn_neutral_lower; eassumption. }
  1:{ intros T ht.
    destruct (IHh1 _ ht) as [htA [hA hn]].
    destruct (computation_type_red_sound h2 hA) as [hA' hc].
    pose proof (type_Conv Σ Γ t A A' s htA hA' hc) as htA'.
    refine (htA', (hA', _)). eapply C.dn_neutral_red.
    - exact hn.
    - exact (IHh2 hA).
    - exact hA'. }
  1:{ intros U ht hh. exact (hh, C.dn_spine_nil Σ Γ h T). }
  1:{ intros U ht hh.
    change (typing Σ Γ (mkApps
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h1 a.(aa_arg)) args) U) in ht.
    destruct (annotated_mkApps_head ht) as [V happ].
    destruct (inversion_App_parts happ) as [hj [hB [hf ha]]].
    destruct (annotated_typing_boundary hh) as [s0 sortedT].
    destruct (IHh1 _ sortedT) as [hTs hTcert].
    (* the head is typed at the product its incoming type reduces to, whose
       components are convertible to the stored annotation's, so the argument
       has that product's domain as a type and the application its codomain *)
    destruct (computation_type_red_sound h6 hTs) as [hP' hcP].
    pose proof (hfP := type_Conv Σ Γ _ _ _ _ hh hP' hcP).
    pose proof (hProd := type_Prod Σ Γ a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) hj hB).
    destruct (chain_product_collapse wfΣ hNorm hInj hProd
      (typing_unique wfΣ Γ h1 _ _ hf hfP)) as [cA cB].
    destruct (inversion_tProd hP') as [hj' hB'].
    pose proof (hA' := unlift_TypUniv hj').
    pose proof (ha' := type_chain_with_sortings cA (chain_target_sortings_of wfΣ cA) _ ha).
    pose proof (type_App Σ Γ h1 a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) a.(aa_arg) hj hB hf ha) as hc.
    pose proof (hc' := type_chain_with_sortings (cB _ ha)
      (chain_target_sortings_of wfΣ _) _ hc).
    destruct (IHh8 _ ht hc') as [htT' hsp].
    refine (htT', _). eapply C.dn_spine_cons.
    - exact hh.
    - exact hf.
    - exact (IHh2 _ (unlift_TypUniv hj)).2.
    - exact (IHh3 _ hB).2.
    - exact (IHh4 (unlift_TypUniv hj) ha).
    - exact (IHh5 hTs).
    - exact (IHh6 _ hA').2.
    - exact (IHh7 hA' ha').
    - exact hc'.
    - exact hsp.
    - eassumption.
    - exact hTcert. }
  1:{ intro hc. depelim hc. eapply C.dn_args_ass.
    - exact (IHh1 _ t).2.
    - exact (IHh2 t t0).
    - exact (IHh3 hc). }
  1:{ intro hc. depelim hc. apply C.dn_args_def. exact (IHh hc). }
  1:{ intros hA hw. depelim hw. apply C.dn_prims_cons; [exact (IHh1 hA t)|exact (IHh2 hA hw)]. }
  1:{ intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    apply C.dn_context_assum.
    - exact (IHh1 hw').
    - exact (IHh2 _ (unlift_TypUniv hj)).2. }
  1:{ intro hw.
    destruct (All_local_env_tip hw) as [hw' hj].
    apply C.dn_context_def.
    - exact (IHh1 hw').
    - exact (IHh2 _ (unlift_TypUniv hj)).2.
    - exact (IHh3 (unlift_TypUniv hj) (unlift_TermTyp hj)). }
  1:{ intro hb. unfold comp_branch_typings in hb. depelim hb.
    destruct p0 as [hw [ht hT]].
    destruct (IHh2 _ hT) as [hTs hcert].
    eapply C.dn_branches_cons.
    - exact (IHh1 hw).
    - exact hcert.
    - exact (IHh3 hTs ht).
    - exact (IHh4 hb). }
  1:{ intros hw htys hbods. depelim htys. depelim hbods.
    pose proof (unlift_TypUniv o) as hT.
    pose proof (weakening Σ Γ Ξ _ _ wfΣ hw hT) as hTl.
    eapply C.dn_mfix_cons.
    - exact (IHh1 _ hT).2.
    - exact (IHh2 hTl (unlift_TermTyp o0)).
    - exact (IHh3 hw htys hbods). }
  (* explicit lifts *)
  1:{ intros T ht. destruct (inversion_tUp ht) as [hA _].
    eapply C.dn_step_up; [eassumption|eassumption|exact (IHh _ hA)]. }
  1:{ intros T ht. destruct (inversion_tUp ht) as [hA _].
    eapply C.dn_whnf_up_ne; [eassumption|exact (IHh _ hA)]. }
  1:{ intros s0 ht. destruct (inversion_tUp ht) as [hA [ws' hl]].
    destruct (IHh _ hA) as [hAs hcert].
    pose proof (type_Up Σ Γ A s s' hAs ws' hl) as hU.
    assert (hS : typing Σ Γ (tUp s s' A) (tSort S))
      by (eapply (typing_retype_sort_eqb wfΣ); eassumption).
    split; [exact hS|]. eapply C.dn_type_up; eassumption. }
  1:{ intros hSU hU. destruct (inversion_tUp hU) as [hA [ws' hl]].
    eapply C.dn_normal_up; [exact hU|exact (IHh1 _ hSU).2|eassumption|eassumption
      |eassumption|exact (IHh2 _ hU)|exact (IHh3 _ hA).2]. }
  1:{ intros hU ht. destruct (inversion_tUp hU) as [hA [ws' hl]].
    assert (ht' : typing Σ Γ t A) by (eapply type_Lower; eassumption).
    eapply C.dn_normal_at_up; [exact ht|exact hU|eassumption|eassumption|eassumption
      |eassumption|exact (IHh1 _ hU)|exact (IHh2 hA ht')]. }
  (* arity lifts *)
  all: try solve [intros T0 ht;
    destruct (inversion_App_parts ht) as [_ [_ [hf _]]];
    destruct (inversion_tUpA_parts hf)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & hg & _);
    eapply C.dn_upA_beta; [eassumption|exact (IHh _ hg)]].
  all: intros T0 ht; destruct (inversion_tUpA_parts ht)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & hg & _);
    first [eapply C.dn_step_upA | eapply C.dn_whnf_upA]; exact (IHh _ hg).
Qed.
End Certification.

End AbstractPositivity.

Set Default Goal Selector "!".
End ComputationalCertification.

Theorem computational_normal_certification
    {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) :
  ComputationalNormalCertification Σ.
Proof.
  intros Γ t A n nA s ht hA hn.
  exact (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads hn hA ht).
Qed.
