(* Distributed under the terms of the MIT license. *)
(** Conversion boundary for the fully annotated conversion relation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICTyping
  PCUICCumulativitySpec PCUICConversionBoundary PCUICBranchInstantiation
  PCUICIrrelevantIota PCUICProjectionConversion PCUICAnnotatedTypingBoundary.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

Section CumulTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma conv_boundary_Prim Γ p p' prim_ty cdecl :
  wf_local Σ Γ ->
  primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
  declared_constant Σ prim_ty cdecl ->
  primitive_invariants (prim_val_tag p) cdecl ->
  primitive_typing_hyps typing Σ Γ p ->
  primitive_typing_hyps typing Σ Γ p' ->
  cumul_prims (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A × conv_boundary (Σ := Σ) Δ t u A)
    (compare_universe Σ Conv) Γ p p' ->
  conv_boundary (Σ := Σ) Γ (tPrim p) (tPrim p') (prim_type p prim_ty).
Proof.
  intros wfΓ hprim hdecl hinv hp hp' hps.
  split; [exact (type_Prim _ _ _ _ _ wfΓ hprim hdecl hinv hp)|].
  destruct hps as [i|f|st|a a' hu [hty _] _ _].
  1-3: pose proof (h := type_Prim _ _ _ _ _ wfΓ hprim hdecl hinv hp');
    simp prim_type in h; simp prim_type; exact h.
  assert (wfl : wf_universe Σ a.(array_universe)) by (depelim hp; assumption).
  assert (wfl' : wf_universe Σ a'.(array_universe)) by (depelim hp'; assumption).
  pose proof (sorted := prim_type_array_sorting wfΓ hdecl hinv hp).
  pose proof (hinv' := hinv). cbn in hinv. destruct hinv as [hcty hbod huniv].
  set (s := sType a.(array_universe)) in *. set (s' := sType a'.(array_universe)).
  assert (wfs : wf_sort Σ s) by exact wfl. assert (wfs' : wf_sort Σ s') by exact wfl'.
  assert (cs : compare_sort Σ Conv s s') by (unfold s, s'; rw compare_sort_type; exact hu).
  assert (cs' : compare_sort Σ Conv s' s) by (unfold s, s'; rw compare_sort_type; symmetry; exact hu).
  assert (hj : forall Δ, wf_local Σ Δ ->
    lift_typing typing Σ Δ (j_vass_s {| binder_name := nAnon; binder_relevance := rel_of_Type |} (tSort s) (Sort.super s))).
  { intros Δ wfΔ. refine (tt, (Sort.super s; (type_Sort _ _ _ wfΔ wfs, conj eq_refl _))).
    apply relevance_super. }
  assert (sortconv : forall Δ, wf_local Σ Δ -> cumulSpec0 typing Σ Δ Conv (tSort s) (tSort s') (tSort (Sort.super s))).
  { intros Δ wfΔ. eapply cumul_Cumul.
    - exact (cumul_Sort _ _ _ _ _ _ wfΔ wfs wfs' cs).
    - apply type_Sort; [exact wfΔ|apply wf_sort_super'; exact wfs].
    - apply cumul_Sort; [exact wfΔ|apply wf_sort_super'; exact wfs'|apply wf_sort_super'; exact wfs|].
      apply compare_sort_super'. exact cs'. }
  eapply type_Cumul; [exact (type_Prim _ _ (primArray; primArrayModel a') prim_ty cdecl wfΓ hprim hdecl hinv' hp')|exact sorted|].
  apply cumul_Sym.
  rw !prim_type_equation_4. cbn zeta. fold s s'.
  change (tSort s) with ((tSort s){0 := a.(array_type)}) at 3.
  eapply cumul_App.
  - reflexivity.
  - apply compare_sort_super'. exact cs.
  - apply wf_sort_super'. exact wfs'.
  - apply compare_sort_super'. exact cs.
  - apply wf_sort_super'. exact wfs'.
  - exact (hj Γ wfΓ).
  - exact (sortconv Γ wfΓ).
  - apply sortconv. apply localenv_cons_abs; [exact wfΓ|exact (hj Γ wfΓ)].
  - assert (hc : cumulSpec0 typing Σ Γ Conv (tConst prim_ty [a.(array_universe)]) (tConst prim_ty [a'.(array_universe)])
      cdecl.(cst_type)@[[a.(array_universe)]]).
    { apply cumul_Const; [exact wfΓ|exact hdecl| | |constructor; [exact hu|constructor]].
      all: rw huniv; apply consistent_instance_array; assumption. }
    rw hcty tImpl_array_instance in hc. exact hc.
  - exact hty.
Qed.

Theorem cumul_typing Γ pb t u A :
  @cumulSpec0 cf gc typing Σ Γ pb t u A ->
  conv_boundary (Σ := Σ) Γ t u A.
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
    (fun Γ _ t u A => conv_boundary (Σ := Σ) Γ t u A)); intros;
    eauto 3 using conv_boundary_Trans, conv_boundary_Sym, conv_boundary_Refl, conv_boundary_Cumul,
      conv_boundary_Ind, conv_boundary_Construct, conv_boundary_Sort, conv_boundary_Const, conv_boundary_App, conv_boundary_Lambda,
      conv_boundary_Prod, conv_boundary_LetIn, conv_boundary_Fix, conv_boundary_CoFix, conv_boundary_beta, conv_boundary_zeta,
      conv_boundary_rel, conv_boundary_fix, conv_boundary_delta, conv_boundary_quot, conv_boundary_PI, conv_boundary_η_fun,
      conv_boundary_η_record, conv_boundary_Proj, iota_rel_conv_boundary, iota_irrel_conv_boundary.
  - split; [eapply typing_case_redex|assumption].
    all: try eassumption.
    all: shelve.
  - eapply conv_boundary_Fix; try eassumption.
    match goal with
    | h : cumul_mfixpoint _ _ _ _ _ |- _ =>
        eapply cumul_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply conv_boundary_CoFix; try eassumption.
    match goal with
    | h : cumul_mfixpoint _ _ _ _ _ |- _ =>
        eapply cumul_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply conv_boundary_Prim; try eassumption.
  - eapply iota_irrel_conv_boundary; try eassumption.
    all: shelve.
  Unshelve.
  all: match goal with h : conv_boundary ?G ?x ?y ?T |- (Σ ;;; ?G |- ?x : ?T) =>
         exact (fst h)
       end.
Qed.

End CumulTyping.

End AbstractPositivity.

Set Default Goal Selector "!".
