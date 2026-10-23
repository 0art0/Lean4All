(* Distributed under the terms of the MIT license. *)
(** Conversion boundary for the fully annotated conversion relation. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICTyping
  PCUICCumulativitySpec PCUICConversionBoundary PCUICBranchInstantiation
  PCUICIrrelevantIota PCUICProjectionConversion.

Set Default Goal Selector "!".

Section CumulTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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
  - eapply iota_irrel_conv_boundary; try eassumption.
    all: shelve.
  Unshelve.
  all: match goal with h : conv_boundary ?G ?x ?y ?T |- (Σ ;;; ?G |- ?x : ?T) =>
         exact (fst h)
       end.
Qed.

End CumulTyping.
