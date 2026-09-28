(* Distributed under the terms of the MIT license. *)
(** Endpoint typing for the fully annotated conversion relation. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGlobalEnv PCUICTyping
  PCUICCumulativitySpec PCUICEndpointTyping PCUICBranchInstantiation
  PCUICIrrelevantIota PCUICProjectionConversion.

Set Default Goal Selector "!".

Section CumulTyping.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Theorem cumul_typing Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A ->
  ept (Σ := Σ) Γ t u A.
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
    (fun Γ _ t u A => ept (Σ := Σ) Γ t u A)); intros;
    eauto 3 using ept_Trans, ept_Sym, ept_Refl, ept_Cumul,
      ept_Ind, ept_Construct, ept_Sort, ept_Const, ept_App, ept_Lambda,
      ept_Prod, ept_LetIn, ept_Fix, ept_CoFix, ept_beta, ept_zeta,
      ept_rel, ept_fix, ept_cofix_case, ept_delta, ept_PI, ept_η_fun,
      ept_η_record, ept_Proj, iota_rel_endpoints, iota_irrel_endpoints.
  - split; [eapply typing_case_redex|assumption].
    all: try eassumption.
    all: shelve.
  - eapply ept_Fix; try eassumption.
    match goal with
    | h : cumul_mfixpoint _ _ _ _ _ |- _ =>
        eapply cumul_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply ept_CoFix; try eassumption.
    match goal with
    | h : cumul_mfixpoint _ _ _ _ _ |- _ =>
        eapply cumul_mfixpoint_impl; [exact h|]
    end.
    intros Δ x y B h. exact (fst h).
  - eapply iota_irrel_endpoints; try eassumption.
    all: shelve.
  Unshelve.
  all: match goal with h : ept ?G ?x ?y ?T |- (Σ ;;; ?G |- ?x : ?T) =>
         exact (fst h)
       end.
Qed.

End CumulTyping.
