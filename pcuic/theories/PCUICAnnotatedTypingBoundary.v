(* Distributed under the terms of the MIT license. *)
(** The typing boundary follows from the annotations and declaration checking, without
    the conversion boundary or normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICConversionBoundary PCUICAnnotatedSpine
  PCUICWeakeningTyp PCUICWeakeningEnvTyp PCUICSubstitution PCUICWfUniverses
  PCUICGlobalEnv PCUICUnivSubstitutionTyp.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Theorem annotated_typing_boundary {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    {wfΣ : wf Σ} {Γ t T} :
  Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s.
Proof.
  intro ht. revert wfΣ. destruct ht; intro wfΣ.
  - match goal with hw : wf_local _ _, he : nth_error _ _ = Some _ |- _ =>
      pose proof (hj := All_local_env_nth_error_weaken wfΣ hw he) end.
    destruct hj as [_ [s [hs _]]]. exists s. exact hs.
  - exists (Sort.super (Sort.super s)). apply type_Sort; [assumption|].
    now apply wf_sort_super'.
  - exists (Sort.super (Sort.sort_of_product s1 s2)).
    apply type_Sort; [exact (typing_wf_local (unlift_TypUniv l))|].
    apply wf_sort_product; [exact (typing_wf_sort wfΣ (unlift_TypUniv l))|
      exact (typing_wf_sort wfΣ ht)].
  - exists (Sort.sort_of_product s1 s2). now apply type_Prod.
  - exists sA. exact (substitution_let ht1).
  - exists sB. exact (substitution0 ht1 ht3).
  - pose proof (ond := on_declared_constant wfΣ d).
    destruct ond as [[_ [s [hs _]]] _]. cbn in hs.
    exists s@[u]. eapply (conv_boundary_decl_sorting (decl := ConstantDecl decl) (c := cst)); [assumption| |exact hs|exact c].
    unshelve eapply declared_constant_to_gen in d; tea.
  - match goal with hw : wf_local _ _ |- _ =>
      destruct (conv_boundary_ind_telescope hw d c) as [_ hs] end.
    exists (Sort.super idecl.(ind_sort)@[u]). now apply type_Sort.
  - exists idecl.(ind_sort)@[u]. now eapply conv_boundary_cstr_type_sorting.
  - exists ps. now eapply case_type_sorting.
  - exists s. exact ht2.
  - exists decl.(dsort). eapply conv_boundary_dtype_sorting; eassumption.
  - exists decl.(dsort). eapply conv_boundary_dtype_sorting; eassumption.
  - exists s. exact ht2.
Qed.
