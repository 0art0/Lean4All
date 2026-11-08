(* Distributed under the terms of the MIT license. *)
(** Removing pending arities preserves positivity reduction on typed terms.
    The typing remains in the staged environment: recursive references need
    not be typable in the prefix. Only eliminations are reflected. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv
  PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICPositivityTypedReduction PCUICPositivityReduce
  TemplateConversionEnvironmentModel.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record positivity_environment_prefix {cf : checker_flags} (Σ Σ' : global_env_ext) : Prop := {
  positivity_prefix_constant : forall kn cb,
    lookup_env Σ' kn = Some (ConstantDecl cb) -> lookup_env Σ kn = Some (ConstantDecl cb);
  positivity_prefix_eliminable : forall ind md id,
    lookup_inductive Σ' ind = Some (md, id) -> id.(ind_kelim) <> None ->
    lookup_inductive Σ ind = Some (md, id)
}.

Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ Σ' : global_env_ext} (wfΣ' : wf Σ')
  (prefix : positivity_environment_prefix Σ Σ').

Lemma positivity_step_prefix Γ t u (step : positivity_step Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> positivity_step Σ Γ t u.
Proof.
  induction step; intros result_type typed.
  - apply pos_beta.
  - apply pos_zeta.
  - eapply pos_delta; [exact (positivity_prefix_constant _ _ prefix _ _ e)|exact e0|exact i].
  - eapply pos_iota; try eassumption.
    eapply positivity_prefix_eliminable; [exact prefix|exact e|].
    eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
    apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
  - eapply pos_cofix_proj; exact e.
  - eapply pos_proj; exact e.
  - eapply pos_fix; eassumption.
  - eapply pos_fix_arg; try eassumption.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    exact (IHstep _ (positivity_spine_argument _ _ _ _ _ _ typed selected).1).
  - apply pos_up_app.
  - eapply pos_up_case; [|exact e0].
    eapply positivity_prefix_eliminable; [exact prefix|exact e|].
    eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
    apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
  - apply pos_up_proj.
  - eapply pos_up_fix_arg; eassumption.
  - eapply pos_step_app; [exact e|]. exact (IHstep _ (annotated_app_head typed)).
  - eapply pos_step_case; [|exact e0|].
    + eapply positivity_prefix_eliminable; [exact prefix|exact e|].
      eapply (template_typed_case_eliminable wfΣ'); [exact typed|].
      apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e).
    + destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [id [declared [returned [scrutinee rest]]]]]].
      exact (IHstep _ scrutinee).
  - apply pos_step_proj.
    destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (IHstep _ scrutinee).
Qed.

Lemma positivity_reduction_prefix (hInj : Property1 Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') Γ t u
  (red : positivity_reduction Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> positivity_reduction Σ Γ t u.
Proof.
  induction red; intros result_type typed; [apply pos_red_refl|].
  eapply pos_red_step.
  - exact (positivity_step_prefix _ _ _ p _ typed).
  - exact (IHred _ (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _ p _ typed).1).
Qed.

Lemma positivity_reduction_typing (hInj : Property1 Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') Γ t u
  (red : positivity_reduction Σ' Γ t u) :
  forall T, typing Σ' Γ t T -> typing Σ' Γ u T.
Proof.
  induction red; intros T typed; [exact typed|].
  exact (IHred _ (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _ p _ typed).1).
Qed.

Lemma positive_argument_prefix (hInj : Property1 Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') kn md Γ t
  (positive : positive_cstr_arg Σ' kn md Γ t) :
  forall T, typing Σ' Γ t T -> positive_cstr_arg Σ kn md Γ t.
Proof.
  induction positive; intros result_type typed.
  - now apply pos_arg_closed.
  - eapply pos_arg_concl; eassumption.
  - apply pos_arg_let. eapply IHpositive.
    exact (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _
      (pos_zeta Σ' Γ na s b ty ty' T) _ typed).1.
  - apply pos_arg_ass; [assumption|].
    exact (IHpositive _ (inversion_Prod_codom typed)).
  - eapply pos_arg_red.
    + exact (positivity_reduction_prefix hInj hHeads hNorm _ _ _ p _ typed).
    + exact (IHpositive _ (positivity_reduction_typing hInj hHeads hNorm _ _ _ p _ typed)).
  - apply pos_arg_up.
    exact (IHpositive _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.

Lemma positive_constructor_prefix (hInj : Property1 Σ') (hHeads : DeclarativeNeutralInjectivity Σ')
  (hNorm : C.DeepNormalizationIn Σ') kn md i Γ t
  (positive : positive_cstr Σ' kn md i Γ t) :
  forall T, typing Σ' Γ t T -> positive_cstr Σ kn md i Γ t.
Proof.
  induction positive; intros result_type typed.
  - now apply pos_concl.
  - apply pos_let. eapply IHpositive.
    exact (positivity_step_typing wfΣ' hInj hHeads hNorm _ _ _
      (pos_zeta Σ' Γ na s b ty ty' T) _ typed).1.
  - apply pos_ass.
    + eapply positive_argument_prefix; [exact hInj|exact hHeads|exact hNorm|exact p|].
      exact (unlift_TypUniv (annotated_prod_decl typed)).
    + exact (IHpositive _ (inversion_Prod_codom typed)).
Qed.
End Prefix.

Lemma arities_positivity_prefix {cf : checker_flags} (Σ : global_env_ext) kn md :
  positivity_environment_prefix Σ (arities_env Σ kn md).
Proof.
  constructor.
  - intros name cb found.
    change ((if eqb name kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ name) = Some (ConstantDecl cb)) in found.
    destruct (eqb name kn); [discriminate|exact found].
  - intros ind block body found eliminable.
    unfold lookup_inductive, lookup_inductive_gen, lookup_minductive_gen in found |- *.
    change (lookup_env (arities_env Σ kn md) ind.(inductive_mind)) with
      (if eqb ind.(inductive_mind) kn then Some (InductiveDecl (arities_decl md))
       else lookup_env Σ ind.(inductive_mind)) in found.
    destruct (eqb ind.(inductive_mind) kn); [|exact found].
    cbn [arities_decl ind_bodies] in found. rw nth_error_map in found.
    destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [b|]; [|discriminate].
    injection found as <- <-. exfalso. apply eliminable. reflexivity.
Qed.
