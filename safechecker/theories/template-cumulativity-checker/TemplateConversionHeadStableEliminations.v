(* Distributed under the terms of the MIT license. *)
(** Quantitative repeatability for retained projection and case endpoints. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress TemplateConversionHeadStable.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeWork.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateHeadStableEliminations.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress TemplateHeadStable.
Section Elimination.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation stable_calls := (@TemplateHeadStable.stable_calls declarations universes backend).
Local Abbreviation normal := (@TemplateHeadStable.normal declarations universes backend).
Local Abbreviation normalized_self := (@TemplateHeadStable.normal_self declarations universes backend).
Local Abbreviation normal_mono := (@TemplateHeadStable.normal_mono declarations universes backend).
Local Abbreviation normal_atomic_self := (@TemplateHeadStable.normal_atomic_self declarations universes backend).
Local Abbreviation base_weighted_head := (@TemplateHeadStable.base_weighted_head declarations universes backend).
Local Abbreviation forget_stable := (@TemplateHeadStable.forget_stable declarations universes backend).
Local Abbreviation stopping_sound := (@TemplateHeadStable.stopping_sound declarations universes backend).

Ltac stopping_tree :=
  repeat first [ progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
                  TemplatePartial.call_whnf orec_bind]
    | apply stopping_head
    | apply stopping_return; solve [left;reflexivity|right;reflexivity]
    | apply stopping_guard; intro
    | apply stopping_request; intro
    | match goal with |- stopping _ _ (match ?value with _ => _ end) => destruct value end ].

Lemma projection_normal Γ projection subject result work :
  weighted stable_calls
    (TemplatePartial.whnf_step declarations universes Γ (Ast.tProj projection subject))
    (Some result) work -> normal Γ result work.
Proof.
  intro execution. cbn [TemplatePartial.whnf_step TemplatePartial.action_bind
    TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [reduced|]; [|now depelim execution].
  cbn in execution. destruct H as [subject_work normalized].
  assert (shape : stopping Γ (Ast.tProj projection reduced)
    (TemplatePartial.p_projection_step Γ projection reduced)).
  { unfold TemplatePartial.p_projection_step. stopping_tree. }
  destruct (stopping_sound Γ _ _ result continued shape execution) as [same|forwarded].
  2: { eapply normal_mono; [|exact forwarded]. lia. }
  subst result. destruct (normalized_self Γ reduced called normalized)
    as [self_work [fixed bounded]].
  eapply (normal_mono Γ (Ast.tProj projection reduced) (S (self_work + continued))
    (S (called + continued))); [lia|].
  apply normal_atomic_self; [exact I|]. apply base_weighted_head.
  cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
  econstructor; [exact fixed|]. cbn [orec_bind]. now apply forget_stable.
Qed.

Lemma case_relevant_normal Γ info predicate subject branches md id result work :
  template_inductive declarations info.(ci_ind) = Some (md,id) ->
  id.(Ast.Env.ind_relevance) = Relevant ->
  weighted stable_calls
    (TemplatePartial.whnf_step declarations universes Γ (Ast.tCase info predicate subject branches))
    (Some result) work -> normal Γ result work.
Proof.
  intros found relevant execution. cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution. rewrite found in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  rewrite relevant in execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [reduced|]; [|now depelim execution].
  cbn in execution. destruct H as [subject_work normalized].
  match type of execution with weighted _ ?tree _ _ =>
    assert (shape : stopping Γ (Ast.tCase info predicate reduced branches) tree)
      by (stopping_tree)
  end.
  destruct (stopping_sound Γ _ _ result continued shape execution) as [same|forwarded].
  2: { eapply normal_mono; [|exact forwarded]. lia. }
  subst result. destruct (normalized_self Γ reduced called normalized)
    as [self_work [fixed bounded]].
  eapply (normal_mono Γ (Ast.tCase info predicate reduced branches)
    (S (self_work + continued)) (S (called + continued))); [lia|].
  apply normal_atomic_self; [exact I|]. apply base_weighted_head.
  cbn [TemplatePartial.whnf_step]. unfold TemplatePartial.p_case_step. rewrite found.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  econstructor; [exact fixed|]. cbn [orec_bind]. now apply forget_stable.
Qed.
End Elimination.
End TemplateHeadStableEliminations.
