(* Distributed under the terms of the MIT license. *)
(** Forward preservation of nested positivity under selected reduction.
    Symbolic fields need no typing derivation; freshness of the current block
    and well-formed declarations suffice. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction PCUICNestedPositivity.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICPositivityDeterminism PCUICNestedPositivityAbsenceReduction.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Section Checked.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (kn:kername) (md:mutual_inductive_body)
 (missing:lookup_env Σ kn=None).
Theorem nested_positive_argument_step heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) :
 forall result, positivity_step Σ Γ t result ->
 nested_positive_argument Σ kn md heads Γ result.
Proof.
 revert heads Γ t positive. fix ih 4. intros heads Γ t positive result step.
 destruct positive as [heads Γ t absent|heads Γ args ind body count absent declared|
 heads Γ na sA sB A B absent positive|heads Γ na s b A B T positive|
 heads Γ t reduct reduced positive|heads Γ ind u args active absent|
 heads Γ ind u args container body nrec declared singleton zero foreign parameters bound count indices absent closed fields|
 heads Γ s s' A positive].
 - apply npa_closed. eapply nested_no_block_occ_step; eassumption.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
 - change (positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct first rest].
   + exact(ih _ _ _ positive _ step).
   + assert(same:middle=result) by (eapply positivity_step_deterministic; eassumption).
     subst result. eapply npa_reduction; eassumption.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
Qed.
Theorem nested_positive_container_step heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) :
 forall result, positivity_step Σ Γ t result ->
 nested_positive_container Σ kn md heads Γ marker u result.
Proof.
 revert heads Γ marker u t positive. fix ih 6.
 intros heads Γ marker u t positive result step.
 destruct positive as [heads Γ marker u args absent|
 heads Γ marker u na sA sB A B argument positive|
 heads Γ marker u na s b A B T positive|
 heads Γ marker u t reduct reduced positive].
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
 - change (positivity_reduction Σ Γ t reduct) in reduced.
   destruct reduced as [t|t middle reduct first rest].
   + exact(ih _ _ _ _ _ positive _ step).
   + assert(same:middle=result) by (eapply positivity_step_deterministic; eassumption).
     subst result. eapply npc_reduction; eassumption.
Qed.
Theorem nested_positive_constructor_step i Γ t result :
 nested_positive_constructor Σ kn md i Γ t ->
 positivity_step Σ Γ t result -> nested_positive_constructor Σ kn md i Γ result.
Proof.
 intros positive step. destruct positive.
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - exfalso. exact(@step_shape Σ Γ _ _ step).
 - assert (result=subst [b] 0 B) by (eapply let_step_inv; exact step). now subst result.
Qed.
Theorem nested_positive_argument_reduction heads Γ t result :
 positivity_reduction Σ Γ t result -> nested_positive_argument Σ kn md heads Γ t ->
 nested_positive_argument Σ kn md heads Γ result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_argument_step; eassumption. Qed.
Theorem nested_positive_container_reduction heads Γ marker u t result :
 positivity_reduction Σ Γ t result -> nested_positive_container Σ kn md heads Γ marker u t ->
 nested_positive_container Σ kn md heads Γ marker u result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_container_step; eassumption. Qed.
Theorem nested_positive_constructor_reduction i Γ t result :
 positivity_reduction Σ Γ t result -> nested_positive_constructor Σ kn md i Γ t ->
 nested_positive_constructor Σ kn md i Γ result.
Proof. induction 1; intros positive; [exact positive|]. apply IHX. eapply nested_positive_constructor_step; eassumption. Qed.
End Checked.
