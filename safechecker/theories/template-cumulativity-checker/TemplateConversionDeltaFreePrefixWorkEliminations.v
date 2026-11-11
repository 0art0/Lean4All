(* Distributed under the terms of the MIT license. *)
(** Counted replay certificates for delta-free head prefixes. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution TemplateConversionDeltaFree
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress TemplateConversionHeadStable
 TemplateConversionHeadStableComplete.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreePrefixWork.

Module TemplateDeltaFreePrefixWorkEliminations.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress.
Section Prefix.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : template_split_backend declarations universes).
Local Abbreviation reference := (@template_split_body declarations universes backend).
Local Abbreviation machine := (@TemplateDeltaFree.step declarations universes backend).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation prefix_calls := (@TemplateDeltaFreePrefixWork.prefix_calls declarations universes backend).
Local Abbreviation prefix_work := (@TemplateDeltaFreePrefixWork.prefix_work declarations universes backend).

Lemma prefix_nonhead query answer work
 (nothead:match query with request_whnf _ _=>False|_=>True end) :
 prefix_calls query answer work -> graph machine query answer.
Proof.
 destruct query; try contradiction; intro prefix; destruct prefix as [original _].
 all: eapply TemplateDeltaFreeTotality.prefix_nonhead; [exact I|].
 all: exact (proj1 (computational_pfix_graph_iff _ _ _)
   (execution_work_graph reference _ _ _ _ original)).
Qed.

Inductive terminal_at Γ : orec template_request template_response (option Ast.term) -> Prop :=
| terminal_value answer : terminal_at Γ (o_ret answer)
| terminal_condition (condition:hProp) next :
 (forall ready:condition,terminal_at Γ (next ready)) -> terminal_at Γ (o_grd condition next)
| terminal_request query next :
 (match query with request_whnf _ _=>False|_=>True end) ->
 (forall value,terminal_at Γ (next value)) -> terminal_at Γ (o_rec query next)
| terminal_head subject : terminal_at Γ (TemplatePartial.call_whnf Γ subject).

Ltac terminal_tree := repeat first
 [ apply terminal_head | apply terminal_value
 | apply terminal_condition; intro
 | apply terminal_request; [exact I|intro]
 | progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
    TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
    TemplatePartial.p_compare_types TemplatePartial.p_singleton_finish orec_bind]
 | match goal with |- terminal_at _ (match ?choice with _=>_ end) => destruct choice end ].

Lemma projection_terminal Γ projection subject :
 terminal_at Γ (TemplatePartial.p_projection_step Γ projection subject).
Proof. unfold TemplatePartial.p_projection_step. terminal_tree. Qed.

Lemma terminal_weak_prefix Γ tree retained work :
 terminal_at Γ tree ->
 weighted prefix_calls tree (Some retained) work ->
 exists actual, orec_returns machine tree (Some actual) /\
   @answer_prefix declarations universes retained actual /\
   (actual=retained \/ exists remaining, head_work Γ actual retained remaining /\ remaining<=work).
Proof.
 intro shape. induction shape as
  [answer|condition next shape IH|query next nonhead shape IH|subject] in retained,work |- *;
  intro execution.
 - depelim execution. exists retained. split;[apply returns_ret|]. split;now left.
 - depelim execution. destruct (IH ready _ _ execution) as [actual [computed [related replay]]].
   exists actual. repeat split;[econstructor;exact computed|exact related|].
   destruct replay as [same|[remaining [replayed bound]]];[now left|].
   right. exists remaining. split;[exact replayed|lia].
 - depelim execution. destruct (IH value _ _ execution) as [actual [computed [related replay]]].
   exists actual. repeat split.
   + econstructor;[eapply prefix_nonhead;eassumption|exact computed].
   + exact related.
   + destruct replay as [same|[remaining [replayed bound]]];[now left|].
     right. exists remaining. split;[exact replayed|lia].
 - destruct (weighted_request prefix_calls (request_whnf Γ subject) (Some retained) work execution)
     as [called [[original [actual [remaining [computed [related [replay bound]]]]]] cost]].
   exists actual. repeat split.
   + econstructor;[exact computed|constructor].
   + exact related.
   + right. exists remaining. split;[exact replay|lia].
Qed.

Lemma projection_prefix Γ projection subject retained work :
 weighted prefix_calls (TemplatePartial.whnf_step declarations universes Γ (Ast.tProj projection subject))
   (Some retained) work -> prefix_work Γ (Ast.tProj projection subject) retained work.
Proof.
 intro execution.
 pose proof (TemplateDeltaFreePrefixWork.prefix_head_original declarations universes backend
   Γ (Ast.tProj projection subject) retained work execution) as original.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [middle|];[|now depelim execution].
 cbn in execution. cbn [TemplateDeltaFreePrefixWork.prefix_calls TemplateDeltaFreePrefixWork.prefix_split] in H.
 destruct H as [called_original [actual [remaining [computed [related [replay bounded]]]]]].
 destruct related as [same|stopped].
 - subst actual.
   destruct (terminal_weak_prefix Γ _ retained _
     (projection_terminal Γ projection middle) execution)
      as [actual [opaque_continued [related replayed]]].
   assert (opaque:graph machine (request_whnf Γ (Ast.tProj projection subject)) (Some actual)).
   { apply (orec_returns_graph machine).
     cbn [TemplateDeltaFree.step TemplatePartial.whnf_step TemplatePartial.action_bind
       TemplatePartial.call_whnf orec_bind]. econstructor;[exact computed|exact opaque_continued]. }
   destruct replayed as [same|[remaining' [replayed bound]]].
   + subst actual. exact (TemplateDeltaFreePrefixWork.prefix_same declarations universes backend
       Γ (Ast.tProj projection subject) retained _ original opaque).
   + exists actual,remaining'. repeat split;try assumption;lia.
 - exists (Ast.tProj projection actual),(S(remaining+continued)). repeat split.
   + eapply opaque_projection_graph;[exact stopped|exact computed].
   + right. change (blocked declarations universes (Ast.mkApps(Ast.tProj projection actual)[])).
     now apply blocked_projection.
   + apply TemplateHeadStable.base_weighted_head.
     cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
     econstructor;[exact replay|]. now apply TemplateDeltaFreePrefixWork.prefix_forget.
   + lia.
Qed.

Lemma case_irrelevant_terminal Γ info predicate subject branches md id
 (found:template_inductive declarations info.(ci_ind)=Some(md,id))
 (irrelevant:id.(Ast.Env.ind_relevance)=Irrelevant) :
 terminal_at Γ (TemplatePartial.p_case_step declarations universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ info predicate subject branches).
Proof.
 unfold TemplatePartial.p_case_step. rewrite found.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite irrelevant.
 terminal_tree.
Qed.

Lemma case_prefix Γ info predicate subject branches retained work :
 weighted prefix_calls (TemplatePartial.whnf_step declarations universes Γ
   (Ast.tCase info predicate subject branches)) (Some retained) work ->
 prefix_work Γ (Ast.tCase info predicate subject branches) retained work.
Proof.
 intro execution.
 pose proof (TemplateDeltaFreePrefixWork.prefix_head_original declarations universes backend
   Γ (Ast.tCase info predicate subject branches) retained work execution) as original.
 cbn [TemplatePartial.whnf_step] in execution.
 unfold TemplatePartial.p_case_step in execution.
 destruct (template_inductive declarations info.(ci_ind)) as [[md id]|] eqn:found.
 2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution;now depelim execution.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 destruct (Ast.Env.ind_relevance id) eqn:relevant.
 2: {
   assert (whole:weighted prefix_calls
     (TemplatePartial.p_case_step declarations universes TemplatePartial.call_whnf
       TemplatePartial.sort_of TemplatePartial.compare Γ info predicate subject branches) (Some retained) work).
   { unfold TemplatePartial.p_case_step. rewrite found.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. now rewrite relevant. }
   destruct (terminal_weak_prefix Γ _ retained work
     (case_irrelevant_terminal Γ info predicate subject branches md id found relevant) whole)
     as [actual [computed [shape replay]]].
   assert (opaque:graph machine (request_whnf Γ(Ast.tCase info predicate subject branches)) (Some actual)).
   { apply (orec_returns_graph machine). exact computed. }
   destruct replay as [same|[remaining [replay bound]]].
   + subst actual. exact (TemplateDeltaFreePrefixWork.prefix_same declarations universes backend
       Γ (Ast.tCase info predicate subject branches) retained work original opaque).
   + exists actual,remaining. repeat split;assumption.
 }
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [middle|];[|now depelim execution].
 cbn in execution. cbn [TemplateDeltaFreePrefixWork.prefix_calls TemplateDeltaFreePrefixWork.prefix_split] in H.
 destruct H as [called_original [actual [remaining [computed [related [replay bounded]]]]]].
 destruct related as [same|stopped].
 - subst actual.
   match type of execution with weighted _ ?tree _ _ =>
     destruct (terminal_weak_prefix Γ tree retained _ ltac:(terminal_tree) execution)
       as [actual [opaque_continued [related replayed]]]
   end.
   assert (opaque:graph machine (request_whnf Γ(Ast.tCase info predicate subject branches)) (Some actual)).
   { apply (orec_returns_graph machine).
     cbn [TemplateDeltaFree.step TemplatePartial.whnf_step].
     unfold TemplatePartial.p_case_step. rewrite found.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
     econstructor;[exact computed|exact opaque_continued]. }
   destruct replayed as [same|[remaining' [replayed bound]]].
   + subst actual. exact (TemplateDeltaFreePrefixWork.prefix_same declarations universes backend
       Γ (Ast.tCase info predicate subject branches) retained _ original opaque).
   + exists actual,remaining'. repeat split;try assumption;lia.
 - exists (Ast.tCase info predicate actual branches),(S(remaining+continued)). repeat split.
   + eapply opaque_case_graph;[exact found|exact relevant|exact stopped|exact computed].
   + right. change (blocked declarations universes
       (Ast.mkApps(Ast.tCase info predicate actual branches)[])).
     eapply blocked_case;eassumption.
   + apply TemplateHeadStable.base_weighted_head.
     cbn [TemplatePartial.whnf_step]. unfold TemplatePartial.p_case_step. rewrite found.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
     cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
     econstructor;[exact replay|]. now apply TemplateDeltaFreePrefixWork.prefix_forget.
   + lia.
Qed.

End Prefix.
Ltac terminal_tree := repeat first
 [ apply terminal_head | apply terminal_value
 | apply terminal_condition; intro
 | apply terminal_request; [exact I|intro]
 | progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
    TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare
    TemplatePartial.p_compare_types TemplatePartial.p_singleton_finish orec_bind]
 | match goal with |- terminal_at _ (match ?choice with _=>_ end) => destruct choice end ].

End TemplateDeltaFreePrefixWorkEliminations.
