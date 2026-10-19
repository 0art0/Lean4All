(* Distributed under the terms of the MIT license. *)
(** Weak-head execution prefixes compose through pending continuations.
    These statements concern actual partial call graphs, including defined
    failures, and require no simultaneous bounds for their executions. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_prefix Γ t u : Prop :=
 forall result, graph body (request_whnf Γ u) result -> graph body (request_whnf Γ t) result.

Lemma template_partial_prefix_refl Γ t : template_partial_prefix Γ t t.
Proof. intros result execution. exact execution. Qed.

Lemma template_partial_prefix_trans Γ t u v :
 template_partial_prefix Γ t u -> template_partial_prefix Γ u v -> template_partial_prefix Γ t v.
Proof. intros first second result execution. apply first, second. exact execution. Qed.

Lemma template_partial_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_partial_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof.
 intros prefix execution.
 destruct (template_partial_bind_inv Σ universes _ _ _ execution) as [[failed ->]|[value [first last]]].
 - apply template_partial_bind_none, template_partial_head, prefix.
   apply template_partial_head_inv. exact failed.
 - eapply template_partial_bind; [apply template_partial_head, prefix|exact last].
   apply template_partial_head_inv. exact first.
Qed.

(** A prefix transfers both definedness and the computed value. This is the
    partial-function refinement used by a certified normalization trace. *)
Theorem template_partial_prefix_refines Γ t u :
 template_partial_prefix Γ t u ->
 template_partial_run Σ universes (request_whnf Γ u) ≲
 template_partial_run Σ universes (request_whnf Γ t).
Proof.
 intro prefix. split.
 - intros [result execution]. exists result. apply prefix. exact execution.
 - intros target source.
   eapply (graph_functional body (request_whnf Γ t)).
   + apply prefix. exact (template_partial_run_graph Σ universes _ target).
   + exact (template_partial_run_graph Σ universes _ source).
Qed.

Lemma template_partial_prefix_beta Γ na A t arg args :
 template_partial_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof.
 intros result child. rw AstUtils.mkApps_app /=.
 eapply template_partial_whnf_application
   with (h := Ast.tLambda na A t) (head := Ast.tLambda na A t) (prefix := []).
 - apply template_partial_whnf_leaf. exact I.
 - reflexivity.
 - apply template_partial_application_beta. exact child.
Qed.

Lemma template_partial_prefix_cast Γ t kind A :
 template_partial_prefix Γ (Ast.tCast t kind A) t.
Proof. intros result child. apply template_partial_whnf_cast. exact child. Qed.

Lemma template_partial_prefix_let Γ na value A t :
 template_partial_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros result child. apply template_partial_whnf_let. exact child. Qed.

Lemma template_partial_prefix_application Γ f g args :
 template_partial_prefix Γ f g ->
 template_partial_prefix Γ (Ast.tApp f args) (Ast.tApp g args).
Proof.
 intros prefix result execution.
 apply orec_graph_returns in execution.
 apply (orec_returns_graph body (request_whnf Γ (Ast.tApp f args))).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp g args)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_partial_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_partial_prefix_projection Γ p t u :
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof.
 intros prefix result execution.
 apply orec_graph_returns in execution.
 apply (orec_returns_graph body (request_whnf Γ (Ast.tProj p t))).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p t)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p u)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_partial_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_partial_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant prefix result execution.
 apply orec_graph_returns in execution.
 apply (orec_returns_graph body (request_whnf Γ (Ast.tCase ci p t brs))).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p t brs) result).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p u brs) result) in execution.
 unfold TemplatePartial.p_case_step in execution |- *.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
 rw declared relevant in execution |- *.
 eapply template_partial_prefix_bind; [exact prefix|exact execution].
Qed.
End Prefixes.
