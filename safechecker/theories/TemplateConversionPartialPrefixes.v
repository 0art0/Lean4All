(* Distributed under the terms of the MIT license. *)
(** Weak-head execution prefixes compose through pending continuations.
    These statements concern actual partial call graphs, including defined
    failures, and require no simultaneous bounds for their executions. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model Σ universes}.
Local Abbreviation exec := (template_local_exec).

Definition template_generic_prefix Γ t u : Prop :=
 forall result, template_local_call (request_whnf Γ u) result -> template_local_call (request_whnf Γ t) result.

Lemma template_generic_prefix_refl Γ t : template_generic_prefix Γ t t.
Proof. intros result execution. exact execution. Qed.

Lemma template_generic_prefix_trans Γ t u v :
 template_generic_prefix Γ t u -> template_generic_prefix Γ u v -> template_generic_prefix Γ t v.
Proof. intros first second result execution. apply first, second. exact execution. Qed.

Lemma template_generic_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_generic_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof.
 intros prefix execution.
 destruct (template_generic_bind_inv Σ universes _ _ _ execution) as [[failed ->]|[value [first last]]].
 - apply template_generic_bind_none, template_generic_head, prefix.
   apply template_generic_head_inv. exact failed.
 - eapply template_generic_bind; [apply template_generic_head, prefix|exact last].
   apply template_generic_head_inv. exact first.
Qed.

(** A prefix transfers both definedness and the computed value. This is the
    partial-function refinement used by a certified normalization trace. *)
Theorem template_generic_prefix_refines Γ t u :
 template_generic_prefix Γ t u ->
 template_local_run (request_whnf Γ u) ≲
 template_local_run (request_whnf Γ t).
Proof.
 intro prefix. split.
 - intro target.
   pose proof (execution := template_local_run_graph (request_whnf Γ u) target).
   destruct (template_local_graph_value _ _ (prefix _ execution)) as [source value]. exact source.
 - intros target source.
   eapply (template_local_functional (request_whnf Γ t)).
   + apply prefix. exact (template_local_run_graph _ target).
   + exact (template_local_run_graph _ source).
Qed.

Lemma template_generic_prefix_beta Γ na A t arg args :
 template_generic_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof.
 intros result child. rw AstUtils.mkApps_app /=.
 eapply template_generic_whnf_application
   with (h := Ast.tLambda na A t) (head := Ast.tLambda na A t) (prefix := []).
 - apply template_generic_whnf_leaf. exact I.
 - reflexivity.
 - apply template_generic_application_beta. exact child.
Qed.

Lemma template_generic_prefix_cast Γ t kind A :
 template_generic_prefix Γ (Ast.tCast t kind A) t.
Proof. intros result child. apply template_generic_whnf_cast. exact child. Qed.

Lemma template_generic_prefix_let Γ na value A t :
 template_generic_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros result child. apply template_generic_whnf_let. exact child. Qed.

Lemma template_generic_prefix_application Γ f g args :
 template_generic_prefix Γ f g ->
 template_generic_prefix Γ (Ast.tApp f args) (Ast.tApp g args).
Proof.
 intros prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tApp f args)) eq_refl).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp f args)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tApp g args)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_generic_prefix_projection Γ p t u :
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof.
 intros prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tProj p t)) eq_refl).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p t)) result).
 change (exec (TemplatePartial.whnf_step Σ universes Γ (Ast.tProj p u)) result) in execution.
 cbn [TemplatePartial.whnf_step] in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.

Lemma template_generic_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_generic_prefix Γ t u ->
 template_generic_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant prefix result execution.
 template_local_unfold execution.
 apply (template_local_returns_graph (request_whnf Γ (Ast.tCase ci p t brs)) eq_refl).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p t brs) result).
 change (exec (TemplatePartial.p_case_step Σ universes TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.compare Γ ci p u brs) result) in execution.
 unfold TemplatePartial.p_case_step in execution |- *.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
 rw declared relevant in execution |- *.
 eapply template_generic_prefix_bind; [exact prefix|exact execution].
Qed.
End Prefixes.

(** The original checker instantiates the same local execution rules. *)
Section Prefixes.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_prefix Γ t u : Prop :=
 forall result, graph body (request_whnf Γ u) result -> graph body (request_whnf Γ t) result.

Lemma template_partial_prefix_refl Γ t : template_partial_prefix Γ t t.
Proof. intros; eapply (template_generic_prefix_refl Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_trans Γ t u v :
 template_partial_prefix Γ t u -> template_partial_prefix Γ u v -> template_partial_prefix Γ t v.
Proof. intros; eapply (template_generic_prefix_trans Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_bind {X} Γ t u
 (k : Ast.term -> TemplatePartial.action X) result :
 template_partial_prefix Γ t u ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ u) k) result ->
 exec (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ t) k) result.
Proof. intros; eapply (template_generic_prefix_bind Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

(** A prefix transfers both definedness and the computed value. This is the
    partial-function refinement used by a certified normalization trace. *)
Theorem template_partial_prefix_refines Γ t u :
 template_partial_prefix Γ t u ->
 template_partial_run Σ universes (request_whnf Γ u) ≲
 template_partial_run Σ universes (request_whnf Γ t).
Proof. intros; eapply (template_generic_prefix_refines Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_beta Γ na A t arg args :
 template_partial_prefix Γ
   (Ast.mkApps (Ast.mkApps (Ast.tLambda na A t) [arg]) args)
   (Ast.mkApps (Ast.subst0 [arg] t) args).
Proof. intros; eapply (template_generic_prefix_beta Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_cast Γ t kind A :
 template_partial_prefix Γ (Ast.tCast t kind A) t.
Proof. intros; eapply (template_generic_prefix_cast Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_let Γ na value A t :
 template_partial_prefix Γ (Ast.tLetIn na value A t) (Ast.subst0 [value] t).
Proof. intros; eapply (template_generic_prefix_let Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_application Γ f g args :
 template_partial_prefix Γ f g ->
 template_partial_prefix Γ (Ast.tApp f args) (Ast.tApp g args).
Proof. intros; eapply (template_generic_prefix_application Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_projection Γ p t u :
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tProj p t) (Ast.tProj p u).
Proof. intros; eapply (template_generic_prefix_projection Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.

Lemma template_partial_prefix_relevant_case Γ ci p t u brs md id :
 template_inductive Σ ci.(ci_ind) = Some (md,id) -> id.(Ast.Env.ind_relevance) = Relevant ->
 template_partial_prefix Γ t u ->
 template_partial_prefix Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof. intros; eapply (template_generic_prefix_relevant_case Σ universes (model := template_partial_local_model Σ universes)); eassumption. Qed.
End Prefixes.
