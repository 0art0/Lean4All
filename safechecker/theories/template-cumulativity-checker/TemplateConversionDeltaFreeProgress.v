(* Distributed under the terms of the MIT license. *)
(** Expanded reference work for resuming a delta-free head prefix. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
  TemplateConversionDeltaFree TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeWork TemplateConversionDeltaFocusStrict.
From MetaRocq.SafeChecker Require Export TemplateConversionDeltaFreeWork.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.

Module TemplateDeltaFreeProgress.
Import TemplateDeltaFreeTotality.

Include TemplateDeltaFreeWork.

Section Progress.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation reference := (@TemplateDeltaFreeWork.head_backend_step declarations universes backend).

Definition head_work Γ subject retained work :=
  execution_work reference (reference (split_local (request_whnf Γ subject))) (Some retained) work.

Definition resumption Γ retained opaque work :=
  forall next, TemplateDeltaStrictFocus.unfold declarations universes opaque = Some next ->
    exists remaining, head_work Γ next retained remaining /\ remaining < work.

Fixpoint constant_endpoint (subject : Ast.term) : Prop :=
  match subject with
  | Ast.tConst name instance => exists cb,
      template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) /\
      cb.(Ast.Env.cst_body) = None
  | Ast.tApp head _ => constant_endpoint head
  | _ => True
  end.

Lemma constant_endpoint_append subject extra :
  constant_endpoint subject -> constant_endpoint (Ast.mkApps subject extra).
Proof.
  destruct extra,subject; cbn [Ast.mkApps constant_endpoint]; tauto.
Qed.

Lemma constant_endpoint_decompose subject head arguments :
  constant_endpoint subject -> AstUtils.decompose_app subject = (head,arguments) -> constant_endpoint head.
Proof.
  destruct subject; cbn [AstUtils.decompose_app]; intros ready same;
    inversion same; subst; exact ready.
Qed.

Definition endpoint_calls (query : template_request) : template_response query -> Prop :=
  match query as q return template_response q -> Prop with
  | request_whnf Γ subject => fun answer => match answer with
      Some result => constant_endpoint result | None => True end
  | _ => fun _ => True
  end.

Inductive endpoint_terminal : orec template_request template_response (option Ast.term) -> Prop :=
| endpoint_return answer :
    (forall result, answer = Some result -> constant_endpoint result) ->
    endpoint_terminal (o_ret answer)
| endpoint_guard (condition : hProp) next :
    (forall ready : condition, endpoint_terminal (next ready)) ->
    endpoint_terminal (o_grd condition next)
| endpoint_request query next :
    (forall value, endpoint_terminal (next value)) ->
    endpoint_terminal (o_rec query next)
| endpoint_head Γ subject : endpoint_terminal (TemplatePartial.call_whnf Γ subject).

Lemma endpoint_terminal_sound tree result :
  endpoint_terminal tree -> annotated endpoint_calls tree (Some result) -> constant_endpoint result.
Proof.
  intro shape. induction shape in result |- *; intro execution.
  - apply annotated_return_inv in execution. now apply H.
  - depelim execution. eapply H0; eassumption.
  - depelim execution. eapply H0; eassumption.
  - exact (annotated_request endpoint_calls (request_whnf Γ subject) (Some result) execution).
Qed.

Ltac endpoint_tree :=
  repeat first [
    apply endpoint_head
  | apply endpoint_return; intros ? same; first [discriminate same|injection same as <-];
      first [assumption | apply constant_endpoint_append; assumption |
        cbn [constant_endpoint Ast.mkApps]; exact I]
  | apply endpoint_guard; intro
  | apply endpoint_request; intro
  | progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf
      TemplatePartial.sort_of TemplatePartial.compare TemplatePartial.p_quot_step orec_bind]
  | lazymatch goal with |- endpoint_terminal (match ?choice with _ => _ end) =>
      destruct choice end ].

Lemma projection_endpoint Γ projection head :
  endpoint_terminal (TemplatePartial.p_projection_step Γ projection head).
Proof. unfold TemplatePartial.p_projection_step. endpoint_tree. Qed.

Lemma singleton_endpoint Γ info predicate subject branches cd branch fields :
  endpoint_terminal (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ
    info predicate subject branches cd branch fields).
Proof. unfold TemplatePartial.p_singleton_finish. endpoint_tree. Qed.

Lemma application_endpoint Γ head arguments : constant_endpoint head ->
  endpoint_terminal (TemplatePartial.p_application_step declarations universes Γ head arguments).
Proof.
  intro ready. unfold TemplatePartial.p_application_step.
  destruct head; endpoint_tree.
  all: unfold TemplatePartial.p_quot_step; endpoint_tree.
Qed.

Lemma case_endpoint Γ info predicate subject branches :
  endpoint_terminal (TemplatePartial.p_case_step declarations universes
    TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare Γ
    info predicate subject branches).
Proof.
  unfold TemplatePartial.p_case_step. endpoint_tree.
  all: unfold TemplatePartial.p_singleton_finish; endpoint_tree.
Qed.

Lemma whnf_endpoint Γ subject result :
  annotated endpoint_calls (TemplatePartial.whnf_step declarations universes Γ subject) (Some result) ->
  constant_endpoint result.
Proof.
  intro execution.
  destruct subject as [n|id|ev xs|sort|subject kind A|na A body|na A body|na value A body|
    function arguments|name instance|ind instance|ind index instance|info predicate subject branches|
    projection subject|definitions index|definitions index|integer|floating|string|instance xs default A|native_ind native_value| ].
  all: try solve [lazymatch type of execution with annotated _ ?tree _ =>
    eapply (endpoint_terminal_sound tree result);
      [unfold TemplatePartial.whnf_step;
       try unfold TemplatePartial.p_projection_step;
       try unfold TemplatePartial.p_case_step;
       try unfold TemplatePartial.p_singleton_finish;
       endpoint_tree|exact execution] end].
  - cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
    depelim execution. destruct value as [middle|]; [|now depelim execution].
    cbn in execution. cbn [endpoint_calls] in H.
    destruct (AstUtils.decompose_app middle) as [head prefix] eqn:spine.
    eapply endpoint_terminal_sound; [apply application_endpoint|exact execution].
    eapply constant_endpoint_decompose; eassumption.
  - cbn [TemplatePartial.whnf_step] in execution.
    destruct (template_lookup declarations name) as [declaration|] eqn:found.
    2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution; now depelim execution.
    destruct declaration as [cb|md].
    2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution; now depelim execution.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
    destruct (Ast.Env.cst_body cb) as [body|] eqn:transparent.
    + lazymatch type of execution with annotated _ ?tree _ =>
        eapply (endpoint_terminal_sound tree result); [apply endpoint_head|exact execution] end.
    + apply annotated_return_inv in execution. injection execution as same. subst result.
      exists cb. now split.
Qed.

Definition endpoint_split (query : template_split_request) : template_split_response query -> Prop :=
  match query as q return template_split_response q -> Prop with
  | split_local (request_whnf Γ subject) => endpoint_calls (request_whnf Γ subject)
  | _ => fun _ => True
  end.

Lemma endpoint_import {X} (tree : orec template_request template_response X) result :
  annotated endpoint_split (template_split_import tree) result -> annotated endpoint_calls tree result.
Proof.
  induction tree as [value|condition next ih|query next ih]; intro execution.
  - cbn [template_split_import] in execution. depelim execution. constructor.
  - cbn [template_split_import] in execution. depelim execution.
    econstructor. now apply ih.
  - destruct query; cbn [template_split_import] in execution; depelim execution.
    all: econstructor; [eassumption|now apply ih].
Qed.

Theorem retained_endpoint_constant_opaque query answer :
  graph reference query answer -> endpoint_split query answer.
Proof.
  apply annotated_graph_induction. intros q value execution.
  destruct q as [q|Γ A s Δ B r t u|Γ Δ t u]; try exact I.
  destruct q as [Γ subject|Γ subject|Γ subject|Γ A s t u|Γ t u]; try exact I.
  destruct value as [result|]; [|exact I].
  rewrite TemplateDeltaFreeWork.head_backend_whnf in execution.
  apply endpoint_import in execution. exact (whnf_endpoint Γ subject result execution).
Qed.

End Progress.
End TemplateDeltaFreeProgress.
