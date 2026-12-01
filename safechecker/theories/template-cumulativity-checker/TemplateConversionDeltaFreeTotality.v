(* Distributed under the terms of the MIT license. *)
(** Metadata used to transfer finite retained head computations to opaque
    head exposure. Quotient primitives cannot also have transparent bodies:
    otherwise keeping their heads opaque could introduce a new argument
    demand that the retained computation avoided by unfolding the body. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionDeltaFree TemplateConversionExecution.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import Lia.
From Equations.Prop Require Import DepElim.

Import TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionEnvironment.

Module TemplateDeltaFreeTotality.

Definition quotient_bodies_opaque (declarations : Ast.Env.global_declarations) :=
  forall name cb kind,
    template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
    cb.(Ast.Env.cst_quot) = Some kind -> cb.(Ast.Env.cst_body) = None.

Section Metadata.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (constants : template_constants_translated Σ declarations).

Lemma translated_quotient_bodies_opaque : quotient_bodies_opaque declarations.
Proof.
  intros name cb kind found tagged.
  destruct (snd constants name cb found) as [decl [declared ->]].
  change (decl.(cst_quot) = Some kind) in tagged.
  change (option_map trans decl.(cst_body) = None).
  rewrite (PCUICNormalComplete.quot_constant_body wfΣ declared tagged).
  reflexivity.
Qed.

End Metadata.

(** Count every expanded call-tree node, including repeated calls. This
    measure is additive across a rebuilt elimination context, unlike the
    maximum call-stack depth. *)
Section Work.
Context {Q : Type} {R : Q -> Type} (step : forall q, orec Q R (R q)).

Inductive execution_work {q} : orec Q R (R q) -> R q -> nat -> Prop :=
| work_return result : execution_work (o_ret result) result 1
| work_guard (condition : hProp) next result (ready : condition) work :
    execution_work (next ready) result work ->
    execution_work (o_grd condition next) result (S work)
| work_call query next intermediate result called continued :
    execution_work (step query) intermediate called ->
    execution_work (next intermediate) result continued ->
    execution_work (o_rec query next) result (S (called + continued)).

Lemma finite_graph_has_work q (tree : orec Q R (R q)) result :
  orec_graph step tree result -> exists work, execution_work tree result work.
Proof.
  intro execution. induction execution.
  - exists 1. constructor.
  - destruct IHexecution as [work evaluated]. exists (S work). econstructor; exact evaluated.
  - destruct IHexecution1 as [called first].
    destruct IHexecution2 as [continued last].
    exists (S (called + continued)). econstructor; eassumption.
Qed.

Lemma execution_work_graph q (tree : orec Q R (R q)) result work :
  execution_work tree result work -> orec_graph step tree result.
Proof.
  intro execution. induction execution; econstructor; eassumption.
Qed.

Lemma execution_work_positive q (tree : orec Q R (R q)) result work :
  execution_work tree result work -> 0 < work.
Proof. intro execution. destruct execution; lia. Qed.

Lemma work_call_progress called continued :
  called < S (called + continued) /\ continued < S (called + continued).
Proof. lia. Qed.

End Work.

Section Annotation.
Context {Q : Type} {R : Q -> Type}.
Inductive annotated (calls : forall q, R q -> Prop) {X : Type} :
  orec Q R X -> X -> Prop :=
| annotated_return value : annotated calls (o_ret value) value
| annotated_guard (condition : hProp) next result (ready : condition) :
    annotated calls (next ready) result -> annotated calls (o_grd condition next) result
| annotated_call query next value result :
    calls query value -> annotated calls (next value) result ->
    annotated calls (o_rec query next) result.
Derive Signature for annotated.

Context (calls : forall q, R q -> Prop).
Lemma annotated_bind_inv {X Y} (tree : orec Q R X)
  (next : X -> orec Q R Y) result :
  annotated calls (orec_bind tree next) result ->
  exists value, annotated calls tree value /\ annotated calls (next value) result.
Proof.
  induction tree as [value|condition next' ih|query next' ih]; cbn; intro execution.
  - exists value. split; [constructor|exact execution].
  - depelim execution. destruct (ih ready execution) as [value [first last]].
    exists value. split; [econstructor; exact first|exact last].
  - depelim execution. destruct (ih value execution) as [returned [first last]].
    exists returned. split; [econstructor; eassumption|exact last].
Qed.
Lemma annotated_return_inv {X} (first last : X) :
  annotated calls (o_ret first) last -> first = last.
Proof. intro execution. now depelim execution. Qed.
Lemma annotated_request query answer :
  annotated calls (o_rec query o_ret) answer -> calls query answer.
Proof.
  intro execution. depelim execution.
  apply annotated_return_inv in execution. now rewrite <- execution.
Qed.
Lemma annotated_graph_induction
  (step : forall query, orec Q R (R query))
  (closed : forall query result, annotated calls (step query) result -> calls query result) :
  forall query result, graph step query result -> calls query result.
Proof.
  intros query result execution. apply closed.
  unfold graph in execution. induction execution.
  - constructor.
  - econstructor; exact IHexecution.
  - econstructor; [apply closed; exact IHexecution1|exact IHexecution2].
Qed.
End Annotation.

Section Blocked.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison).

(** A precise obstruction follows only the evaluator's demanded positions.
    Pending application arguments are kept in each constructor, so appending
    an outer spine preserves the selected fixpoint or quotient argument. *)
Inductive blocked : Ast.term -> Prop :=
| blocked_constant name instance cb body arguments :
    template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
    cb.(Ast.Env.cst_body) = Some body ->
    blocked (Ast.mkApps (Ast.tConst name instance) arguments)
| blocked_fix definitions index arguments matched body argument :
    template_unfold false definitions index = Some (matched,body) ->
    nth_error arguments matched = Some argument ->
    template_fix_relevance definitions index = Some Relevant ->
    blocked argument ->
    blocked (Ast.mkApps (Ast.tFix definitions index) arguments)
| blocked_projection projection subject arguments :
    blocked subject ->
    blocked (Ast.mkApps (Ast.tProj projection subject) arguments)
| blocked_case info predicate subject branches arguments md id :
    template_inductive declarations info.(ci_ind) = Some (md,id) ->
    id.(Ast.Env.ind_relevance) = Relevant ->
    blocked subject ->
    blocked (Ast.mkApps (Ast.tCase info predicate subject branches) arguments)
| blocked_quotient name instance cb kind arguments matched argument :
    template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
    cb.(Ast.Env.cst_body) = None ->
    cb.(Ast.Env.cst_quot) = Some kind ->
    template_quot_registered universes name = true ->
    (match kind with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) ->
    nth_error arguments matched = Some argument ->
    TemplatePartial.template_quot_relevance cb instance matched = Some Relevant ->
    blocked argument ->
    blocked (Ast.mkApps (Ast.tConst name instance) arguments).

Definition is_discriminator subject :=
  match (AstUtils.decompose_app subject).1 with
  | Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => true
  | _ => false
  end.

Lemma blocked_not_discriminator subject : blocked subject -> is_discriminator subject = false.
Proof.
  intro stopped. destruct stopped; unfold is_discriminator;
    rewrite AstUtils.decompose_app_mkApps by reflexivity; reflexivity.
Qed.

Lemma blocked_not_quotient_constructor
  (opaque : quotient_bodies_opaque declarations) subject : blocked subject ->
  TemplatePartial.p_quot_mk_spine declarations subject = None.
Proof.
  intro stopped. destruct stopped; unfold TemplatePartial.p_quot_mk_spine;
    rewrite AstUtils.decompose_app_mkApps by reflexivity; cbn.
  - rewrite H. destruct arguments as [|a [|b [|c [|d rest]]]]; try reflexivity.
    destruct (Ast.Env.cst_quot cb) as [kind|] eqn:tagged; [|reflexivity].
    destruct kind; try reflexivity.
    pose proof (opaque _ _ _ H tagged). congruence.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite H. destruct arguments as [|a [|b [|c [|d rest]]]]; try reflexivity.
    rewrite H1. destruct kind; cbn in H3; try contradiction; reflexivity.
Qed.

Lemma replace_selected_argument {X} (arguments : list X) matched argument :
  nth_error arguments matched = Some argument ->
  firstn matched arguments ++ argument :: skipn (S matched) arguments = arguments.
Proof.
  induction matched in arguments |- *; destruct arguments; cbn; try discriminate.
  - intro found. inversion found. reflexivity.
  - intro found. f_equal. now apply IHmatched.
Qed.

Lemma selected_argument_append {X} (arguments extra : list X) matched argument :
  nth_error arguments matched = Some argument ->
  nth_error (arguments ++ extra) matched = Some argument.
Proof.
  intro selected. rewrite nth_error_app1; [exact selected|].
  apply nth_error_Some. rewrite selected. discriminate.
Qed.

Lemma selected_argument_replace {X} (arguments : list X) matched original replacement :
  nth_error arguments matched = Some original ->
  nth_error (firstn matched arguments ++ replacement :: skipn (S matched) arguments) matched = Some replacement.
Proof.
  induction matched in arguments |- *; destruct arguments; cbn; try discriminate.
  - reflexivity.
  - intro selected. now apply IHmatched.
Qed.

Lemma blocked_append subject extra : blocked subject -> blocked (Ast.mkApps subject extra).
Proof.
  intro stopped. destruct stopped; rewrite AstUtils.mkApps_app;
    eauto using blocked_constant, blocked_fix, blocked_projection, blocked_case,
      blocked_quotient, selected_argument_append.
Qed.

Section Stability.
Context (backend : template_split_backend declarations universes).
Local Abbreviation machine := (@TemplateDeltaFree.step declarations universes backend).
Local Abbreviation head_graph Γ subject result :=
  (graph machine (request_whnf Γ subject) (Some result)).

Lemma opaque_constant_graph Γ name instance :
  head_graph Γ (Ast.tConst name instance) (Ast.tConst name instance).
Proof. constructor. Qed.

Lemma opaque_application_graph Γ function arguments reduced result :
  head_graph Γ function reduced ->
  orec_returns machine
    (let '(head,prefix) := AstUtils.decompose_app reduced in
      TemplateDeltaFree.application_step declarations universes Γ head (prefix ++ arguments))
    (Some result) ->
  head_graph Γ (Ast.tApp function arguments) result.
Proof.
  intros function_graph continued. unfold graph. apply orec_returns_graph.
  cbn [TemplateDeltaFree.step TemplateDeltaFree.whnf_application
    TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  econstructor; [exact function_graph|exact continued].
Qed.

Lemma opaque_projection_graph Γ projection subject reduced :
  blocked reduced -> head_graph Γ subject reduced ->
  head_graph Γ (Ast.tProj projection subject) (Ast.tProj projection reduced).
Proof.
  intros stopped subject_graph. unfold graph. apply orec_returns_graph.
  cbn [TemplateDeltaFree.step TemplatePartial.whnf_step TemplatePartial.action_bind
    TemplatePartial.call_whnf orec_bind].
  econstructor; [exact subject_graph|].
  unfold TemplatePartial.p_projection_step.
  pose proof (blocked_not_discriminator _ stopped) as shape.
  destruct (AstUtils.decompose_app reduced) as [head arguments] eqn:view.
  unfold is_discriminator in shape. rewrite view in shape. cbn in shape.
  destruct head; try discriminate; constructor.
Qed.

Lemma opaque_case_graph Γ info predicate subject reduced branches md id :
  template_inductive declarations info.(ci_ind) = Some (md,id) ->
  id.(Ast.Env.ind_relevance) = Relevant ->
  blocked reduced -> head_graph Γ subject reduced ->
  head_graph Γ (Ast.tCase info predicate subject branches)
    (Ast.tCase info predicate reduced branches).
Proof.
  intros declaration relevant stopped subject_graph. unfold graph. apply orec_returns_graph.
  cbn [TemplateDeltaFree.step TemplatePartial.whnf_step].
  unfold TemplatePartial.p_case_step. rewrite declaration.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  econstructor; [exact subject_graph|].
  cbn [orec_bind].
  pose proof (blocked_not_discriminator _ stopped) as shape.
  destruct (AstUtils.decompose_app reduced) as [head arguments] eqn:view.
  unfold is_discriminator in shape. rewrite view in shape. cbn in shape.
  destruct head; try discriminate; constructor.
Qed.

Lemma blocked_self_graph
  (opaque : quotient_bodies_opaque declarations) Γ subject :
  blocked subject -> head_graph Γ subject subject.
Proof.
  intro stopped.
  induction stopped as
    [name instance cb body arguments found body_found
    |definitions index arguments matched body argument unfolded selected relevant stopped ih
    |projection subject arguments stopped ih
    |info predicate subject branches arguments md id found relevant stopped ih
    |name instance cb kind arguments matched argument found body_found tagged registered
       selected_kind selected relevant stopped ih].
  - destruct arguments as [|argument arguments].
    + apply opaque_constant_graph.
    + apply opaque_application_graph with (reduced := Ast.tConst name instance).
      * apply opaque_constant_graph.
      * cbn [List.app AstUtils.decompose_app]. unfold TemplateDeltaFree.application_step.
        rewrite found. cbn. rewrite body_found. constructor.
  - destruct arguments as [|first arguments].
    + destruct matched; discriminate selected.
    + apply opaque_application_graph with (reduced := Ast.tFix definitions index).
      * constructor.
      * cbn [List.app AstUtils.decompose_app TemplateDeltaFree.application_step
          TemplatePartial.p_application_step]. rewrite unfolded.
        cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite selected, relevant.
        cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
        econstructor; [exact ih|].
        cbn [orec_bind].
        pose proof (blocked_not_discriminator _ stopped) as shape.
        destruct (AstUtils.decompose_app argument) as [head prefix] eqn:view.
        unfold is_discriminator in shape. rewrite view in shape. cbn in shape.
        rewrite (replace_selected_argument _ _ _ selected).
        destruct head; try discriminate; constructor.
  - destruct arguments as [|argument arguments].
    + exact (opaque_projection_graph Γ projection subject subject stopped ih).
    + apply opaque_application_graph with (reduced := Ast.tProj projection subject).
      * exact (opaque_projection_graph Γ projection subject subject stopped ih).
      * cbn [List.app AstUtils.decompose_app TemplateDeltaFree.application_step
          TemplatePartial.p_application_step]. constructor.
  - destruct arguments as [|argument arguments].
    + exact (opaque_case_graph Γ info predicate subject subject branches md id found relevant stopped ih).
    + apply opaque_application_graph with (reduced := Ast.tCase info predicate subject branches).
      * exact (opaque_case_graph Γ info predicate subject subject branches md id found relevant stopped ih).
      * cbn [List.app AstUtils.decompose_app TemplateDeltaFree.application_step
          TemplatePartial.p_application_step]. constructor.
  - destruct arguments as [|first arguments].
    + apply opaque_constant_graph.
    + apply opaque_application_graph with (reduced := Ast.tConst name instance).
      * apply opaque_constant_graph.
      * cbn [List.app AstUtils.decompose_app]. unfold TemplateDeltaFree.application_step.
        rewrite found. cbn. rewrite body_found.
        unfold TemplatePartial.p_application_step. rewrite registered, found, tagged.
        destruct kind; cbn in selected_kind; try contradiction; subst matched.
        all: cbn; unfold TemplatePartial.p_quot_step; rewrite selected;
          cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]; rewrite relevant;
          cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
        all: econstructor; [exact ih|].
        all: cbn [orec_bind].
        all: rewrite (blocked_not_quotient_constructor opaque _ stopped).
        all: rewrite (replace_selected_argument _ _ _ selected).
        all: destruct (nth_error (first :: arguments) 3); constructor.
Qed.

Lemma blocked_application_returns (opaque : quotient_bodies_opaque declarations) Γ subject extra : blocked subject ->
  let '(head, arguments) := AstUtils.decompose_app subject in
  orec_returns machine (TemplateDeltaFree.application_step declarations universes Γ head (arguments ++ extra))
    (Some (Ast.mkApps subject extra)).
Proof.
  intro stopped. destruct stopped as
    [name instance cb body arguments found transparent
    |definitions index arguments matched body argument unfolded selected relevant stopped
    |projection subject arguments stopped
    |info predicate subject branches arguments md id found relevant stopped
    |name instance cb kind arguments matched argument found transparent tagged registered selected_kind selected relevant stopped];
    rewrite AstUtils.decompose_app_mkApps by reflexivity;
    rewrite AstUtils.mkApps_app; cbn.
  - unfold TemplateDeltaFree.application_step. rewrite found, transparent. constructor.
  - unfold TemplateDeltaFree.application_step, TemplatePartial.p_application_step.
    rewrite unfolded. cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
    rewrite (selected_argument_append arguments extra matched argument selected), relevant.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
    econstructor; [exact (blocked_self_graph opaque Γ argument stopped)|].
    cbn [orec_bind]. pose proof (blocked_not_discriminator argument stopped) as not_constructor.
    unfold is_discriminator in not_constructor.
    destruct (AstUtils.decompose_app argument) as [head pending]; destruct head; try discriminate;
      cbn [TemplatePartial.lift_option];
      rewrite (replace_selected_argument (arguments ++ extra) matched argument
        (selected_argument_append arguments extra matched argument selected)); constructor.
  - unfold TemplateDeltaFree.application_step, TemplatePartial.p_application_step,
      TemplatePartial.lift_option. constructor.
  - unfold TemplateDeltaFree.application_step, TemplatePartial.p_application_step,
      TemplatePartial.lift_option. constructor.
  - unfold TemplateDeltaFree.application_step. rewrite found, transparent.
    unfold TemplatePartial.p_application_step. rewrite registered, tagged.
    destruct kind; cbn in selected_kind; try contradiction; subst matched.
    all: cbn; unfold TemplatePartial.p_quot_step;
      rewrite (selected_argument_append arguments extra _ argument selected);
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]; rewrite relevant;
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
    all: econstructor; [exact (blocked_self_graph opaque Γ argument stopped)|].
    all: cbn [orec_bind]; rewrite (blocked_not_quotient_constructor opaque argument stopped).
    all: cbn [TemplatePartial.lift_option];
      rewrite (replace_selected_argument (arguments ++ extra) _ argument
        (selected_argument_append arguments extra _ argument selected)); constructor.
Qed.

Lemma opaque_blocked_application (opaque : quotient_bodies_opaque declarations) Γ function arguments subject :
  head_graph Γ function subject -> blocked subject ->
  head_graph Γ (Ast.tApp function arguments) (Ast.mkApps subject arguments).
Proof.
  intros computed stopped. eapply opaque_application_graph; [exact computed|].
  pose proof (blocked_application_returns opaque Γ subject arguments stopped) as stable.
  destruct (AstUtils.decompose_app subject) as [head prefix]. exact stable.
Qed.

Definition answer_prefix (retained actual : Ast.term) : Prop :=
  actual = retained \/ blocked actual.

Definition prefix_calls (query : template_request) (answer : template_response query) : Prop :=
  match query as q return template_response q -> Prop with
  | request_whnf Γ subject => fun answer => match answer with
      | Some retained => exists actual, head_graph Γ subject actual /\ answer_prefix retained actual
      | None => True
      end
  | q => fun result => TemplateDeltaFree.local_reference declarations universes q ↦ result
  end answer.

Lemma prefix_nonhead query answer
  (not_head : match query with request_whnf _ _ => False | _ => True end) :
  prefix_calls query answer -> graph machine query answer.
Proof.
  destruct query; try contradiction; cbn [prefix_calls]; intros [ready computed];
    apply (orec_returns_graph machine); cbn [TemplateDeltaFree.step];
    econstructor 2 with (h := ready); rewrite (computed ready); constructor.
Qed.

Lemma prefix_retained Γ subject answer :
  annotated prefix_calls (TemplatePartial.call_whnf Γ subject) (Some answer) ->
  exists actual, head_graph Γ subject actual /\ answer_prefix answer actual.
Proof. exact (annotated_request prefix_calls (request_whnf Γ subject) (Some answer)). Qed.

Definition tree_prefix (tree : TemplatePartial.action Ast.term) retained : Prop :=
  exists actual, orec_returns machine tree (Some actual) /\ answer_prefix retained actual.

(** Head calls in these trees are terminal: their answer is forwarded rather
    than inspected by another elimination. All other calls retain the chosen
    backend verbatim. *)
Inductive terminal_heads : TemplatePartial.action Ast.term -> Prop :=
| terminal_return answer : terminal_heads (o_ret answer)
| terminal_guard (condition : hProp) next :
    (forall ready : condition, terminal_heads (next ready)) ->
    terminal_heads (o_grd condition next)
| terminal_nonhead query next :
    (match query with request_whnf _ _ => False | _ => True end) ->
    (forall answer, terminal_heads (next answer)) ->
    terminal_heads (o_rec query next)
| terminal_head Γ subject : terminal_heads (TemplatePartial.call_whnf Γ subject).

Lemma terminal_heads_prefix tree retained : terminal_heads tree ->
  annotated prefix_calls tree (Some retained) -> tree_prefix tree retained.
Proof.
  intro shape. induction shape as
    [answer|condition next shape ih|query next nonhead shape ih|Γ subject]; intro execution.
  - apply annotated_return_inv in execution. subst answer.
    exists retained. split; [constructor|now left].
  - depelim execution. destruct (ih ready execution) as [actual [computed related]].
    exists actual. split; [econstructor; exact computed|exact related].
  - depelim execution. destruct (ih value execution) as [actual [computed related]].
    exists actual. split; [econstructor; [eapply prefix_nonhead; eassumption|exact computed]|exact related].
  - destruct (prefix_retained Γ subject retained execution) as [actual [computed related]].
    exists actual. split; [econstructor; [exact computed|constructor]|exact related].
Qed.

Ltac terminal_tree :=
  repeat first
  [ apply terminal_return
  | apply terminal_head
  | apply terminal_guard; intro
  | lazymatch goal with
    | |- terminal_heads (o_rec ?query ?next) =>
      apply terminal_nonhead; [exact I|intro]
    | |- terminal_heads (match ?choice with _ => _ end) => destruct choice
    end
  | progress cbn [TemplatePartial.action_bind TemplatePartial.lift_option
      TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare orec_bind]
  ].

Lemma projection_terminal Γ projection subject :
  terminal_heads (TemplatePartial.p_projection_step Γ projection subject).
Proof. unfold TemplatePartial.p_projection_step. terminal_tree. Qed.

Lemma singleton_terminal Γ info predicate subject branches cd branch fields :
  terminal_heads (TemplatePartial.p_singleton_finish TemplatePartial.call_whnf Γ
    info predicate subject branches cd branch fields).
Proof. unfold TemplatePartial.p_singleton_finish. terminal_tree. Qed.

Lemma quotient_prefix (opaque : quotient_bodies_opaque declarations)
  Γ name instance cb kind arguments matched retained
  (found : template_lookup declarations name = Some (Ast.Env.ConstantDecl cb))
  (transparent : cb.(Ast.Env.cst_body) = None)
  (tagged : cb.(Ast.Env.cst_quot) = Some kind)
  (registered : template_quot_registered universes name = true)
  (selected_kind : match kind with QuotLift => matched = 5 | QuotInd => matched = 4 | _ => False end) :
  annotated prefix_calls (TemplatePartial.p_quot_step declarations Γ
    (Ast.tConst name instance) cb instance arguments matched) (Some retained) ->
  tree_prefix (TemplatePartial.p_quot_step declarations Γ
    (Ast.tConst name instance) cb instance arguments matched) retained.
Proof.
  intro execution. unfold TemplatePartial.p_quot_step in execution |- *.
  destruct (nth_error arguments matched) as [argument|] eqn:selected.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  destruct (TemplatePartial.template_quot_relevance cb instance matched) as [relevance|] eqn:relevant.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  destruct relevance.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution |- *.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution.
  cbn [prefix_calls] in H. destruct H as [actual [computed [same|stopped]]].
  - subst actual. match type of execution with
    | annotated _ ?tree _ =>
      destruct (terminal_heads_prefix tree retained ltac:(terminal_tree) execution)
        as [actual [continued related]]
    end.
    exists actual. split; [econstructor; [exact computed|exact continued]|exact related].
  - exists (Ast.mkApps (Ast.tConst name instance)
      (firstn matched arguments ++ actual :: skipn (S matched) arguments)).
    split.
    + econstructor; [exact computed|].
      cbn [orec_bind].
      rewrite (blocked_not_quotient_constructor opaque actual stopped).
      cbn [TemplatePartial.lift_option]. constructor.
    + right. eapply blocked_quotient; try eassumption.
      eapply selected_argument_replace; exact selected.
Qed.

Lemma fix_prefix (opaque : quotient_bodies_opaque declarations) Γ definitions index arguments retained :
  annotated prefix_calls (TemplatePartial.p_application_step declarations universes Γ
    (Ast.tFix definitions index) arguments) (Some retained) ->
  tree_prefix (TemplatePartial.p_application_step declarations universes Γ
    (Ast.tFix definitions index) arguments) retained.
Proof.
  intro execution. unfold TemplatePartial.p_application_step in execution |- *.
  destruct (template_unfold false definitions index) as [[matched body]|] eqn:unfolded.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution |- *.
  destruct (nth_error arguments matched) as [argument|] eqn:selected.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  destruct (template_fix_relevance definitions index) as [relevance|] eqn:relevant.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  destruct relevance.
  2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution |- *.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution.
  cbn [prefix_calls] in H. destruct H as [actual [computed [same|stopped]]].
  - subst actual. match type of execution with
    | annotated _ ?tree _ =>
      destruct (terminal_heads_prefix tree retained ltac:(terminal_tree) execution)
        as [actual [continued related]]
    end.
    exists actual. split; [econstructor; [exact computed|exact continued]|exact related].
  - exists (Ast.mkApps (Ast.tFix definitions index)
      (firstn matched arguments ++ actual :: skipn (S matched) arguments)).
    split.
    + econstructor; [exact computed|].
      cbn [orec_bind].
      pose proof (blocked_not_discriminator actual stopped) as not_constructor.
      unfold is_discriminator in not_constructor.
      destruct (AstUtils.decompose_app actual) as [head pending]; destruct head; try discriminate;
        cbn [TemplatePartial.lift_option]; constructor.
    + right. eapply blocked_fix; try eassumption.
      eapply selected_argument_replace; exact selected.
Qed.

Lemma application_prefix (opaque : quotient_bodies_opaque declarations) Γ head arguments retained :
  annotated prefix_calls (TemplatePartial.p_application_step declarations universes Γ head arguments)
    (Some retained) ->
  tree_prefix (TemplateDeltaFree.application_step declarations universes Γ head arguments) retained.
Proof.
  intro execution.
  destruct head as [n|id|ev xs|sort|subject kind A|na A body|na A body|na value A body|
    function xs|name instance|ind instance|ind index instance|info predicate subject branches|
    projection subject|definitions index|definitions index|integer|floating|string|instance xs default A|native_ind native_value| ];
    cbn [TemplateDeltaFree.application_step].
  all: try solve [eapply terminal_heads_prefix;
    [unfold TemplatePartial.p_application_step; terminal_tree|exact execution]].
  all: try solve [exact (fix_prefix opaque Γ definitions index arguments retained execution)].
  destruct (template_lookup declarations name) as [declaration|] eqn:found.
  2: eapply terminal_heads_prefix;
    [unfold TemplatePartial.p_application_step; rewrite found; terminal_tree|exact execution].
  destruct declaration as [cb|md].
  2: eapply terminal_heads_prefix;
    [unfold TemplatePartial.p_application_step; rewrite found; terminal_tree|exact execution].
  destruct (Ast.Env.cst_body cb) as [body|] eqn:transparent.
  - exists (Ast.mkApps (Ast.tConst name instance) arguments). split; [constructor|].
    right. eapply blocked_constant; eassumption.
  - unfold TemplatePartial.p_application_step in execution |- *.
    destruct (template_quot_registered universes name) eqn:registered.
    2: eapply terminal_heads_prefix; [terminal_tree|exact execution].
    rewrite found in execution |- *.
    destruct (Ast.Env.cst_quot cb) as [kind|] eqn:tagged; [destruct kind|].
    all: try solve [eapply terminal_heads_prefix; [terminal_tree|exact execution]].
    all: eapply quotient_prefix; try eassumption; reflexivity.
Qed.

Lemma whnf_application_prefix (opaque : quotient_bodies_opaque declarations) Γ function arguments retained :
  annotated prefix_calls (TemplatePartial.whnf_step declarations universes Γ (Ast.tApp function arguments))
    (Some retained) ->
  exists actual, head_graph Γ (Ast.tApp function arguments) actual /\ answer_prefix retained actual.
Proof.
  intro execution. cbn [TemplatePartial.whnf_step TemplatePartial.action_bind
    TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution. cbn [prefix_calls] in H.
  destruct H as [actual [computed [same|stopped]]].
  - subst actual. destruct (AstUtils.decompose_app middle) as [head prefix] eqn:spine.
    destruct (application_prefix opaque Γ head (prefix ++ arguments) retained execution)
      as [actual [continued related]].
    exists actual. split; [eapply opaque_application_graph; [exact computed|rewrite spine; exact continued]|exact related].
  - exists (Ast.mkApps actual arguments). split.
    + eapply opaque_blocked_application; eassumption.
    + right. now apply blocked_append.
Qed.

Lemma whnf_projection_prefix (opaque : quotient_bodies_opaque declarations) Γ projection subject retained :
  annotated prefix_calls (TemplatePartial.whnf_step declarations universes Γ (Ast.tProj projection subject))
    (Some retained) ->
  exists actual, head_graph Γ (Ast.tProj projection subject) actual /\ answer_prefix retained actual.
Proof.
  intro execution. cbn [TemplatePartial.whnf_step TemplatePartial.action_bind
    TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution. cbn [prefix_calls] in H.
  destruct H as [actual [computed [same|stopped]]].
  - subst actual. destruct (terminal_heads_prefix _ retained
      (projection_terminal Γ projection middle) execution) as [actual [continued related]].
    exists actual. split; [|exact related].
    apply (orec_returns_graph machine). cbn [TemplateDeltaFree.step TemplatePartial.whnf_step
      TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
    econstructor; [exact computed|exact continued].
  - exists (Ast.tProj projection actual). split.
    + eapply opaque_projection_graph; [exact stopped|exact computed].
    + right. change (blocked (Ast.mkApps (Ast.tProj projection actual) [])).
      now apply blocked_projection.
Qed.

Lemma case_irrelevant_terminal Γ info predicate subject branches md id
  (found : template_inductive declarations info.(ci_ind) = Some (md,id))
  (relevant : id.(Ast.Env.ind_relevance) = Irrelevant) :
  terminal_heads (TemplatePartial.p_case_step declarations universes TemplatePartial.call_whnf
    TemplatePartial.sort_of TemplatePartial.compare Γ info predicate subject branches).
Proof.
  unfold TemplatePartial.p_case_step. rewrite found.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
  unfold TemplatePartial.p_compare_types. terminal_tree.
  all: apply singleton_terminal.
Qed.

Lemma whnf_case_prefix (opaque : quotient_bodies_opaque declarations) Γ info predicate subject branches retained :
  annotated prefix_calls (TemplatePartial.whnf_step declarations universes Γ
    (Ast.tCase info predicate subject branches)) (Some retained) ->
  exists actual, head_graph Γ (Ast.tCase info predicate subject branches) actual /\ answer_prefix retained actual.
Proof.
  intro execution. cbn [TemplatePartial.whnf_step] in execution.
  unfold TemplatePartial.p_case_step in execution.
  destruct (template_inductive declarations info.(ci_ind)) as [[md id]|] eqn:found.
  2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution; now depelim execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  destruct (Ast.Env.ind_relevance id) eqn:relevant.
  2: {
    assert (whole : annotated prefix_calls (TemplatePartial.p_case_step declarations universes
      TemplatePartial.call_whnf TemplatePartial.sort_of TemplatePartial.compare Γ info predicate subject branches)
      (Some retained)).
    { unfold TemplatePartial.p_case_step. rewrite found.
      cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. now rewrite relevant. }
    destruct (terminal_heads_prefix _ retained (case_irrelevant_terminal Γ info predicate subject branches md id found relevant) whole)
      as [actual [continued related]].
    exists actual. split; [|exact related].
    apply (orec_returns_graph machine). exact continued.
  }
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind] in execution.
  depelim execution. destruct value as [middle|]; [|now depelim execution].
  cbn in execution. cbn [prefix_calls] in H.
  destruct H as [actual [computed [same|stopped]]].
  - subst actual. match type of execution with
    | annotated _ ?tree _ =>
      destruct (terminal_heads_prefix tree retained ltac:(terminal_tree) execution)
        as [actual [continued related]]
    end.
    exists actual. split; [|exact related].
    apply (orec_returns_graph machine).
    cbn [TemplateDeltaFree.step TemplatePartial.whnf_step].
    unfold TemplatePartial.p_case_step. rewrite found.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. rewrite relevant.
    cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
    econstructor; [exact computed|exact continued].
  - exists (Ast.tCase info predicate actual branches). split.
    + eapply opaque_case_graph; [exact found|exact relevant|exact stopped|exact computed].
    + right. change (blocked (Ast.mkApps (Ast.tCase info predicate actual branches) [])).
      eapply blocked_case; eassumption.
Qed.

Lemma retained_head_graph Γ subject result
  (ordinary : match subject with Ast.tConst _ _ | Ast.tApp _ _ => False | _ => True end) :
  orec_returns machine (TemplatePartial.whnf_step declarations universes Γ subject) (Some result) ->
  head_graph Γ subject result.
Proof.
  intro execution. apply (orec_returns_graph machine).
  destruct subject; try contradiction; exact execution.
Qed.

Lemma terminal_whnf_prefix Γ subject retained
  (ordinary : match subject with Ast.tConst _ _ | Ast.tApp _ _ => False | _ => True end)
  (terminal : terminal_heads (TemplatePartial.whnf_step declarations universes Γ subject)) :
  annotated prefix_calls (TemplatePartial.whnf_step declarations universes Γ subject) (Some retained) ->
  exists actual, head_graph Γ subject actual /\ answer_prefix retained actual.
Proof.
  intro execution. destruct (terminal_heads_prefix _ retained terminal execution)
    as [actual [computed related]].
  exists actual. split; [eapply retained_head_graph; eassumption|exact related].
Qed.

Theorem whnf_step_prefix (opaque : quotient_bodies_opaque declarations) Γ subject retained :
  annotated prefix_calls (TemplatePartial.whnf_step declarations universes Γ subject) (Some retained) ->
  exists actual, head_graph Γ subject actual /\ answer_prefix retained actual.
Proof.
  intro execution.
  destruct subject as [n|id|ev xs|sort|subject kind A|na A body|na A body|na value A body|
    function arguments|name instance|ind instance|ind index instance|info predicate subject branches|
    projection subject|definitions index|definitions index|integer|floating|string|instance xs default A|native_ind native_value| ].
  all: try solve [eapply terminal_whnf_prefix;
    [exact I|unfold TemplatePartial.whnf_step; terminal_tree|exact execution]].
  all: try solve [eapply whnf_application_prefix; eassumption].
  all: try solve [eapply whnf_projection_prefix; eassumption].
  all: try solve [eapply whnf_case_prefix; eassumption].
  cbn [TemplatePartial.whnf_step] in execution.
  destruct (template_lookup declarations name) as [declaration|] eqn:found.
  2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution; now depelim execution.
  destruct declaration as [cb|md].
  2: cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution; now depelim execution.
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
  destruct (Ast.Env.cst_body cb) as [body|] eqn:transparent.
  - exists (Ast.tConst name instance). split; [apply opaque_constant_graph|].
    right. change (blocked (Ast.mkApps (Ast.tConst name instance) [])).
    eapply blocked_constant; eassumption.
  - apply annotated_return_inv in execution. injection execution as same. subst retained.
    exists (Ast.tConst name instance). split; [apply opaque_constant_graph|now left].
Qed.

Definition reference_calls (query : template_split_request) : template_split_response query -> Prop :=
  fun answer => graph (@template_split_body declarations universes backend) query answer /\
    match query as q return template_split_response q -> Prop with
    | split_local (request_whnf Γ subject) => prefix_calls (request_whnf Γ subject)
    | _ => fun _ => True
    end answer.

Definition imported_calls (query : template_request) : template_response query -> Prop :=
  match query as q return template_response q -> Prop with
  | request_whnf Γ subject => reference_calls (split_local (request_whnf Γ subject))
  | request_infer Γ subject => reference_calls (split_local (request_infer Γ subject))
  | request_sort Γ subject => reference_calls (split_local (request_sort Γ subject))
  | request_compare Γ A s t u => reference_calls (split_compare Γ A s Γ A s t u)
  | request_neutral Γ t u => reference_calls (split_neutral Γ Γ t u)
  end.

Lemma reference_call_prefix query answer :
  imported_calls query answer -> prefix_calls query answer.
Proof.
  destruct query; cbn [imported_calls reference_calls prefix_calls].
  - intros [_ ready]. exact ready.
  - intros [ready _]. exact (proj1 (computational_pfix_graph_iff _ _ _) ready).
  - intros [ready _]. exact (proj1 (computational_pfix_graph_iff _ _ _) ready).
  - intros [ready _]. exact (proj1 (computational_pfix_graph_iff _ _ _) ready).
  - intros [ready _]. exact (proj1 (computational_pfix_graph_iff _ _ _) ready).
Qed.

Lemma reference_import_prefix {X} (tree : orec template_request template_response X) result :
  annotated reference_calls (template_split_import tree) result -> annotated prefix_calls tree result.
Proof.
  induction tree as [value|condition next ih|query next ih]; intro execution.
  - cbn [template_split_import] in execution. depelim execution. constructor.
  - cbn [template_split_import] in execution. depelim execution.
    econstructor. now apply ih.
  - destruct query; cbn [template_split_import] in execution; depelim execution.
    all: econstructor; [apply reference_call_prefix; eassumption|now apply ih].
Qed.

Lemma reference_calls_graph {X} (tree : orec template_split_request template_split_response X) answer :
  annotated reference_calls tree answer ->
  orec_returns (@template_split_body declarations universes backend) tree answer.
Proof.
  intro execution. induction execution.
  - constructor.
  - econstructor. exact IHexecution.
  - econstructor; [exact (proj1 H)|exact IHexecution].
Qed.

Theorem reference_graph_prefix (opaque : quotient_bodies_opaque declarations) :
  forall query answer, graph (@template_split_body declarations universes backend) query answer ->
    reference_calls query answer.
Proof.
  apply annotated_graph_induction. intros query answer execution.
  split.
  - apply (orec_returns_graph (@template_split_body declarations universes backend)).
    now apply reference_calls_graph.
  - destruct query as [query|Γ A s Δ B r t u|Γ Δ t u]; try exact I.
    destruct query as [Γ subject|Γ subject|Γ subject|Γ A s t u|Γ t u]; try exact I.
    destruct answer as [retained|]; [|exact I].
    rewrite template_split_body_step in execution by reflexivity.
    apply reference_import_prefix in execution.
    exact (whnf_step_prefix opaque Γ subject retained execution).
Qed.

Theorem retained_head_totality (opaque : quotient_bodies_opaque declarations) Γ subject retained :
  graph (@template_split_body declarations universes backend)
    (split_local (request_whnf Γ subject)) (Some retained) ->
  exists actual, head_graph Γ subject actual /\ answer_prefix retained actual.
Proof.
  intro execution. exact (proj2 (reference_graph_prefix opaque _ _ execution)).
Qed.

Corollary expose_total (opaque : quotient_bodies_opaque declarations) Γ subject retained :
  @TemplateDeltaFree.local_reference declarations universes backend
    (request_whnf Γ subject) ↦ Some retained ->
  exists actual, @TemplateDeltaFree.expose declarations universes backend Γ subject ↦ Some actual /\
    answer_prefix retained actual.
Proof.
  intro computed.
  change (computational_pfix (@template_split_body declarations universes backend)
    (split_local (request_whnf Γ subject)) ↦ Some retained) in computed.
  destruct (retained_head_totality opaque Γ subject retained
    (proj2 (computational_pfix_graph_iff _ _ _) computed)) as [actual [exposed related]].
  exists actual. split; [|exact related].
  exact (proj1 (computational_pfix_graph_iff machine (request_whnf Γ subject) (Some actual)) exposed).
Qed.

Corollary expose_defined (opaque : quotient_bodies_opaque declarations) Γ subject retained :
  @TemplateDeltaFree.local_reference declarations universes backend
    (request_whnf Γ subject) ↦ Some retained ->
  defined (@TemplateDeltaFree.expose declarations universes backend Γ subject).
Proof.
  intro computed. destruct (expose_total opaque Γ subject retained computed)
    as [actual [[ready value] related]]. exact ready.
Qed.

End Stability.
End Blocked.
End TemplateDeltaFreeTotality.
