(* Distributed under the terms of the MIT license. *)
(** A demanded unfolding removes retained head-evaluation work. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.Template Require Import TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
 TemplateConversionDeltaHeights TemplateConversionDeltaFocus TemplateConversionDeltaFocusStrict
 TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFreeTotality
 TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeFusion TemplateConversionHeadStableComplete.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateDeltaStrictFocusProgress.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeWork TemplateDeltaFocus.
Section Progress.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : TemplateDeltaFreeWork.head_backend declarations universes).
Local Abbreviation reference := (@TemplateDeltaFreeWork.head_backend_step declarations universes backend).
Local Abbreviation local_calls := (TemplateDeltaFreeWork.local_calls declarations universes backend).
Local Abbreviation local_work := (weighted local_calls).
Local Abbreviation head_work := (@TemplateDeltaFreeFusion.head_work declarations universes backend).
Local Abbreviation head_graph := (@TemplateDeltaFreeFusion.head_graph declarations universes backend).
Local Abbreviation head_weighted := (TemplateDeltaFreeFusion.head_weighted declarations universes backend).
Local Abbreviation weighted_head := (TemplateDeltaFreeFusion.weighted_head declarations universes backend).

Lemma selected_prefix (prefix : list Ast.term) subject suffix :
 nth_error (prefix ++ subject :: suffix) (length prefix) = Some subject.
Proof. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. Qed.
Lemma selected_firstn (prefix : list Ast.term) subject suffix :
 firstn (length prefix) (prefix ++ subject :: suffix) = prefix.
Proof. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r. Qed.
Lemma selected_skipn (prefix : list Ast.term) subject suffix :
 skipn (S (length prefix)) (prefix ++ subject :: suffix) = suffix.
Proof.
 rewrite skipn_app, skipn_all2 by lia.
 replace (S (length prefix) - length prefix) with 1 by lia. reflexivity.
Qed.
Lemma selected_mkApps function prefix subject suffix : Ast.isApp function = false ->
 Ast.mkApps function (prefix ++ subject :: suffix) = Ast.tApp function (prefix ++ subject :: suffix).
Proof. destruct prefix,function; cbn; intro atomic; try discriminate; reflexivity. Qed.

Lemma argument_replay Γ function prefix suffix old next
 (continue : Ast.term -> TemplatePartial.action Ast.term) result work :
 Ast.isApp function = false -> head_graph Γ function function ->
 TemplatePartial.p_application_step declarations universes Γ function (prefix ++ old :: suffix) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ old) continue ->
 TemplatePartial.p_application_step declarations universes Γ function (prefix ++ next :: suffix) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ next) continue ->
 (forall value called, head_work Γ old value called ->
    exists remaining, head_work Γ next value remaining /\ remaining < called) ->
 head_work Γ (Ast.tApp function (prefix ++ old :: suffix)) result work ->
 exists remaining, head_work Γ (Ast.tApp function (prefix ++ next :: suffix)) result remaining /\ remaining < work.
Proof.
 intros atomic fixed old_step next_step replace execution.
 pose proof (head_weighted _ _ _ _ execution) as initial.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf
   orec_bind] in initial.
 depelim initial. destruct value as [exposed|]; cbn in initial; [|now depelim initial].
 assert (same : Some exposed = Some function).
 { eapply (@graph_functional template_split_request template_split_response reference
     (split_local (request_whnf Γ function)) (Some exposed) (Some function)).
   - exact (execution_work_graph reference _ _ _ _ H).
   - exact fixed. }
 injection same as <-. pose proof H as function_call.
 rewrite (TemplateDeltaFreeFusion.atom_decompose _ atomic) in initial.
 cbn in initial. rewrite old_step in initial.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in initial.
 depelim initial. destruct value as [argument|]; cbn in initial; [|now depelim initial].
 match goal with
 | argument_call : local_calls (request_whnf Γ old) (Some argument) ?called |- _ =>
   destruct (replace argument called argument_call) as [remaining [new_call smaller]]
 end.
 lazymatch type of function_call with local_calls _ _ ?function_work =>
 lazymatch type of initial with local_work _ _ ?tail_work =>
 exists (S (function_work + S (remaining + tail_work))) end end.
 split; [|lia].
 apply weighted_head. cbn [TemplatePartial.whnf_step TemplatePartial.action_bind
   TemplatePartial.call_whnf orec_bind].
 econstructor; [exact function_call|]. cbn.
 rewrite (TemplateDeltaFreeFusion.atom_decompose _ atomic). cbn. rewrite next_step.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
 econstructor; [exact new_call|]. exact initial.
Qed.

Definition fix_continue Γ function body prefix suffix (value : Ast.term) : TemplatePartial.action Ast.term :=
 let '(head,_) := AstUtils.decompose_app value in
 match head with
 | Ast.tConstruct _ _ _ => TemplatePartial.call_whnf Γ (Ast.mkApps body (prefix ++ value :: suffix))
 | _ => o_ret (Some (Ast.mkApps function (prefix ++ value :: suffix))) end.
Lemma fix_prefix Γ (definitions : TemplateBasicAst.mfixpoint Ast.term) index definition prefix suffix old :
 nth_error definitions index = Some definition ->
 definition.(rarg) = length prefix -> template_fix_relevance definitions index = Some Relevant ->
 TemplatePartial.p_application_step declarations universes Γ (Ast.tFix definitions index)
  (prefix ++ old :: suffix) =
 TemplatePartial.action_bind (TemplatePartial.call_whnf Γ old)
  (fix_continue Γ (Ast.tFix definitions index)
   (Ast.subst0 (template_recursive_subst false definitions) definition.(dbody)) prefix suffix).
Proof.
 intros selected position relevant. unfold TemplatePartial.p_application_step,template_unfold.
 rewrite selected. cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rewrite position,selected_prefix,relevant.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
 rewrite selected_firstn,selected_skipn. reflexivity.
Qed.
Definition quot_continue Γ function prefix suffix (value : Ast.term) : TemplatePartial.action Ast.term :=
 match TemplatePartial.p_quot_mk_spine declarations value,nth_error prefix 3 with
 | Some element,Some handler => TemplatePartial.call_whnf Γ (Ast.mkApps handler (element :: suffix))
 | _,_ => o_ret (Some (Ast.mkApps function (prefix ++ value :: suffix))) end.
Lemma quot_prefix Γ function cb instance prefix suffix old :
 TemplatePartial.template_quot_relevance cb instance (length prefix) = Some Relevant ->
 3 < length prefix ->
 TemplatePartial.p_quot_step declarations Γ function cb instance
  (prefix ++ old :: suffix) (length prefix) =
 TemplatePartial.action_bind (TemplatePartial.call_whnf Γ old)
  (quot_continue Γ function prefix suffix).
Proof.
 intros relevant enough. unfold TemplatePartial.p_quot_step.
 rewrite selected_prefix,relevant.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
 rewrite selected_firstn,selected_skipn. rewrite nth_error_app1 by lia. reflexivity.
Qed.

Lemma stopping_graph Γ subject :
 TemplatePartial.whnf_step declarations universes Γ subject = o_ret (Some subject) ->
 head_graph Γ subject subject.
Proof.
 intro stopping. assert (counted : head_work Γ subject subject 1).
 { apply weighted_head. rewrite stopping. constructor. }
 exact (execution_work_graph reference _ _ _ _ counted).
Qed.
Lemma demanded_argument_equation Γ function prefix :
 TemplateDeltaStrictFocus.argument_demanded declarations universes function prefix = true ->
 Ast.isApp function = false /\ head_graph Γ function function /\
 exists continue : list Ast.term -> Ast.term -> TemplatePartial.action Ast.term,
 forall subject suffix,
 TemplatePartial.p_application_step declarations universes Γ function (prefix ++ subject :: suffix) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) (continue suffix).
Proof.
 intro demanded. destruct function as
 [n|id|ev eargs|s|subject kind ty|na dom cod|na dom body|na value ty body|
  function args|name instance|ind instance|ind idx instance|ci pred scrutinee branches|
  projection scrutinee|definitions index|definitions index|number|number|string|universe values default ty|native_ind native_value| ];
 cbn [TemplateDeltaStrictFocus.argument_demanded] in demanded; try discriminate.
 - destruct (template_quot_registered universes name) eqn:registered; [|discriminate].
   destruct (template_lookup declarations name) as [declaration|] eqn:found; [|discriminate].
   destruct declaration as [cb|mutual]; [|discriminate].
   destruct cb.(Ast.Env.cst_body) as [value|] eqn:opaque; [discriminate|].
   destruct cb.(Ast.Env.cst_quot) as [kind|] eqn:tagged; [|discriminate].
   destruct kind; try discriminate;
   lazymatch goal with
   | demanded : context[TemplatePartial.template_quot_relevance cb instance ?matched] |- _ =>
     destruct (TemplatePartial.template_quot_relevance cb instance matched) as [relevance|] eqn:relevant;
     [|discriminate]; destruct relevance; [|discriminate]; apply Nat.eqb_eq in demanded;
     split; [reflexivity|]; split;
     [ apply stopping_graph; cbn [TemplatePartial.whnf_step]; rewrite found;
       cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]; rewrite opaque; reflexivity
     | exists (fun suffix => quot_continue Γ (Ast.tConst name instance) prefix suffix);
       intros subject suffix; unfold TemplatePartial.p_application_step;
       rewrite registered,found,tagged;
       replace matched with (length prefix) by lia;
       apply quot_prefix; [now rewrite demanded|lia] ]
   end.
 - destruct (nth_error definitions index) as [definition|] eqn:selected; [|discriminate].
   destruct (template_fix_relevance definitions index) as [relevance|] eqn:relevant; [|discriminate].
   destruct relevance; [|discriminate]. apply Nat.eqb_eq in demanded.
   split; [reflexivity|]. split; [apply stopping_graph; reflexivity|].
   exists (fun suffix => fix_continue Γ (Ast.tFix definitions index)
     (Ast.subst0 (template_recursive_subst false definitions) definition.(dbody)) prefix suffix).
   intros subject suffix. now apply fix_prefix.
Qed.
Lemma frame_child_work Γ (frame : Ast.term -> Ast.term)
 (continue : Ast.term -> TemplatePartial.action Ast.term) subject result used :
 TemplatePartial.whnf_step declarations universes Γ (frame subject) =
   TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) continue ->
 head_work Γ (frame subject) result used ->
 exists answer called, head_work Γ subject answer called /\ called < used.
Proof.
 intros equation execution.
 apply head_weighted in execution. rewrite equation in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [answer|]; cbn in execution; [|now depelim execution].
 exists answer. eexists. split; [exact H|lia].
Qed.

Lemma demanded_argument_child_work Γ function prefix suffix subject result used :
 TemplateDeltaStrictFocus.argument_demanded declarations universes function prefix = true ->
 head_work Γ (Ast.tApp function (prefix ++ subject :: suffix)) result used ->
 exists answer called, head_work Γ subject answer called /\ called < used.
Proof.
 intros demanded execution.
 destruct (demanded_argument_equation Γ function prefix demanded)
   as [atomic [fixed [continue equation]]].
 apply head_weighted in execution.
 cbn [TemplatePartial.whnf_step TemplatePartial.action_bind TemplatePartial.call_whnf
   orec_bind] in execution.
 depelim execution. destruct value as [exposed|]; cbn in execution; [|now depelim execution].
 assert (same : Some exposed = Some function).
 { eapply (@graph_functional template_split_request template_split_response reference
     (split_local (request_whnf Γ function)) (Some exposed) (Some function)).
   - exact (execution_work_graph reference _ _ _ _ H).
   - exact fixed. }
 injection same as <-.
 rewrite (TemplateDeltaFreeFusion.atom_decompose _ atomic) in execution.
 cbn in execution. rewrite equation in execution.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in execution.
 depelim execution. destruct value as [answer|]; cbn in execution; [|now depelim execution].
 exists answer. eexists. split; [exact H0|lia].
Qed.

Lemma demanded_argument_replay Γ function prefix suffix old next result work :
 TemplateDeltaStrictFocus.argument_demanded declarations universes function prefix = true ->
 (forall value called, head_work Γ old value called ->
   exists remaining, head_work Γ next value remaining /\ remaining < called) ->
 head_work Γ (Ast.tApp function (prefix ++ old :: suffix)) result work ->
 exists remaining, head_work Γ (Ast.mkApps function (prefix ++ next :: suffix)) result remaining /\ remaining < work.
Proof.
 intros demanded replace execution.
 destruct (demanded_argument_equation Γ function prefix demanded)
   as [atomic [fixed [continue equation]]].
 rewrite (selected_mkApps function prefix next suffix atomic).
 eapply argument_replay; [exact atomic|exact fixed|apply equation|apply equation|exact replace|exact execution].
Qed.

Lemma call_replay Γ old next (continue : Ast.term -> TemplatePartial.action Ast.term) result work :
 (forall value called, head_work Γ old value called ->
   exists remaining, head_work Γ next value remaining /\ remaining < called) ->
 local_work (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ old) continue) (Some result) work ->
 exists remaining, local_work (TemplatePartial.action_bind (TemplatePartial.call_whnf Γ next) continue)
   (Some result) remaining /\ remaining < work.
Proof.
 intros replace initial.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind] in initial.
 depelim initial. destruct value as [argument|]; cbn in initial; [|now depelim initial].
 destruct (replace argument called H) as [remaining [new_call smaller]].
 lazymatch type of initial with local_work _ _ ?tail_work =>
 exists (S (remaining + tail_work)) end. split; [|lia].
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
 econstructor; [exact new_call|]. exact initial.
Qed.
Lemma frame_replay Γ (frame : Ast.term -> Ast.term)
 (continue : Ast.term -> TemplatePartial.action Ast.term) old next result work :
 (forall subject, TemplatePartial.whnf_step declarations universes Γ (frame subject) =
   TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) continue) ->
 (forall value called, head_work Γ old value called ->
   exists remaining, head_work Γ next value remaining /\ remaining < called) ->
 head_work Γ (frame old) result work ->
 exists remaining, head_work Γ (frame next) result remaining /\ remaining < work.
Proof.
 intros equation replace execution. pose proof (head_weighted _ _ _ _ execution) as initial.
 rewrite equation in initial.
 destruct (call_replay Γ old next continue result work replace initial)
   as [remaining [replayed smaller]].
 exists remaining. split; [|exact smaller]. apply weighted_head. now rewrite equation.
Qed.
Lemma application_frame Γ arguments :
 exists continue : Ast.term -> TemplatePartial.action Ast.term,
 forall subject, TemplatePartial.whnf_step declarations universes Γ (Ast.tApp subject arguments) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) continue.
Proof. eexists. intro subject. reflexivity. Qed.
Lemma projection_frame Γ projection :
 exists continue : Ast.term -> TemplatePartial.action Ast.term,
 forall subject, TemplatePartial.whnf_step declarations universes Γ (Ast.tProj projection subject) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) continue.
Proof. eexists. intro subject. reflexivity. Qed.
Lemma relevant_case_frame Γ info predicate branches md id :
 template_inductive declarations info.(ci_ind) = Some (md,id) ->
 id.(Ast.Env.ind_relevance) = Relevant ->
 exists continue : Ast.term -> TemplatePartial.action Ast.term,
 forall subject, TemplatePartial.whnf_step declarations universes Γ (Ast.tCase info predicate subject branches) =
  TemplatePartial.action_bind (TemplatePartial.call_whnf Γ subject) continue.
Proof.
 intros found relevant. eexists. intro subject.
 cbn [TemplatePartial.whnf_step]. unfold TemplatePartial.p_case_step. rewrite found.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]. now rewrite relevant.
Qed.

Lemma demanded_unfold_context name instance cb body :
 template_lookup declarations name = Some (Ast.Env.ConstantDecl cb) ->
 cb.(Ast.Env.cst_body) = Some body ->
 forall inside Γ result work,
 TemplateDeltaStrictFocus.demanded declarations universes inside = true ->
 head_work Γ (fill inside (Ast.tConst name instance)) result work ->
 exists remaining, head_work Γ (plug inside (Universes.subst_instance instance body)) result remaining /\ remaining < work.
Proof.
 intros found hasbody inside. induction inside as
 [|inside ih arguments|function prefix inside ih suffix|projection inside ih|info predicate inside ih branches];
 intros Γ result work demanded execution; cbn [fill plug] in execution |- *.
 - pose proof (head_weighted _ _ _ _ execution) as initial.
   cbn [TemplatePartial.whnf_step] in initial. rewrite found in initial.
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in initial.
   rewrite hasbody in initial.
   cbn [TemplatePartial.call_whnf] in initial. depelim initial. depelim initial.
   exists called. split; [exact H|lia].
 - cbn [TemplateDeltaStrictFocus.demanded] in demanded.
   destruct (application_frame Γ arguments) as [continue equation].
   destruct (frame_replay Γ (fun subject => Ast.tApp subject arguments) continue
     (fill inside (Ast.tConst name instance)) (plug inside (Universes.subst_instance instance body))
     result work equation (fun value called => ih Γ value called demanded) execution)
     as [raw_work [raw smaller]].
   destruct (TemplateHeadStableComplete.retained_application_flatten declarations universes backend
     Γ (plug inside (Universes.subst_instance instance body)) arguments result raw_work raw)
     as [remaining [flattened bound]].
   exists remaining. split; [exact flattened|lia].
 - cbn [TemplateDeltaStrictFocus.demanded] in demanded.
   apply andb_true_iff in demanded as [selected nested].
   eapply demanded_argument_replay; [exact selected| |exact execution].
   intros value called call. exact (ih Γ value called nested call).
 - cbn [TemplateDeltaStrictFocus.demanded] in demanded.
   destruct (projection_frame Γ projection) as [continue equation].
   eapply (frame_replay Γ (fun subject => Ast.tProj projection subject) continue);
   [exact equation| |exact execution].
   intros value called call. exact (ih Γ value called demanded call).
 - cbn [TemplateDeltaStrictFocus.demanded] in demanded.
   destruct (template_inductive declarations info.(ci_ind)) as [[md id]|] eqn:metadata;
   [|discriminate]. destruct id.(Ast.Env.ind_relevance) eqn:relevant; [|discriminate].
   destruct (relevant_case_frame Γ info predicate branches md id metadata relevant)
     as [continue equation].
   eapply (frame_replay Γ (fun subject => Ast.tCase info predicate subject branches) continue);
   [exact equation| |exact execution].
   intros value called call. exact (ih Γ value called demanded call).
Qed.

Theorem unfold_decreases Γ subject unfolded result work :
 TemplateDeltaStrictFocus.unfold declarations universes subject = Some unfolded ->
 head_work Γ subject result work ->
 exists remaining, head_work Γ unfolded result remaining /\ remaining < work.
Proof.
 intros computed execution. unfold TemplateDeltaStrictFocus.unfold in computed.
 destruct (TemplateDeltaStrictFocus.focus declarations universes subject)
   as [[constant inside]|] eqn:focused; [|discriminate].
 pose proof (TemplateDeltaStrictFocus.focus_forget _ _ _ _ _ focused) as generic.
 pose proof (TemplateDeltaStrictFocus.focus_demanded _ _ _ _ _ focused) as demanded.
 pose proof (TemplateDeltaFocus.focus_is_constant declarations subject constant inside generic) as shape.
 destruct constant as
 [n|id|ev eargs|s|cast_term kind ty|na dom cod|na dom body|na value ty body|
  function args|name instance|ind instance|ind idx instance|ci pred scrutinee branches|
  projection scrutinee|definitions index|definitions index|number|number|string|universe values default ty|native_ind native_value| ];
 cbn [TemplateDeltaFocus.is_constant] in shape; try discriminate.
 cbn [TemplateDeltaHeights.unfold_head] in computed.
 destruct (template_lookup declarations name) as [declaration|] eqn:found; [|discriminate].
 destruct declaration as [cb|mutual]; [|discriminate].
 destruct cb.(Ast.Env.cst_body) as [body|] eqn:hasbody; [|discriminate].
 cbn in computed. injection computed as <-.
 rewrite <- (TemplateDeltaFocus.focus_reconstructs declarations subject (Ast.tConst name instance) inside generic)
   in execution.
 eapply demanded_unfold_context; eassumption.
Qed.
Theorem next_two_contexts_decreases Γ Δ t u next_t next_u final_t final_u work_t work_u :
 TemplateDeltaStrictNext.next_after_probe declarations universes (t,u) = Some (next_t,next_u) ->
 head_work Γ t final_t work_t -> head_work Δ u final_u work_u ->
 exists remaining_t remaining_u,
 head_work Γ next_t final_t remaining_t /\ head_work Δ next_u final_u remaining_u /\
 remaining_t + remaining_u < work_t + work_u.
Proof.
 intros computed left_run right_run.
 unfold TemplateDeltaStrictNext.next_after_probe,TemplateDeltaStrictNext.next_with in computed.
 destruct (Nat.eqb (TemplateDeltaStrictNext.priority_height declarations universes (t,u) t) 0),
          (Nat.eqb (TemplateDeltaStrictNext.priority_height declarations universes (t,u) u) 0);
 destruct (Nat.compare (TemplateDeltaStrictNext.priority_height declarations universes (t,u) t)
                       (TemplateDeltaStrictNext.priority_height declarations universes (t,u) u));
 destruct (TemplateDeltaStrictFocus.unfold declarations universes t) as [raw_t|] eqn:step_t;
 destruct (TemplateDeltaStrictFocus.unfold declarations universes u) as [raw_u|] eqn:step_u;
 cbn in computed; try discriminate; injection computed as <- <-.
 all: repeat match goal with
 | step : TemplateDeltaStrictFocus.unfold declarations universes ?source = Some ?target,
   run : head_work ?context ?source ?final ?work |- _ =>
   let remaining := fresh "remaining" in
   let replayed := fresh "replayed" in
   let smaller := fresh "smaller" in
   destruct (unfold_decreases context source target final work step run)
     as [remaining [replayed smaller]]; clear step
 end.
 all: do 2 eexists; split; [eassumption|]; split; [eassumption|lia].
Qed.
Corollary next_decreases Γ t u next_t next_u final_t final_u work_t work_u :
 TemplateDeltaStrictNext.next_after_probe declarations universes (t,u) = Some (next_t,next_u) ->
 head_work Γ t final_t work_t -> head_work Γ u final_u work_u ->
 exists remaining_t remaining_u,
 head_work Γ next_t final_t remaining_t /\ head_work Γ next_u final_u remaining_u /\
 remaining_t + remaining_u < work_t + work_u.
Proof. exact (next_two_contexts_decreases Γ Γ t u next_t next_u final_t final_u work_t work_u). Qed.
End Progress.
End TemplateDeltaStrictFocusProgress.
