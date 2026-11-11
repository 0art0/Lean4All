(* Distributed under the terms of the MIT license. *)
(** Finite paired-loop execution certificates; leaf evaluation is supplied by callers. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionDeltaFree TemplateConversionTestFixtures
 TemplateConversionLazyHead TemplateConversionLazyHeadGraph TemplateConversionLazyDelta
 TemplateConversionLazyDeltaBackend TemplateConversionDeltaFocusStrictNext.
From Partial Require Import Util Partial PFix.
Import ListNotations.

Ltac paired_loop_probe leaf :=
 first [apply hasdef_ret
 | test_lazy_delta_step ltac:(paired_loop_probe leaf)
 | progress unfold TemplateLazyHead.arguments_only, TemplateLazyHead.probe_reference,
     TemplateLazyHead.probe_head, TemplateLazyHead.probe_argument; paired_loop_probe leaf
 | lazymatch goal with
   | |- (if ?decision then ?yes else ?no) ↦ ?answer =>
     let chosen := eval vm_compute in decision in
     change ((if chosen then yes else no) ↦ answer); cbn; paired_loop_probe leaf
   | |- TemplateLazyDeltaBackend.head_state ?ds ?ctx ?f ?g ↦ ?answer =>
     let state := eval vm_compute in (TemplateLazyDeltaBackend.head_relevance ds f) in
     change ((match state with Some Irrelevant => p_ret None | _ => p_ret (Some ctx) end) ↦ answer);
     apply hasdef_ret
   end
 | leaf
 | eapply hasdef_bind; [paired_loop_probe leaf|cbn; paired_loop_probe leaf]].

Ltac paired_loop_exposure declarations universes backend Γ subject finish :=
 let body := constr:(@TemplateDeltaFree.step declarations universes backend) in
 let query := constr:(request_whnf Γ subject) in
 let certificate := partial_graph_certificate template_request template_response body query (body query) in
 lazymatch certificate with
 | @existT _ _ (Some ?answer) ?proof =>
   let computed := constr:(ltac:(
    unfold TemplateDeltaFree.expose, TemplateDeltaFree.run;
    apply (proj1 (@computational_pfix_graph_iff _ _ body query (Some answer)));
    exact proof) : @TemplateDeltaFree.expose declarations universes backend Γ subject ↦ Some answer) in
   finish answer computed
 end.

Ltac paired_loop_graph leaf :=
 lazymatch goal with
 | |- @graph _ _ (@TemplateLazyHead.step ?declarations ?universes ?backend ?argument)
      (?Γ,(?t,?u)) ?answer =>
 paired_loop_exposure declarations universes backend Γ t ltac:(fun left_head left_run =>
 paired_loop_exposure declarations universes backend Γ u ltac:(fun right_head right_run =>
  let shortcut := eval vm_compute in (template_partial_shortcut left_head right_head) in
  lazymatch shortcut with
  | true => eapply TemplateLazyHeadGraph.step_shortcut;
      [exact left_run|exact right_run|vm_compute; reflexivity]
  | false =>
    let certificate := constr:(ltac:(eexists; paired_loop_probe leaf) :
      {accepted : option bool & TemplateLazyHead.arguments_only declarations universes argument Γ left_head right_head ↦ accepted}) in
    let accepted_answer := eval vm_compute in (projT1 certificate) in
    let compared := constr:(projT2 certificate) in
    eapply TemplateLazyHeadGraph.step_enter with (l:=left_head) (r:=right_head) (accepted:=accepted_answer);
      [exact left_run|exact right_run|vm_compute; reflexivity|exact compared|];
    lazymatch accepted_answer with
    | Some true => reflexivity
    | _ =>
      let computed_next := eval vm_compute in (TemplateDeltaStrictNext.next_after_probe declarations universes (left_head,right_head)) in
      change (match computed_next with
       | Some next => graph (@TemplateLazyHead.step declarations universes backend argument) (Γ,next) answer
       | None => answer = None end);
      lazymatch computed_next with Some _ => cbn beta iota zeta; paired_loop_graph leaf | None => reflexivity end
    end
  end))
 end.
Ltac paired_loop_exec leaf :=
 unfold TemplateLazyHead.run;
 lazymatch goal with
 | |- @computational_pfix ?Q ?R ?body ?q ↦ ?answer =>
   apply (proj1 (@computational_pfix_graph_iff Q R body q answer))
 end; paired_loop_graph leaf.
