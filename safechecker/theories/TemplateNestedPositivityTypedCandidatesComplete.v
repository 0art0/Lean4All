(* Distributed under the terms of the MIT license. *)
(** Coverage of every typed abstraction by a completed candidate enumeration.
    Proof classification is respected even on rejection and fallback paths. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectPositivity TemplateNestedPositivityTypedUniform
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedCandidates TemplateNestedPositivityAbstractionCandidates
 PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Coverage.
Context(declarations:Ast.Env.global_declarations)(run:forall q,partial(template_split_response q))
 (owner marker:inductive)(u:Instance.t)(nrec:nat).
Let worker:=nested_typed_candidate_body declarations run owner marker u nrec.
Lemma nested_typed_candidate_execution_classified Γ parameters t results s
 (classified:nested_source_sort_with run Γ t ↦ Some s)
 (execution:graph worker(Γ,(parameters,t))results):
 orec_returns worker
   (match s with
    |sSProp=>o_ret(if template_no_ind_occ owner.(inductive_mind)t then [t]else [])
    |_=>orec_bind(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)
      (fun choices=>o_ret((if template_no_ind_occ owner.(inductive_mind)t then [t]else [])++choices))
    end)results.
Proof.
 apply orec_graph_returns in execution.
 cbn[worker nested_typed_candidate_body]in execution.
 apply orec_returns_bind_inv in execution as [observed [read returned]].
 apply nested_candidate_lift_inv in read.
 pose proof(nested_partial_result_unique _ _ _ read classified)as same. subst observed.
 destruct s;exact returned.
Qed.
Lemma nested_typed_candidate_execution_parts Γ parameters t results s
 (classified:nested_source_sort_with run Γ t ↦ Some s)(nonproof:s<>sSProp)
 (execution:graph worker(Γ,(parameters,t))results):exists choices,
 orec_returns worker(nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t)choices /\
 results=(if template_no_ind_occ owner.(inductive_mind)t then [t]else [])++choices.
Proof.
 pose proof(nested_typed_candidate_execution_classified _ _ _ _ _ classified execution)as checked.
 destruct s;[contradiction| |].
 all: apply orec_returns_bind_inv in checked as [choices [children returned]];
 apply orec_returns_ret_inv in returned;exists choices;split;[exact children|symmetry;exact returned].
Qed.
Lemma nested_typed_candidate_inductive_children Γ parameters t ind v args
 (shape:AstUtils.decompose_app t=(Ast.tInd ind v,args)) :
 nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t =
 (if eqb ind.(inductive_mind)owner.(inductive_mind) then
    if eqb ind owner && eqb v u && forallb(template_no_ind_occ owner.(inductive_mind))args then
      orec_bind(o_lift(nested_typed_uniform_with run Γ(firstn nrec args)parameters))
        (fun uniform=>o_ret(match uniform with Some true=>[Ast.mkApps(Ast.tInd marker u)(skipn nrec args)]|_=>[]end))
    else o_ret []
  else orec_bind(nested_typed_candidate_arguments Γ parameters args)(fun results=>o_ret(map(Ast.mkApps(Ast.tInd ind v))results))).
Proof.
 unfold nested_typed_candidate_children. destruct t; cbn[AstUtils.decompose_app]in shape; try discriminate;
 inversion shape; subst; reflexivity.
Qed.
Lemma nested_typed_candidate_reduction_children Γ parameters t next
 (step:direct_positivity_reduct declarations t=Some next) :
 nested_typed_candidate_children declarations run owner marker u nrec Γ parameters t =
 nested_typed_candidate_call Γ parameters next o_ret.
Proof.
 unfold nested_typed_candidate_children. destruct t; try discriminate step;
 cbn[AstUtils.decompose_app]; try now rw step.
 destruct t.
 all: try (now rw step).
 all: discriminate step.
Qed.
Theorem nested_typed_abstraction_candidates_complete : forall Γ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec Γ parameters source output ->
 forall results,graph worker(Γ,(parameters,source))results -> In output results.
Proof.
 fix complete 5. intros Γ parameters source output abstraction results execution.
 destruct abstraction as [Γ parameters source s classified absent|
   Γ parameters source args s classified nonproof shape uniform absent|
   Γ parameters source ind v args outputs s classified nonproof shape foreign fields|
   Γ parameters na A B A' B' s classified nonproof domain body|
   Γ parameters na A B A' B' s classified nonproof domain body|
   Γ parameters source next output s classified nonproof step rest].
 all: try (destruct(nested_typed_candidate_execution_parts _ _ _ _ _ classified nonproof execution)
     as [choices [checked same]]; subst results).
 - pose proof (nested_typed_candidate_execution_classified _ _ _ _ _ classified execution) as checked.
   destruct s; cbn in checked.
   + rw absent in checked. apply orec_returns_ret_inv in checked. subst results. now left.
   + apply orec_returns_bind_inv in checked as [choices [children returned]].
     apply orec_returns_ret_inv in returned. subst results. apply in_or_app. left. rw absent. now left.
   + apply orec_returns_bind_inv in checked as [choices [children returned]].
     apply orec_returns_ret_inv in returned. subst results. apply in_or_app. left. rw absent. now left.
 - apply in_or_app. right.
   rw(nested_typed_candidate_inductive_children _ _ _ _ _ _ shape)
     !eqb_refl absent in checked.
   apply orec_returns_bind_inv in checked as [accepted [uniform_exec returned]].
   apply nested_candidate_lift_inv in uniform_exec.
   assert(accepted=Some true).
   { exact(nested_partial_result_unique _ _ _ uniform_exec uniform). }
   subst accepted. apply orec_returns_ret_inv in returned. subst choices. now left.
 - apply in_or_app. right.
   rw(nested_typed_candidate_inductive_children _ _ _ _ _ _ shape)in checked.
   destruct(eqb_spec ind.(inductive_mind)owner.(inductive_mind)); [contradiction|].
   apply orec_returns_bind_inv in checked as [candidates [arguments returned]].
   apply orec_returns_ret_inv in returned. subst choices. apply in_map.
   clear shape foreign execution classified nonproof. revert args outputs fields candidates arguments.
   fix traverse 3. intros args outputs fields candidates arguments.
   destruct fields as [|arg output args outputs head tail].
   + cbn[nested_typed_candidate_arguments]in arguments. apply orec_returns_ret_inv in arguments. subst candidates. now left.
   + cbn[nested_typed_candidate_arguments]in arguments.
     apply orec_returns_call_inv in arguments as [first [first_exec continuation]].
     apply orec_returns_bind_inv in continuation as [rest [rest_exec returned]].
     apply orec_returns_ret_inv in returned. subst candidates.
     apply nested_candidate_pairs_member. exists output,outputs. split.
     * exact(complete _ _ _ _ head _ first_exec).
     * split; [exact(traverse _ _ tail _ rest_exec)|reflexivity].
 - apply in_or_app. right. cbn[nested_typed_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ _ domain _ first).
   + split; [exact(complete _ _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right. cbn[nested_typed_candidate_children]in checked.
   apply orec_returns_call_inv in checked as [left [first continuation]].
   apply orec_returns_call_inv in continuation as [right [second returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   apply nested_candidate_pairs_member. exists A',B'. split.
   + exact(complete _ _ _ _ domain _ first).
   + split; [exact(complete _ _ _ _ body _ second)|reflexivity].
 - apply in_or_app. right.
   rw(nested_typed_candidate_reduction_children _ _ _ _ step)in checked.
   apply orec_returns_call_inv in checked as [outputs [next_exec returned]].
   apply orec_returns_ret_inv in returned. subst choices.
   exact(complete _ _ _ _ rest _ next_exec).
Qed.
End Coverage.
