(* Distributed under the terms of the MIT license. *)
(** Acceptance transports backwards through selected symbolic reduction chains.
    Guards are required along the chain; typing of symbolic terms is not.
    This discharges the reduction part of completeness, leaving abstraction,
    container opening and the guard invariant as separate obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce TemplateNestedPositivity TemplateNestedPositivityReduction
 TemplateNestedPositivityStructuralSimulation TemplateNestedPositivityOrdinaryCompleteness
 TemplateDirectPositivity PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Section Raw.
Context (declarations:Ast.Env.global_declarations)(kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_template_body declarations kn instance arities.
Lemma nested_container_step_complete heads bound depth head u t next
 (reduced:nested_inspection_reduct declarations kn heads t=Some next)
 (accepted:graph worker(nt_constructor heads bound depth head u true next) true) :
 graph worker(nt_constructor heads bound depth head u true t) true.
Proof.
 pose proof(nested_template_reduct_selected _ _ _ (nested_inspection_reduct_selected _ _ _ _ _ reduced)) as selected.
 unfold graph. apply orec_returns_graph.
 change(orec_returns worker(nested_template_constructor_body declarations kn heads bound depth head u true t) true).
 unfold nested_template_constructor_body.
 assert(fallback:orec_returns worker
  (let '(h,args):=AstUtils.decompose_app t in
   if match h with Ast.tInd i v=>eqb i head && eqb v u && forallb(nested_template_absent kn depth) args
      | _=>false end then o_ret true else
   match nested_inspection_reduct declarations kn heads t with
   | Some next=>nested_template_call(nt_constructor heads bound depth head u true next) o_ret
   | None=>o_ret false end) true).
 { destruct(AstUtils.decompose_app t) as [h args] eqn:shape.
   destruct h; try(rw reduced;eapply returns_call;[exact accepted|constructor]).
   rw(nested_inductive_reduct_none _ _ _ _ _ shape) in selected. discriminate. }
 destruct t; try exact fallback.
 cbn[direct_positivity_reduct] in selected. discriminate.
Qed.
End Raw.

Section Symbolic.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(instance:Instance.t)(arities:list nat).
Let worker:=nested_template_body declarations kn instance arities.

Theorem nested_symbolic_argument_reduction_complete heads bound depth Γ t u
 (reduced:positivity_reduction Σ Γ t u) :
 (forall middle next, positivity_reduction Σ Γ t middle -> positivity_step Σ Γ middle next ->
   positivity_reduction Σ Γ next u -> nested_template_reduction_guard declarations(trans middle)=true) ->
 (forall middle next, positivity_reduction Σ Γ t middle -> positivity_step Σ Γ middle next ->
   positivity_reduction Σ Γ next u -> (nested_elimination_head(trans middle) && nested_opened kn heads)=false) ->
 graph worker(nt_argument heads bound depth (trans u)) true ->
 graph worker(nt_argument heads bound depth (trans t)) true.
Proof.
 induction reduced as [t|t middle u step rest ih]; intros guards ungated accepted; [exact accepted|].
 destruct(PCUICPositivityReduce.positivity_drop step) eqn:drop.
 { rw -(positivity_drop_erasure _ _ _ _ step drop).
   apply ih; [| |exact accepted]; intros x y prefix next suffix.
   + eapply guards; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
   + eapply ungated; [econstructor; [exact step|exact prefix]|exact next|exact suffix]. }
 eapply nested_argument_step_complete.
 - unfold nested_inspection_reduct. rw (ungated _ _ ltac:(constructor) step rest).
   eapply (nested_guarded_structural_step_trans wfΣ translated _ _ _ step drop).
   eapply guards; [constructor|exact step|exact rest].
 - apply ih; [| |exact accepted]; intros x y prefix next suffix.
   + eapply guards; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
   + eapply ungated; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
Qed.

Theorem nested_symbolic_container_reduction_complete heads bound depth head inst Γ t u
 (reduced:positivity_reduction Σ Γ t u) :
 (forall middle next, positivity_reduction Σ Γ t middle -> positivity_step Σ Γ middle next ->
   positivity_reduction Σ Γ next u -> nested_template_reduction_guard declarations(trans middle)=true) ->
 (forall middle next, positivity_reduction Σ Γ t middle -> positivity_step Σ Γ middle next ->
   positivity_reduction Σ Γ next u -> (nested_elimination_head(trans middle) && nested_opened kn heads)=false) ->
 graph worker(nt_constructor heads bound depth head inst true (trans u)) true ->
 graph worker(nt_constructor heads bound depth head inst true (trans t)) true.
Proof.
 induction reduced as [t|t middle u step rest ih]; intros guards ungated accepted; [exact accepted|].
 destruct(PCUICPositivityReduce.positivity_drop step) eqn:drop.
 { rw -(positivity_drop_erasure _ _ _ _ step drop).
   apply ih; [| |exact accepted]; intros x y prefix next suffix.
   + eapply guards; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
   + eapply ungated; [econstructor; [exact step|exact prefix]|exact next|exact suffix]. }
 eapply nested_container_step_complete.
 - unfold nested_inspection_reduct. rw (ungated _ _ ltac:(constructor) step rest).
   eapply (nested_guarded_structural_step_trans wfΣ translated _ _ _ step drop).
   eapply guards; [constructor|exact step|exact rest].
 - apply ih; [| |exact accepted]; intros x y prefix next suffix.
   + eapply guards; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
   + eapply ungated; [econstructor; [exact step|exact prefix]|exact next|exact suffix].
Qed.
End Symbolic.
