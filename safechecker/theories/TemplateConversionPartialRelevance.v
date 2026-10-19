(* Distributed under the terms of the MIT license. *)
(** A comparison observes its supplied sort only through proof irrelevance.
    The proof recurses on the partial library's accessible call relation. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 PartialFixpointGraph TemplateConversionPartialGraph.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Relevance.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.
Local Abbreviation exec := (orec_returns body).

Definition template_partial_relevance_statement q : Prop :=
 match q with
 | request_compare Γ A s t u => forall result,
   graph body (request_compare Γ A s t u) result -> forall r,
   Sort.is_sprop s = Sort.is_sprop r ->
   graph body (request_compare Γ A r t u) result
 | _ => True
 end.

Lemma template_partial_relevance_accessible q :
 Acc (partial_lt body) q -> template_partial_relevance_statement q.
Proof.
 intro accessible. induction accessible as [q edges earlier].
 destruct q as [Γ t|Γ t|Γ t|Γ A s t u|Γ t u]; try exact I.
 intros result execution r same.
 apply orec_graph_returns in execution.
 change (exec
   (if template_partial_shortcut t u then o_ret (Some true) else
    if Sort.is_sprop s then o_ret (Some true) else
    TemplatePartial.p_compare_step Σ universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral Γ A s t u) result) in execution.
 apply (orec_returns_graph body (request_compare Γ A r t u)).
 change (exec
   (if template_partial_shortcut t u then o_ret (Some true) else
    if Sort.is_sprop r then o_ret (Some true) else
    TemplatePartial.p_compare_step Σ universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral Γ A r t u) result).
 destruct (template_partial_shortcut t u) eqn:shortcut; [exact execution|].
 rw -same. destruct (Sort.is_sprop s) eqn:relevant; [exact execution|].
 unfold TemplatePartial.p_compare_step in execution |- *.
 destruct (template_partial_bind_inv Σ universes _ _ _ execution)
   as [[failed ->]|[typehead [exposed rest]]].
 - apply template_partial_bind_none. exact failed.
 - eapply template_partial_bind; [exact exposed|].
   destruct typehead; try exact rest.
   apply template_partial_compare.
   assert (type_execution : graph body (request_whnf Γ A) (Some (Ast.tProd na typehead1 typehead2))).
   { apply template_partial_head_inv. exact exposed. }
   set (child := request_compare (Ast.Env.vass na typehead1 :: Γ) typehead2 s
     (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
     (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0])).
   assert (lower : partial_lt body child (request_compare Γ A s t u)).
   { unfold partial_lt, body.
     change (@orec_lt template_request template_response (TemplatePartial.step Σ universes)
       (request_compare Γ A s t u) child
       (if template_partial_shortcut t u then o_ret (Some true) else
        if Sort.is_sprop s then o_ret (Some true) else
        TemplatePartial.p_compare_step Σ universes TemplatePartial.call_whnf TemplatePartial.compare
          TemplatePartial.neutral Γ A s t u)).
     rw shortcut relevant. unfold TemplatePartial.p_compare_step.
     cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
     eapply (@rec_lt template_request template_response (TemplatePartial.step Σ universes)
       (request_compare Γ A s t u) (request_whnf Γ A) _
       (Some (Ast.tProd na typehead1 typehead2)) child).
     - exact type_execution.
     - cbn [TemplatePartial.action_bind orec_bind].
       exact (@top_lt template_request template_response (TemplatePartial.step Σ universes)
         (request_compare Γ A s t u) child o_ret). }
   apply (earlier child lower result).
   + exact (template_partial_call_inv Σ universes child result rest).
   + now rw relevant.
Qed.

Theorem template_partial_compare_relevance Γ A s r t u result :
 Sort.is_sprop s = Sort.is_sprop r ->
 graph body (request_compare Γ A s t u) result ->
 graph body (request_compare Γ A r t u) result.
Proof.
 intros same execution.
 apply (template_partial_relevance_accessible (request_compare Γ A s t u)
   (partial_lt_acc body _ (ex_intro _ result execution)) result execution r same).
Qed.

Corollary template_partial_compare_relevance_equiv Γ A s r t u :
 Sort.is_sprop s = Sort.is_sprop r ->
 isconv_template_partial Σ universes Γ A s t u ≈ isconv_template_partial Σ universes Γ A r t u.
Proof.
 intro same. split.
 - split.
   + intros [result execution]. exists result.
     exact (template_partial_compare_relevance Γ A s r t u result same execution).
   + intros [result execution]. exists result.
     apply (template_partial_compare_relevance Γ A r s t u result); [symmetry; exact same|exact execution].
 - intros left right.
   eapply (graph_functional body (request_compare Γ A r t u)).
   + apply (template_partial_compare_relevance Γ A s r t u _ same).
     exact (template_partial_run_graph Σ universes _ left).
   + exact (template_partial_run_graph Σ universes _ right).
Qed.
End Relevance.
