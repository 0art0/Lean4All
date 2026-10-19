(* Distributed under the terms of the MIT license. *)
(** Local termination steps for the direct partial checker. Each premise
    describes a recursive call, with no common execution budget. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateSyntaxEquality
 PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialReduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Progress.
Context (Σ : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step Σ universes.

Lemma template_partial_compare_shortcut Γ A s t u :
 template_partial_shortcut t u = true ->
 graph body (request_compare Γ A s t u) (Some true).
Proof.
 intro same. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw same. exact (@ret_graph _ _ _ (request_compare Γ A s t u) (Some true)).
Qed.

Lemma template_partial_compare_refl Γ A s t :
 graph body (request_compare Γ A s t t) (Some true).
Proof.
 apply template_partial_compare_shortcut.
 assert (same : eqb_template_term t t = true).
 { destruct (eqb_template_term_spec t t); congruence. }
 destruct t; cbn [template_partial_shortcut]; try rw same; reflexivity.
Qed.

Lemma template_partial_compare_irrelevant Γ A s t u :
 Sort.is_sprop s = true ->
 graph body (request_compare Γ A s t u) (Some true).
Proof.
 intro irrelevant. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw irrelevant. destruct (template_partial_shortcut t u);
   exact (@ret_graph _ _ _ (request_compare Γ A s t u) (Some true)).
Qed.

(** Eta recurses on the original subjects, under a new binder. In
    particular, no normalization of either subject is a premise here. *)
Lemma template_partial_compare_function Γ A s t u na dom cod answer :
 template_partial_shortcut t u = false ->
 Sort.is_sprop s = false ->
 graph body (request_whnf Γ A) (Some (Ast.tProd na dom cod)) ->
 graph body (request_compare (Ast.Env.vass na dom :: Γ) cod s
   (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0])) answer ->
 graph body (request_compare Γ A s t u) answer.
Proof.
 intros syntax relevant typehead child.
 unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.syntax orec_bind].
 rw syntax relevant. unfold TemplatePartial.p_compare_step.
 cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
 eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes) (request_compare Γ A s t u) (request_whnf Γ A) _ (Some (Ast.tProd na dom cod))).
 - exact typehead.
 - cbn [TemplatePartial.action_bind orec_bind].
   eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes) (request_compare Γ A s t u)
     (request_compare (Ast.Env.vass na dom :: Γ) cod s
       (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
       (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0])) _ answer).
   + exact child.
   + exact (@ret_graph _ _ _ (request_compare Γ A s t u) answer).
Qed.
Lemma template_partial_sort_progress Γ A T s :
 graph body (request_infer Γ A) (Some T) ->
 graph body (request_whnf Γ T) (Some (Ast.tSort s)) ->
 graph body (request_sort Γ A) (Some s).
Proof.
 intros inferred reduced. unfold graph, body.
 cbn [TemplatePartial.step TemplatePartial.action_bind TemplatePartial.infer orec_bind].
 eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes)
   (request_sort Γ A) (request_infer Γ A) _ (Some T)).
 - exact inferred.
 - cbn [TemplatePartial.action_bind TemplatePartial.call_whnf orec_bind].
   eapply (@rec_graph template_request template_response (TemplatePartial.step Σ universes)
     (request_sort Γ A) (request_whnf Γ T) _ (Some (Ast.tSort s))).
   + exact reduced.
   + exact (@ret_graph _ _ _ (request_sort Γ A) (Some s)).
Qed.
Lemma template_partial_compare_products Γ na A B nb A' B' (result : option bool) :
 template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb A' B') = false ->
 orec_returns body
   (if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplatePartial.action_and
       (TemplatePartial.p_compare_types TemplatePartial.compare Γ A A')
       (fun _ => TemplatePartial.p_compare_types TemplatePartial.compare (Ast.Env.vass na A :: Γ) B B')
    else o_ret (Some false)) result ->
 graph body (request_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb A' B')) result.
Proof.
 intros shortcut continued.
 apply (orec_returns_graph body (request_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb A' B'))).
 change (orec_returns body
   (if template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb A' B') then o_ret (Some true)
    else TemplatePartial.p_compare_step Σ universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
      (Ast.tProd na A B) (Ast.tProd nb A' B')) result).
 rw shortcut.
 unfold TemplatePartial.p_compare_step.
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 eapply template_partial_bind; [apply template_partial_head, template_partial_whnf_leaf; exact I|].
 exact continued.
Qed.
End Progress.
