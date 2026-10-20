(* Distributed under the terms of the MIT license. *)
(** Type reading for the two-context checker. Each local reader keeps its
    own inferred type, including when application spines are flattened. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 PartialFixpointGraph TemplateConversionTwoContexts TemplateConversionTwoContextsGraph.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.

Section Inference.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step Σ universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).
Local Abbreviation apply_type := (TemplatePartial.p_apply_type TemplatePartial.call_whnf).

Lemma template_split_apply_type_nil Γ A : exec (apply_type Γ A []) (Some A).
Proof. constructor. Qed.

Lemma template_split_apply_type_cons Γ A na dom cod arg args (result : option T.term) :
 graph body (split_local (request_whnf Γ A)) (Some (T.tProd na dom cod)) ->
 exec (apply_type Γ (T.subst0 [arg] cod) args) result ->
 exec (apply_type Γ A (arg :: args)) result.
Proof.
 intros exposed rest. cbn [TemplatePartial.p_apply_type].
 eapply template_split_import_action_bind; [apply template_split_import_head; exact exposed|exact rest].
Qed.

Lemma template_split_apply_type_append Γ A args rest U V :
 exec (apply_type Γ A args) (Some U) ->
 exec (apply_type Γ U rest) (Some V) ->
 exec (apply_type Γ A (args ++ rest)) (Some V).
Proof.
 induction args as [|arg args ih] in A, U |- *; intros prefix suffix.
 - apply (orec_returns_ret_inv body) in prefix. injection prefix as ->. exact suffix.
 - cbn [TemplatePartial.p_apply_type] in prefix |- *.
   destruct (template_split_import_action_bind_inv Σ universes _ _ _ prefix)
     as [[failed impossible]|[head [exposed tail]]]; [discriminate impossible|].
   destruct head; try (apply (orec_returns_ret_inv body) in tail; discriminate tail).
   eapply template_split_import_action_bind; [exact exposed|].
   eapply ih; eassumption.
Qed.

Lemma template_split_apply_type_append_inv Γ A args rest V :
 exec (apply_type Γ A (args ++ rest)) (Some V) ->
 exists U, exec (apply_type Γ A args) (Some U) /\ exec (apply_type Γ U rest) (Some V).
Proof.
 induction args as [|arg args ih] in A |- *; intro execution.
 - exists A. split; [constructor|exact execution].
 - cbn [TemplatePartial.p_apply_type] in execution.
   destruct (template_split_import_action_bind_inv Σ universes _ _ _ execution)
     as [[failed impossible]|[head [exposed tail]]]; [discriminate impossible|].
   destruct head; try (apply (orec_returns_ret_inv body) in tail; discriminate tail).
   destruct (ih _ tail) as [U [first last]]. exists U. split; [|exact last].
   cbn [TemplatePartial.p_apply_type]. eapply template_split_import_action_bind; eassumption.
Qed.

Lemma template_split_infer_application Γ f args A (result : option T.term) :
 graph body (split_local (request_infer Γ f)) (Some A) ->
 exec (apply_type Γ A args) result ->
 graph body (split_local (request_infer Γ (T.tApp f args))) result.
Proof.
 intros inferred applied.
 apply (orec_returns_graph body (split_local (request_infer Γ (T.tApp f args)))).
 change (exec (TemplatePartial.p_infer_step Σ TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (T.tApp f args)) result).
 cbn [TemplatePartial.p_infer_step].
 eapply template_split_import_action_bind; [apply template_split_import_infer; exact inferred|exact applied].
Qed.

Lemma template_split_infer_application_inv Γ f args T :
 graph body (split_local (request_infer Γ (Ast.tApp f args))) (Some T) ->
 exists A, graph body (split_local (request_infer Γ f)) (Some A) /\ exec (apply_type Γ A args) (Some T).
Proof.
 intro execution. apply orec_graph_returns in execution.
 change (exec (TemplatePartial.p_infer_step Σ TemplatePartial.call_whnf TemplatePartial.sort_of
   TemplatePartial.infer Γ (Ast.tApp f args)) (Some T)) in execution.
 cbn [TemplatePartial.p_infer_step] in execution.
 destruct (template_split_import_action_bind_inv Σ universes _ _ _ execution)
   as [[failed impossible]|[A [inferred rest]]]; [discriminate impossible|].
 exists A. split; [|exact rest].
 exact (template_split_import_call_inv Σ universes (request_infer Γ f) _ inferred).
Qed.

(** The input may already be an application. In that case its stored spine
    is extended, while the reader reuses the inferred incoming head type. *)
Lemma template_split_infer_mkApp Γ f arg A na dom cod :
 graph body (split_local (request_infer Γ f)) (Some A) ->
 graph body (split_local (request_whnf Γ A)) (Some (T.tProd na dom cod)) ->
 graph body (split_local (request_infer Γ (T.mkApps f [arg]))) (Some (T.subst0 [arg] cod)).
Proof.
 intros inferred exposed.
 assert (last : exec (apply_type Γ A [arg]) (Some (T.subst0 [arg] cod))).
 { apply template_split_apply_type_cons with (na := na) (dom := dom) (cod := cod); [exact exposed|constructor]. }
 destruct f; try solve [eapply template_split_infer_application; eassumption].
 destruct (template_split_infer_application_inv _ _ _ _ inferred) as [initial [head prefix]].
 eapply template_split_infer_application; [exact head|].
 eapply template_split_apply_type_append; [exact prefix|exact last].
Qed.

(** Flattening a pending spine preserves its principal intermediate type. *)
Lemma template_split_infer_mkApps Γ f args A R :
 graph body (split_local (request_infer Γ f)) (Some A) ->
 exec (apply_type Γ A args) (Some R) ->
 graph body (split_local (request_infer Γ (T.mkApps f args))) (Some R).
Proof.
 intros inferred applied. destruct args as [|arg args].
 - apply (orec_returns_ret_inv body) in applied. injection applied as <-.
   now rw AstUtils.mkApps_nil.
 - destruct f; try solve [eapply template_split_infer_application; eassumption].
   destruct (template_split_infer_application_inv _ _ _ _ inferred)
     as [initial [head prefix]].
   eapply template_split_infer_application; [exact head|].
   eapply template_split_apply_type_append; [exact prefix|exact applied].
Qed.
End Inference.
