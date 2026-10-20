(* Distributed under the terms of the MIT license. *)
(** Execution rules for comparisons that retain each operand's context. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateSyntaxEquality PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_and_true first next result :
 exec first (Some true) -> exec (next tt) result ->
 exec (TemplateSplit.and_then first next) result.
Proof. intros accepted rest. unfold TemplateSplit.and_then. eapply template_split_bind; eassumption. Qed.

Lemma template_split_and_false first next :
 exec first (Some false) -> exec (TemplateSplit.and_then first next) (Some false).
Proof.
 intro rejected. unfold TemplateSplit.and_then.
 eapply template_split_bind; [exact rejected|constructor].
Qed.

(** The imported local evaluator still exposes its calls as effects. In
    particular, its singleton comparisons use diagonal two-context requests. *)
Lemma template_split_import_bind {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) x result :
 exec (template_split_import tree) x -> exec (template_split_import (k x)) result ->
 exec (template_split_import (orec_bind tree k)) result.
Proof.
 induction tree as [a|P next ih|q next ih] in x |- *.
 - cbn [template_split_import orec_bind]. intros first last.
   apply orec_returns_ret_inv in first. now subst x.
 - cbn [template_split_import orec_bind]. intros first last.
   depelim first. econstructor. eapply ih; eassumption.
 - destruct q; cbn [template_split_import orec_bind]; intros first last.
   all: destruct (orec_returns_call_inv body _ _ _ first) as [value [called continued]].
   all: econstructor; [exact called|]; eapply ih; eassumption.
Qed.

Lemma template_split_import_bind_inv {X Y} (tree : orec template_request template_response X)
 (k : X -> orec template_request template_response Y) result :
 exec (template_split_import (orec_bind tree k)) result ->
 exists x, exec (template_split_import tree) x /\
   exec (template_split_import (k x)) result.
Proof.
 induction tree as [a|P next ih|q next ih].
 - cbn [template_split_import orec_bind]. intro last.
   exists a. split; [constructor|exact last].
 - cbn [template_split_import orec_bind]. intro execution. depelim execution.
   destruct (ih h execution) as [x [first last]].
   exists x. split; [econstructor; exact first|exact last].
 - destruct q; cbn [template_split_import orec_bind]; intro execution;
     depelim execution.
   all: destruct (ih value execution) as [x [first last]];
     exists x; split; [econstructor; eassumption|exact last].
Qed.

Lemma template_split_import_action_bind {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) x result :
 exec (template_split_import tree) (Some x) ->
 exec (template_split_import (k x)) result ->
 exec (template_split_import (TemplatePartial.action_bind tree k)) result.
Proof. intros first last. eapply template_split_import_bind; eassumption. Qed.

Lemma template_split_import_action_bind_inv {X Y} (tree : TemplatePartial.action X)
 (k : X -> TemplatePartial.action Y) result :
 exec (template_split_import (TemplatePartial.action_bind tree k)) result ->
 (exec (template_split_import tree) None /\ result = None) \/
 exists x, exec (template_split_import tree) (Some x) /\
   exec (template_split_import (k x)) result.
Proof.
 intro execution.
 destruct (template_split_import_bind_inv tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (orec_returns_ret_inv body None result last).
Qed.

Lemma template_split_import_call_inv q result :
 exec (template_split_import (o_rec q o_ret)) result ->
 graph body (split_local q) result.
Proof.
 destruct q; cbn [template_split_import]; intro execution;
 destruct (orec_returns_call_inv body _ _ _ execution) as [value [called returned]];
 apply (orec_returns_ret_inv body) in returned; subst result.
 - exact called.
 - exact called.
 - exact called.
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   exact (orec_graph_returns body _ _ _ called).
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   exact (orec_graph_returns body _ _ _ called).
Qed.

Lemma template_split_import_head Γ t result :
 graph body (split_local (request_whnf Γ t)) result ->
 exec (template_split_import (TemplatePartial.call_whnf Γ t)) result.
Proof. apply template_split_call. Qed.

Lemma template_split_import_infer Γ t result :
 graph body (split_local (request_infer Γ t)) result ->
 exec (template_split_import (TemplatePartial.infer Γ t)) result.
Proof. apply template_split_call. Qed.

Lemma template_split_import_sort Γ t result :
 graph body (split_local (request_sort Γ t)) result ->
 exec (template_split_import (TemplatePartial.sort_of Γ t)) result.
Proof. apply template_split_call. Qed.

Lemma template_split_import_compare Γ A s t u result :
 graph body (split_compare Γ A s Γ A s t u) result ->
 exec (template_split_import (TemplatePartial.compare Γ A s t u)) result.
Proof. apply template_split_call. Qed.

Lemma template_split_whnf_step Γ t result :
 exec (template_split_import (TemplatePartial.whnf_step declarations universes Γ t)) result ->
 graph body (split_local (request_whnf Γ t)) result.
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ t))). Qed.

Lemma template_split_local_compare Γ A s t u result :
 graph body (split_local (request_compare Γ A s t u)) result <->
 graph body (split_compare Γ A s Γ A s t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_compare Γ A s Γ A s t u)).
   exact (orec_graph_returns body _ _ _ ready).
 - apply (orec_returns_graph body (split_local (request_compare Γ A s t u))).
   exact (orec_graph_returns body _ _ _ ready).
Qed.

Lemma template_split_local_neutral Γ t u result :
 graph body (split_local (request_neutral Γ t u)) result <->
 graph body (split_neutral Γ Γ t u) result.
Proof.
 split; intro ready.
 - apply (orec_returns_graph body (split_neutral Γ Γ t u)).
   exact (orec_graph_returns body _ _ _ ready).
 - apply (orec_returns_graph body (split_local (request_neutral Γ t u))).
   exact (orec_graph_returns body _ _ _ ready).
Qed.

Lemma template_split_whnf_sort Γ s :
 graph body (split_local (request_whnf Γ (Ast.tSort s))) (Some (Ast.tSort s)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tSort s)))). constructor. Qed.

Lemma template_split_whnf_product Γ na A B :
 graph body (split_local (request_whnf Γ (Ast.tProd na A B))) (Some (Ast.tProd na A B)).
Proof. apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tProd na A B)))). constructor. Qed.

Lemma template_split_list_accepts {X} (check : X -> X -> TemplateSplit.action bool) xs ys :
 Forall2 (fun x y => exec (check x y) (Some true)) xs ys ->
 exec (TemplateSplit.compare_list check xs ys) (Some true).
Proof.
 intro comparisons. induction comparisons; cbn [TemplateSplit.compare_list].
 - constructor.
 - apply template_split_and_true; assumption.
Qed.

Lemma template_split_telescope_assum Γ Δ values values' d e tel tel' x xs y ys answer result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = None) (right : e.(TemplateBasicAst.decl_body) = None)
 (argument : graph body (split_compare Γ (Ast.subst0 values d.(TemplateBasicAst.decl_type))
   (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance))
   Δ (Ast.subst0 values' e.(TemplateBasicAst.decl_type))
   (template_relevance_sort e.(TemplateBasicAst.decl_name).(binder_relevance)) x y) (Some answer))
 (rest : exec (if answer then TemplateSplit.telescope Γ Δ (x::values) (y::values') tel tel' xs ys
   else TemplateSplit.pure (Some false)) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') (x::xs) (y::ys)) result.
Proof.
 cbn [TemplateSplit.telescope]. rw relevance left right.
 unfold TemplateSplit.and_then. eapply template_split_bind;
   [apply template_split_compare; exact argument|exact rest].
Qed.

Lemma template_split_telescope_def Γ Δ values values' d e tel tel' xs ys b b' result
 (relevance : eqb d.(TemplateBasicAst.decl_name).(binder_relevance)
   e.(TemplateBasicAst.decl_name).(binder_relevance) = true)
 (left : d.(TemplateBasicAst.decl_body) = Some b) (right : e.(TemplateBasicAst.decl_body) = Some b')
 (rest : exec (TemplateSplit.telescope Γ Δ (Ast.subst0 values b :: values)
   (Ast.subst0 values' b' :: values') tel tel' xs ys) result) :
 exec (TemplateSplit.telescope Γ Δ values values' (d::tel) (e::tel') xs ys) result.
Proof. cbn [TemplateSplit.telescope]. rw relevance left right. exact rest. Qed.

(** Function eta uses the two exposed products and two extended contexts.
    Neither operand is normalized or retyped in the other context. *)
Lemma template_split_function_eta Γ Δ A B s r t u f g na dom cod nb dom' cod' result
 (shortcut : template_partial_shortcut t u = false)
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left : graph body (split_local (request_whnf Γ A)) (Some (Ast.tProd na dom cod)))
 (right : graph body (split_local (request_whnf Δ B)) (Some (Ast.tProd nb dom' cod')))
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (left_term : graph body (split_local (request_whnf Γ t)) (Some f))
 (right_term : graph body (split_local (request_whnf Δ u)) (Some g))
 (continued : graph body (split_compare (Ast.Env.vass na dom :: Γ) cod s
   (Ast.Env.vass nb dom' :: Δ) cod' r
   (Ast.mkApps (Ast.lift 1 0 f) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 g) [Ast.tRel 0])) result) :
 graph body (split_compare Γ A s Δ B r t u) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) result).
 unfold TemplateSplit.compare_step. rw shortcut nonproof.
 eapply template_split_bind; [apply template_split_head; exact left|].
 eapply template_split_bind; [apply template_split_head; exact right|]. cbn [binder_relevance]. rw names.
 eapply template_split_bind; [apply template_split_head; exact left_term|].
 eapply template_split_bind; [apply template_split_head; exact right_term|].
 apply template_split_compare. exact continued.
Qed.

Lemma template_split_compare_shortcut Γ A s Δ B r t u
 (shortcut : template_partial_shortcut t u = true) :
 graph body (split_compare Γ A s Δ B r t u) (Some true).
Proof.
 apply (orec_returns_graph body (split_compare Γ A s Δ B r t u)).
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some true)).
 unfold TemplateSplit.compare_step. rw shortcut. constructor.
Qed.

Lemma template_split_compare_products Γ Δ na A B nb D E result
 (shortcut : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = false)
 (continued : exec
   (if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplateSplit.and_then (TemplateSplit.types Γ Δ A D)
       (fun _ => TemplateSplit.types (Ast.Env.vass na A :: Γ) (Ast.Env.vass nb D :: Δ) B E)
    else TemplateSplit.pure (Some false)) result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E)) result.
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E))).
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tProd na A B) (Ast.tProd nb D E)) result).
 unfold TemplateSplit.compare_step. rw shortcut.
 cbn [Sort.is_sprop Sort.super].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_product|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_product|].
 cbn [AstUtils.decompose_app]. exact continued.
Qed.

Lemma template_split_compare_sorts Γ Δ x y
 (shortcut : template_partial_shortcut (Ast.tSort x) (Ast.tSort y) = false) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))
   (universes.(template_sort_compare) x y).
Proof.
 apply (orec_returns_graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))).
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.tSort x) (Ast.tSort y)) (universes.(template_sort_compare) x y)).
 unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 constructor.
Qed.

Lemma template_split_compare_sort_product Γ Δ x na A B (product_left : bool) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (if product_left then Ast.tProd na A B else Ast.tSort x)
   (if product_left then Ast.tSort x else Ast.tProd na A B)) (Some false).
Proof.
 destruct product_left.
 all: apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 all: cbn [TemplateSplit.step TemplateSplit.compare_step template_partial_shortcut
   eqb_template_term template_surface_step Sort.is_sprop Sort.super].
 all: eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 all: eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 all: eapply template_split_bind;
   [apply template_split_head; first [apply template_split_whnf_product|apply template_split_whnf_sort]|].
 all: eapply template_split_bind;
   [apply template_split_head; first [apply template_split_whnf_product|apply template_split_whnf_sort]|].
 all: apply template_split_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); constructor.
Qed.

Lemma template_split_products Γ Δ na A B nb D E result
 (shortcut : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = false)
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (domains : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A D) (Some true))
 (codomains : graph body (split_compare (Ast.Env.vass na A :: Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.Env.vass nb D :: Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) B E) result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tProd na A B) (Ast.tProd nb D E)) result.
Proof.
 apply template_split_compare_products; [exact shortcut|]. rw names.
 apply template_split_and_true; apply template_split_compare; assumption.
Qed.


Lemma template_split_infer_entry Γ t u A B s r agreement result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (left_sort : graph body (split_local (request_sort Γ A)) (Some s))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (right_sort : graph body (split_local (request_sort Γ B)) (Some r))
 (types : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A B) (Some agreement))
 (continued : (if agreement then template_split_run declarations universes (split_compare Γ A s Γ B r t u)
   else p_ret (Some false)) ↦ result) :
 infer_template_conversion_split declarations universes Γ t u ↦ result.
Proof.
 unfold infer_template_conversion_split.
 eapply hasdef_bind with (w := Some A); [apply template_split_graph_value; exact left|].
 eapply hasdef_bind with (w := Some s); [apply template_split_graph_value; exact left_sort|].
 eapply hasdef_bind with (w := Some B); [apply template_split_graph_value; exact right|].
 eapply hasdef_bind with (w := Some r); [apply template_split_graph_value; exact right_sort|].
 eapply hasdef_bind with (w := Some agreement); [apply template_split_graph_value; exact types|].
 destruct agreement; exact continued.
Qed.

End Execution.
