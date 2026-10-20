(* Distributed under the terms of the MIT license. *)
(** Local evaluator semantics. These rules describe finite executions and
    partial results; they make no assumption of termination. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial PartialFixpointGraph.
From MetaRocq.Template Require Ast.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Definition template_local_request (q : template_request) : bool :=
 match q with request_compare _ _ _ _ _ | request_neutral _ _ _ => false | _ => true end.

Class template_local_model (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) := {
 template_local_call : forall q, template_response q -> Prop;
 template_local_exec : forall {X}, orec template_request template_response X -> X -> Prop;
 template_local_functional : forall q x y,
   template_local_call q x -> template_local_call q y -> x = y;
 template_local_ret : forall X (x : X), template_local_exec (o_ret x) x;
 template_local_ret_inv : forall X (x y : X), template_local_exec (o_ret x) y -> x = y;
 template_local_rec : forall X q (k : template_response q -> orec template_request template_response X) x y,
   template_local_call q x -> template_local_exec (k x) y -> template_local_exec (o_rec q k) y;
 template_local_rec_inv : forall X q (k : template_response q -> orec template_request template_response X) y,
   template_local_exec (o_rec q k) y ->
   exists x, template_local_call q x /\ template_local_exec (k x) y;
 template_local_bind : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) x y,
   template_local_exec tree x -> template_local_exec (k x) y ->
   template_local_exec (orec_bind tree k) y;
 template_local_bind_inv : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) y,
   template_local_exec (orec_bind tree k) y ->
   exists x, template_local_exec tree x /\ template_local_exec (k x) y;
 template_local_step : forall q result, template_local_request q = true ->
   (template_local_call q result <-> template_local_exec (TemplatePartial.step declarations universes q) result);
 template_local_run : forall q, partial (template_response q);
 template_local_run_graph : forall q (h : defined (template_local_run q)),
   template_local_call q (value (template_local_run q) h);
 template_local_graph_value : forall q result,
   template_local_call q result -> template_local_run q ↦ result
}.

Arguments template_local_call {declarations universes template_local_model} q _.
Arguments template_local_exec {declarations universes template_local_model X} _ _.
Arguments template_local_functional {declarations universes template_local_model} q x y _ _.
Arguments template_local_ret {declarations universes template_local_model X} x.
Arguments template_local_ret_inv {declarations universes template_local_model X} x y _.
Arguments template_local_rec {declarations universes template_local_model X} q k x y _ _.
Arguments template_local_rec_inv {declarations universes template_local_model X} q k y _.
Arguments template_local_bind {declarations universes template_local_model X Y} tree k x y _ _.
Arguments template_local_bind_inv {declarations universes template_local_model X Y} tree k y _.
Arguments template_local_step {declarations universes template_local_model} q result _.
Arguments template_local_run {declarations universes template_local_model} q.
Arguments template_local_run_graph {declarations universes template_local_model} q h.
Arguments template_local_graph_value {declarations universes template_local_model} q result _.

Section Steps.
Context {declarations universes} `{model : template_local_model declarations universes}.
Lemma template_local_returns_graph q (local : template_local_request q = true) result :
 template_local_exec (TemplatePartial.step declarations universes q) result -> template_local_call q result.
Proof. apply (proj2 (template_local_step q result local)). Qed.
Lemma template_local_graph_returns q (local : template_local_request q = true) result :
 template_local_call q result -> template_local_exec (TemplatePartial.step declarations universes q) result.
Proof. apply (proj1 (template_local_step q result local)). Qed.
End Steps.

#[global] Instance template_partial_local_model declarations universes :
 template_local_model declarations universes.
Proof.
 refine {| template_local_call := graph (TemplatePartial.step declarations universes);
   template_local_exec := fun X => @orec_returns _ _ (TemplatePartial.step declarations universes) X;
   template_local_run := template_partial_run declarations universes |}.
 - apply graph_functional.
 - intros. constructor.
 - intros. eapply orec_returns_ret_inv; eassumption.
 - intros. econstructor; eassumption.
 - intros. eapply orec_returns_call_inv; eassumption.
 - intros. eapply orec_returns_bind; eassumption.
 - intros. eapply orec_returns_bind_inv; eassumption.
 - intros q result local. split; [apply orec_graph_returns|apply orec_returns_graph].
 - apply template_partial_run_graph.
 - apply template_partial_graph_value.
Defined.

(** Constructors for intermediate executions after selecting a local model. *)
Ltac template_local_constructor := first [apply template_local_ret | constructor].

Ltac template_local_execution :=
 lazymatch goal with
 | |- @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_returns_graph declarations universes model q eq_refl result)
 end.
Ltac template_local_unfold execution :=
 lazymatch type of execution with
 | @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_graph_returns declarations universes model q eq_refl result) in execution
 end.
