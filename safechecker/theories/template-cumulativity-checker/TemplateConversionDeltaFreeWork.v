(* Distributed under the terms of the MIT license. *)
(** Counted trees and adapters for the selected reference machine. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution
 TemplateConversionDeltaFreeTotality.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateDeltaFreeWork.
Import ListNotations TemplateDeltaFreeTotality.
Section Weighted.
Context {Q : Type} {R : Q -> Type}.
Inductive weighted (calls : forall q, R q -> nat -> Prop) {X : Type} :
  orec Q R X -> X -> nat -> Prop :=
| weighted_return value : weighted calls (o_ret value) value 1
| weighted_guard (condition : hProp) next result (ready : condition) work :
    weighted calls (next ready) result work ->
    weighted calls (o_grd condition next) result (S work)
| weighted_call query next value result called continued :
    calls query value called -> weighted calls (next value) result continued ->
    weighted calls (o_rec query next) result (S (called + continued)).
Derive Signature for weighted.

Context (calls : forall q, R q -> nat -> Prop).
Lemma weighted_positive {X} (tree : orec Q R X) result work :
  weighted calls tree result work -> 0 < work.
Proof. intro execution. destruct execution; lia. Qed.

Lemma weighted_bind_inv {X Y} (tree : orec Q R X)
  (next : X -> orec Q R Y) result work :
  weighted calls (orec_bind tree next) result work ->
  exists value first last, weighted calls tree value first /\
    weighted calls (next value) result last /\ work + 1 = first + last.
Proof.
  induction tree as [value|condition next' ih|query next' ih] in work |- *;
    cbn; intro execution.
  - exists value,1,work. repeat split; [constructor|exact execution|lia].
  - depelim execution. destruct (ih ready _ execution) as [value [first [last [start [finish cost]]]]].
    exists value,(S first),last. repeat split; [econstructor; exact start|exact finish|lia].
  - depelim execution. destruct (ih value _ execution)
      as [returned [first [last [start [finish cost]]]]].
    exists returned,(S (called + first)),last.
    repeat split; [econstructor; eassumption|exact finish|lia].
Qed.

Lemma weighted_request query answer work :
  weighted calls (o_rec query o_ret) answer work ->
  exists called, calls query answer called /\ work = called + 2.
Proof.
  intro execution. depelim execution. depelim execution.
  exists called. split; [assumption|lia].
Qed.

Lemma weighted_graph_induction (step : forall q, orec Q R (R q))
  (closed : forall q value work, weighted calls (step q) value work -> calls q value work) :
  forall q (tree : orec Q R (R q)) value work,
    execution_work step tree value work -> weighted calls tree value work.
Proof.
  intros q tree value work execution. induction execution.
  - constructor.
  - econstructor; exact IHexecution.
  - econstructor; [apply closed; exact IHexecution1|exact IHexecution2].
Qed.
End Weighted.
(** A head trace can use any comparisons at its singleton requests. The
    work and frame lemmas depend only on the weak-head evaluation rule. *)
Record head_backend declarations universes := {
  head_backend_step : forall q, orec template_split_request template_split_response (template_split_response q);
  head_backend_whnf : forall Γ t,
    head_backend_step (split_local (request_whnf Γ t)) =
      template_split_import (TemplatePartial.whnf_step declarations universes Γ t)
}.
Arguments head_backend_whnf {declarations universes} _ _ _.

Definition split_as_head_backend {declarations universes}
    (backend : template_split_backend declarations universes) :
    head_backend declarations universes.
Proof.
  refine {| head_backend_step := @template_split_body declarations universes backend |}.
  intros Γ t.
  exact (@template_split_body_step declarations universes backend (split_local (request_whnf Γ t)) eq_refl).
Defined.

Section Counted.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : head_backend declarations universes).
Local Abbreviation reference := (@head_backend_step declarations universes backend).
Definition split_calls query answer work := execution_work reference (reference query) answer work.
Definition local_calls (query : template_request) : template_response query -> nat -> Prop :=
 match query as q return template_response q -> nat -> Prop with
 | request_compare Γ A s t u => fun answer work =>
   split_calls (split_compare Γ A s Γ A s t u) answer work
 | request_neutral Γ t u => fun answer work => split_calls (split_neutral Γ Γ t u) answer work
 | q => fun answer work => split_calls (split_local q) answer work
 end.
Local Abbreviation local_work := (weighted local_calls).

Lemma weighted_execution q (tree : orec template_split_request template_split_response
 (template_split_response q)) result work :
 weighted split_calls tree result work -> execution_work reference tree result work.
Proof. intro execution. induction execution; econstructor; eassumption. Qed.
Lemma execution_weighted q (tree : orec template_split_request template_split_response
 (template_split_response q)) result work :
 execution_work reference tree result work -> weighted split_calls tree result work.
Proof. intro execution. induction execution; econstructor; eassumption. Qed.
Lemma import_weighted {X} (tree : orec template_request template_response X) result work :
 local_work tree result work -> weighted split_calls (template_split_import tree) result work.
Proof.
 intro execution. induction execution; cbn [template_split_import].
 - constructor.
 - econstructor; exact IHexecution.
 - destruct query; econstructor; eassumption.
Qed.
Lemma import_weighted_inv {X} (tree : orec template_request template_response X) result work :
 weighted split_calls (template_split_import tree) result work -> local_work tree result work.
Proof.
 induction tree as [value|condition next IH|query next IH] in work |- *;
 cbn [template_split_import]; intro execution.
 - depelim execution. constructor.
 - depelim execution. econstructor; now apply IH.
 - destruct query; depelim execution; econstructor; eauto.
Qed.

End Counted.
End TemplateDeltaFreeWork.

#[global] Coercion TemplateDeltaFreeWork.split_as_head_backend :
  template_split_backend >-> TemplateDeltaFreeWork.head_backend.
