(* Distributed under the terms of the MIT license. *)
(** Counted replay certificates for delta-free head prefixes. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution TemplateConversionDeltaFree
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress TemplateConversionHeadStable
 TemplateConversionHeadStableComplete.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
Module TemplateDeltaFreePrefixWork.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress.
Section Prefix.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (backend : template_split_backend declarations universes).
Local Abbreviation reference := (@template_split_body declarations universes backend).
Local Abbreviation machine := (@TemplateDeltaFree.step declarations universes backend).
Local Abbreviation head_work := (@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation head_graph Γ subject actual := (graph machine (request_whnf Γ subject) (Some actual)).

Definition prefix_work Γ source retained budget : Prop :=
  exists actual remaining, head_graph Γ source actual /\
    @answer_prefix declarations universes retained actual /\
    head_work Γ actual retained remaining /\ remaining <= budget.

Lemma prefix_mono Γ source retained first last :
  first <= last -> prefix_work Γ source retained first -> prefix_work Γ source retained last.
Proof. intros bound [actual [remaining [opaque [shape [replay bounded]]]]].
  exists actual,remaining. repeat split; assumption || lia. Qed.

Definition prefix_split (query : template_split_request)
  (answer : template_split_response query) work : Prop :=
  execution_work reference (reference query) answer work /\
  match query as q return template_split_response q -> Prop with
  | split_local (request_whnf Γ subject) => fun value =>
      match value with Some retained => prefix_work Γ subject retained work | None => True end
  | _ => fun _ => True
  end answer.

Definition prefix_calls (query : template_request) : template_response query -> nat -> Prop :=
  match query as q return template_response q -> nat -> Prop with
  | request_compare Γ A s t u => prefix_split (split_compare Γ A s Γ A s t u)
  | request_neutral Γ t u => prefix_split (split_neutral Γ Γ t u)
  | request_whnf Γ t => prefix_split (split_local (request_whnf Γ t))
  | request_infer Γ t => prefix_split (split_local (request_infer Γ t))
  | request_sort Γ t => prefix_split (split_local (request_sort Γ t))
  end.

Lemma prefix_forget {X} (tree : orec template_request template_response X) result work :
  weighted prefix_calls tree result work ->
  weighted (@TemplateHeadStable.base_calls declarations universes backend) tree result work.
Proof.
  intro execution. induction execution; econstructor; try eassumption. destruct query; exact (proj1 H).
Qed.

Lemma prefix_head_original Γ source retained work :
  weighted prefix_calls (TemplatePartial.whnf_step declarations universes Γ source) (Some retained) work ->
  head_work Γ source retained work.
Proof. intro execution. apply TemplateHeadStable.base_weighted_head. now apply prefix_forget. Qed.

Lemma prefix_same Γ source retained work :
  head_work Γ source retained work -> head_graph Γ source retained -> prefix_work Γ source retained work.
Proof.
  intros original opaque.
  destruct (TemplateHeadStable.normal_self declarations universes backend Γ retained work
    (TemplateHeadStableComplete.retained_head_normal declarations universes backend Γ source retained work original))
    as [remaining [fixed bounded]].
  exists retained,remaining. repeat split; try assumption. now left.
Qed.

Lemma prefix_request Γ source retained work :
  weighted prefix_calls (TemplatePartial.call_whnf Γ source) (Some retained) work ->
  prefix_work Γ source retained work.
Proof.
  intro execution. destruct (weighted_request prefix_calls (request_whnf Γ source) (Some retained) work execution)
    as [called [[original prefix] cost]]. eapply (prefix_mono Γ source retained called work); [lia|exact prefix].
Qed.

Lemma prefix_import {X} (tree : orec template_request template_response X) result work :
  weighted prefix_calls tree result work -> weighted prefix_split (template_split_import tree) result work.
Proof.
  intro execution. induction execution; cbn [template_split_import].
  - constructor.
  - econstructor; exact IHexecution.
  - destruct query; econstructor; eassumption.
Qed.

Lemma prefix_reference_annotation query answer work :
  prefix_split query answer work ->
  @TemplateDeltaFreeTotality.reference_calls declarations universes backend query answer.
Proof.
  intros [original prefix]. split; [exact (execution_work_graph reference _ _ _ _ original)|].
  destruct query as [query| | ]; try exact I.
  destruct query as [Γ source| | | | ]; try exact I.
  destruct answer as [retained|]; [|exact I].
  destruct prefix as [actual [remaining [opaque [shape replay]]]]. now exists actual.
Qed.

Lemma prefix_annotation {X} (tree : orec template_request template_response X) result work :
  weighted prefix_calls tree result work ->
  annotated (@TemplateDeltaFreeTotality.prefix_calls declarations universes backend) tree result.
Proof.
  intro original. apply prefix_import in original.
  apply TemplateDeltaFreeTotality.reference_import_prefix.
  induction original; econstructor; try eassumption.
  eapply prefix_reference_annotation; exact H.
Qed.
End Prefix.
End TemplateDeltaFreePrefixWork.
