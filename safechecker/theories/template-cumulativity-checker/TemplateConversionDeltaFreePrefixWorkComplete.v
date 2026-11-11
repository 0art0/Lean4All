(* Distributed under the terms of the MIT license. *)
(** Counted replay certificates for delta-free head prefixes. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Environment.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionExecution TemplateConversionDeltaFree
 TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeProgress TemplateConversionHeadStable
 TemplateConversionHeadStableComplete TemplateConversionDeltaFreePrefixWorkApplications.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Lia.
From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreePrefixWork.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreePrefixWorkEliminations.

Module TemplateDeltaFreePrefixWorkComplete.
Import ListNotations TemplateDeltaFreeTotality TemplateDeltaFreeProgress TemplateDeltaFreePrefixWorkEliminations.
Section Complete.
Context (declarations:Ast.Env.global_declarations) (universes:template_universe_comparison)
 (backend:template_split_backend declarations universes).
Local Abbreviation reference:=(@template_split_body declarations universes backend).
Local Abbreviation machine:=(@TemplateDeltaFree.step declarations universes backend).
Local Abbreviation head_work:=(@TemplateDeltaFreeProgress.head_work declarations universes backend).
Local Abbreviation prefix_calls:=(@TemplateDeltaFreePrefixWork.prefix_calls declarations universes backend).
Local Abbreviation prefix_split:=(@TemplateDeltaFreePrefixWork.prefix_split declarations universes backend).
Local Abbreviation prefix_work:=(@TemplateDeltaFreePrefixWork.prefix_work declarations universes backend).

Context (quotient_opaque : quotient_bodies_opaque declarations).
Local Definition application_prefix :=
 TemplateDeltaFreePrefixWorkApplications.application_prefix declarations universes backend quotient_opaque.


Lemma terminal_whnf Γ source retained work
 (same_step:machine(request_whnf Γ source)=TemplatePartial.whnf_step declarations universes Γ source)
 (shape:terminal_at Γ(TemplatePartial.whnf_step declarations universes Γ source)):
 weighted prefix_calls (TemplatePartial.whnf_step declarations universes Γ source)(Some retained) work ->
 prefix_work Γ source retained work.
Proof.
 intro execution.
 pose proof(TemplateDeltaFreePrefixWork.prefix_head_original declarations universes backend Γ source retained work execution) as original.
 destruct(terminal_weak_prefix declarations universes backend Γ _ retained work shape execution)
  as[actual[computed[related replay]]].
 assert(opaque:graph machine(request_whnf Γ source)(Some actual)).
 { apply(orec_returns_graph machine). now rewrite same_step. }
 destruct replay as[same|[remaining[replay bound]]].
 - subst actual. exact(TemplateDeltaFreePrefixWork.prefix_same declarations universes backend Γ source retained work original opaque).
 - exists actual,remaining. repeat split;assumption.
Qed.

Lemma whnf_prefix Γ source retained work:
 weighted prefix_calls (TemplatePartial.whnf_step declarations universes Γ source)(Some retained) work ->
 prefix_work Γ source retained work.
Proof.
 intro execution. destruct source.
 all:try solve [eapply terminal_whnf;[reflexivity|cbn[TemplatePartial.whnf_step];TemplateDeltaFreePrefixWorkEliminations.terminal_tree|exact execution]].
 - exact(application_prefix _ _ _ _ _ execution).
 - pose proof(TemplateDeltaFreePrefixWork.prefix_head_original declarations universes backend
     Γ(Ast.tConst c u)retained work execution)as original.
   assert(opaque:graph machine(request_whnf Γ(Ast.tConst c u))(Some(Ast.tConst c u))).
   { apply(orec_returns_graph machine). constructor. }
   cbn[TemplatePartial.whnf_step]in execution.
   destruct(template_lookup declarations c)as[[cb|md]|]eqn:lookup.
   2,3:cbn[TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]in execution;now depelim execution.
   cbn[TemplatePartial.action_bind TemplatePartial.lift_option orec_bind]in execution.
   destruct(Ast.Env.cst_body cb)as[body|]eqn:bodyeq.
   + exists(Ast.tConst c u),work. repeat split;try assumption;try lia.
     right. change(blocked declarations universes(Ast.mkApps(Ast.tConst c u)[])).
     eapply blocked_constant;eassumption.
   + cbn in execution. depelim execution.
     exact(TemplateDeltaFreePrefixWork.prefix_same declarations universes backend Γ(Ast.tConst c u)_ _ original opaque).
 - exact(case_prefix declarations universes backend _ _ _ _ _ _ _ execution).
 - exact(projection_prefix declarations universes backend _ _ _ _ _ execution).
Qed.

Lemma import_prefix {X}(tree:orec template_request template_response X)answer work:
 weighted prefix_split(template_split_import tree)answer work->weighted prefix_calls tree answer work.
Proof.
 induction tree as[value|condition next IH|query next IH]in work|-*;intro execution;
 cbn[template_split_import]in execution.
 - depelim execution. constructor.
 - depelim execution. econstructor. now apply IH.
 - destruct query;cbn[template_split_import]in execution;depelim execution;
     econstructor;eauto.
Qed.

Lemma split_forget query (tree:orec template_split_request template_split_response (template_split_response query))answer work:
 weighted prefix_split tree answer work->execution_work reference tree answer work.
Proof. intro execution. induction execution;econstructor;try eassumption. exact(proj1 H). Qed.

Lemma step_prefix query answer work:
 weighted prefix_split(reference query)answer work->prefix_split query answer work.
Proof.
 intro execution. split;[now apply split_forget|].
 destruct query as[query| | ];try exact I.
 destruct query as[Γsource subject| | | | ];try exact I.
 destruct answer as[retained|];[|exact I].
 rewrite template_split_body_step in execution by reflexivity.
 apply import_prefix in execution. exact(whnf_prefix Γsource subject retained work execution).
Qed.

Theorem reference_prefix query answer work:
 execution_work reference(reference query)answer work->prefix_split query answer work.
Proof.
 intro execution. apply step_prefix.
 exact(weighted_graph_induction prefix_split reference step_prefix query(reference query)answer work execution).
Qed.

Theorem retained_head_prefix Γ source retained work:
 head_work Γ source retained work->prefix_work Γ source retained work.
Proof. intro original. exact(proj2(reference_prefix(split_local(request_whnf Γ source))(Some retained)work original)). Qed.
End Complete.
End TemplateDeltaFreePrefixWorkComplete.
