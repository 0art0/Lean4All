(* Distributed under the terms of the MIT license. *)
(** Neutral projection comparison follows both scrutinee certificates.
    Their inferred record types need not be convertible. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionPartial TemplateConversionPartialOrder TemplateConversionPartialGraph
 TemplateConversionNeutralProgress
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_neutral_progress Γ t u : Prop :=
 exists answer, graph body (request_neutral Γ t u) (Some answer).

Lemma template_partial_neutral_projection_step Γ (p q : projection) c d
 (continued : eqb p q = true -> template_partial_neutral_progress Γ c d) :
 template_partial_neutral_progress Γ (Ast.tProj p c) (Ast.tProj q d).
Proof.
 unfold template_partial_neutral_progress.
 destruct (template_partial_shortcut (Ast.tProj p c) (Ast.tProj q d)) eqn:shortcut.
 - exists true. apply (orec_returns_graph body).
   change (orec_returns body
     (TemplatePartial.neutral_step declarations universes Γ (Ast.tProj p c) (Ast.tProj q d))
     (Some true)).
   cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind].
   rw shortcut. constructor.
 - destruct (eqb p q) eqn:projections.
   + destruct (continued eq_refl) as [answer execution]. exists answer.
     apply (orec_returns_graph body).
     change (orec_returns body
       (TemplatePartial.neutral_step declarations universes Γ (Ast.tProj p c) (Ast.tProj q d))
       (Some answer)).
     cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind].
     rw shortcut projections. apply template_partial_neutral. exact execution.
   + exists false. apply (orec_returns_graph body).
     change (orec_returns body
       (TemplatePartial.neutral_step declarations universes Γ (Ast.tProj p c) (Ast.tProj q d))
       (Some false)).
     cbn [TemplatePartial.neutral_step TemplatePartial.syntax TemplatePartial.action_bind orec_bind].
     rw shortcut projections. constructor.
Qed.
End Graphs.

Section ProjectionChains.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

(** This complete structural family needs neither normalization nor a
    progress hypothesis for inference or general comparison. *)
Theorem template_partial_projection_chain_progress Γ : forall t u,
 template_projection_chain t -> template_neutral_comparison_shape u ->
 template_partial_neutral_progress declarations universes Γ t u.
Proof.
 fix walk 1. intros t u chain shape.
 destruct t; cbn [template_projection_chain] in chain; try contradiction.
 all: destruct u; cbn [template_neutral_comparison_shape] in shape; try contradiction.
 all: try solve [
   unfold template_partial_neutral_progress, graph;
   cbn [TemplatePartial.step TemplatePartial.neutral_step TemplatePartial.syntax
     TemplatePartial.action_bind TemplatePartial.lift_option orec_bind
     template_constraint_universes template_instance_compare];
   repeat match goal with |- context [if ?b then _ else _] => destruct b end;
   eexists; constructor].
 apply template_partial_neutral_projection_step. intro same.
 apply walk; assumption.
Qed.

Corollary template_partial_projection_chain_terminates Γ t u
 (chain : template_projection_chain t) (shape : template_neutral_comparison_shape u) :
 exists answer, template_partial_run declarations universes (request_neutral Γ t u) ↦ Some answer.
Proof.
 destruct (template_partial_projection_chain_progress Γ t u chain shape) as [answer execution].
 exists answer. apply template_partial_graph_value. exact execution.
Qed.
End ProjectionChains.

Section CertifiedProgress.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Theorem template_partial_certified_projection_progress Γ p u pars s c q v args r d
 n m A B sc sd
 (left : C.deep_neutral Σ Γ (tProj p u pars s c) n A sc)
 (right : C.deep_neutral Σ Γ (tProj q v args r d) m B sd)
 (earlier : forall Δ x y,
   template_partial_obligation_lt (Σ := Σ) (partial_neutral Δ x y)
     (partial_neutral Γ (tProj p u pars s c) (tProj q v args r d)) ->
   template_partial_neutral_progress declarations universes (trans_local Δ) (trans x) (trans y)) :
 template_partial_neutral_progress declarations universes (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj q v args r d)).
Proof.
 apply template_partial_neutral_projection_step. intro same.
 apply earlier, template_partial_neutral_projection_lower.
 apply sq. exists [pack_comparison_certificate left; pack_comparison_certificate right].
 exists n, m, A, B, sc, sd, left, right. reflexivity.
Qed.
End CertifiedProgress.
