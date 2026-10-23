(* Distributed under the terms of the MIT license. *)
(** Termination and completeness of the one-context checker (TO_REVIEW.md,
    sections 5.2 and 5.3). The induction is over the split checker's tasks,
    ordered lexicographically by the size of their deep normalisation
    certificates and then by syntax ([template_task_lt]); a value task holds
    the two operands' certificates in the one context, at the one type, which
    is exactly this checker's setting. The local requests are total because
    they run the split checker's graph ([transfer_split], [transfer_local]).
    The per-task steps are collected in [untyped_completeness_obligations]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardCondition.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
  TemplateConversionHeadRanks TemplateConversionSplitTotality PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Wf_nat Lia.
Import TemplateConversionSplitTotality.TemplateConversionTwoContextsTotal.
Set Default Goal Selector "!".
Module C := TypingCertificates.
Derive NoConfusion NoConfusionHom for orec.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation split := (TemplateSplit.step declarations universes).
Local Abbreviation body := (Untyped.step declarations universes).

(** ** The split graph runs inside this checker's graph *)

(** A split request embeds as this checker's request: a local request stays
    local, a comparison request becomes a split request. The graph of the
    embedded tree is indexed by the embedded request. *)
Definition embedded (a : template_split_request) :
 orec untyped_request untyped_response (template_split_response a) -> template_split_response a -> Prop :=
 match a with
 | split_local q => fun tree r => orec_graph (a := untyped_local q) body tree r
 | split_compare Γ A s Δ B r' t u => fun tree r =>
     orec_graph (a := untyped_split (split_compare Γ A s Δ B r' t u)) body tree r
 | split_neutral Γ Δ t u => fun tree r => orec_graph (a := untyped_split (split_neutral Γ Δ t u)) body tree r
 end.

(** A split derivation is a derivation of the embedded request. *)
Lemma transfer_split_tree a (tree : orec template_split_request template_split_response (template_split_response a)) r :
 orec_graph split tree r -> embedded a (untyped_split_import tree) r.
Proof.
 intro derivation.
 induction derivation as [a x|a P k v h sub ih|a q k v w child ihx subk ihk];
   destruct a; cbn [embedded untyped_split_import] in *.
 all: try constructor.
 all: try exact (grd_graph _ _ _ _ _ ih).
 all: destruct q; cbn [split_rec embedded] in *; exact (rec_graph _ _ _ _ _ ihx ihk).
Qed.

(** A local request's body is the split checker's local step. *)
Lemma transfer_local q r : graph split (split_local q) r -> graph body (untyped_local q) r.
Proof. exact (transfer_split_tree (split_local q) _ _). Qed.

Lemma whnf_total Γ t (task : template_head_task (Σ := Σ) Γ t) A (typed : typing Σ Γ t A) :
 graph body (untyped_local (request_whnf (trans_local Γ) (trans t))) (Some (trans task.(head_task_end))).
Proof. apply transfer_local. exact (template_split_head_task_total wfΣ hInj hNorm hComparison translated Γ t task A typed). Qed.

Lemma infer_total Γ t A (typed : typing Σ Γ t A) :
 {X & typing Σ Γ t X * graph body (untyped_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.
Proof.
 destruct (template_split_reader_total wfΣ hInj hNorm hComparison translated t Γ A typed) as [X [typedX derivation]].
 exists X. split; [exact typedX|]. apply transfer_local. exact derivation.
Qed.

Lemma sort_total Γ A s (typed : typing Σ Γ A (tSort s)) :
 {s' & typing Σ Γ A (tSort s') * graph body (untyped_local (request_sort (trans_local Γ) (trans A))) (Some s')}.
Proof.
 destruct (template_split_sort_total wfΣ hInj hNorm hComparison translated typed) as [s' [sorted derivation]].
 exists s'. split; [exact sorted|]. apply transfer_local. exact derivation.
Qed.

(** ** The task order is well founded *)

Lemma task_lt_wf : well_founded (template_task_lt (Σ := Σ)).
Proof.
 intro x. remember (template_task_certificate x) as c eqn:ec. revert x ec.
 induction c as [c ihc] using lt_wf_ind. intros x ec.
 remember (template_task_syntax x) as n eqn:en. revert x ec en.
 induction n as [n ihn] using lt_wf_ind. intros x ec en.
 constructor. intros y [lower|[same lower]].
 - rewrite <- ec in lower. exact (ihc _ lower y eq_refl).
 - rewrite <- en in lower. exact (ihn _ lower y (eq_trans ec (eq_sym same)) eq_refl).
Qed.

(** ** Progress *)

(** Two operands typed at one type: the checker answers, and answers [true]
    exactly when they are convertible. *)
Definition value_progress Γ t u A : Prop :=
 exists answer, graph body (untyped_conv (trans_local Γ) (trans t) (trans u)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).

(** Head tasks are served by [whnf_total] directly; only comparisons are
    proved by induction. *)
Definition task_progress (x : template_task (Σ := Σ)) : Prop :=
 match x with
 | task_head _ _ _ => True
 | task_types Γ A B s _ => value_progress Γ A B (tSort s)
 | task_values Γ t u A _ _ => value_progress Γ t u A
 end.

Record untyped_completeness_obligations := {
 obligation_types : forall Γ A B s (h : template_type_task (Σ := Σ) Γ A B s),
   (forall child, template_task_lt child (task_types Γ A B s h) -> task_progress child) ->
   value_progress Γ A B (tSort s);
 obligation_values : forall Γ t u A s (h : template_value_task (Σ := Σ) Γ t u A s),
   (forall child, template_task_lt child (task_values Γ t u A s h) -> task_progress child) ->
   value_progress Γ t u A }.

Theorem untyped_progress (co : untyped_completeness_obligations) : forall x, task_progress x.
Proof.
 apply (well_founded_induction task_lt_wf). intros [Γ t h|Γ A B s h|Γ t u A s h] earlier.
 - exact I.
 - exact (co.(obligation_types) Γ A B s h earlier).
 - exact (co.(obligation_values) Γ t u A s h earlier).
Qed.

(** Completeness: on two typed operands the checker is defined and agrees
    with the specification. *)
Theorem untyped_complete (co : untyped_completeness_obligations) Γ t u A s
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer, untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sorted) as [nA [n certL]].
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ u A s right sorted) as [nA' [n' certR]].
 pose (task := {| value_task_left_form := n; value_task_right_form := n';
   value_task_left_type_form := nA; value_task_right_type_form := nA';
   value_task_left := certL; value_task_right := certR |}).
 destruct (untyped_progress co (task_values Γ t u A s task)) as [answer [derivation correct]].
 exists answer. split; [|exact correct].
 exact (untyped_graph_value declarations universes _ _ derivation).
Qed.
End Completeness.
