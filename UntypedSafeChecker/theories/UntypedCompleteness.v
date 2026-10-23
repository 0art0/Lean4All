(* Distributed under the terms of the MIT license. *)
(** Termination and completeness of the one-context checker (TO_REVIEW.md,
    sections 5.2 and 5.3). The induction is over the split checker's tasks,
    ordered lexicographically by the size of the left operand's deep
    normalisation certificate and then the right one's ([task_lt]: binder
    descent re-obtains the right certificate, 5.2); a value task holds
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
  TemplateConversionHeadRanks TemplateConversionSplitTotality PartialFixpoint PartialFixpointGraph
  PCUICCertifiedComparisonOrder.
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

(** ** Tasks and their order *)

(** A task compares two operands in one context. Their types need not be
    the same: after a head agreement the arguments' types are convertible
    but distinct, and two types may live at distinct sorts. *)
Inductive untyped_task : Type :=
 | utask_values Γ t u A A' s s' n n' nA nA'
     (certL : C.deep_normal Σ Γ t n A nA s) (certR : C.deep_normal Σ Γ u n' A' nA' s')
 | utask_types Γ A B sA sB nA nB
     (certL : C.deep_type Σ Γ A nA sA) (certR : C.deep_type Σ Γ B nB sB).

(** Binder descent re-obtains the right operand's certificate in the left
    operand's context (5.2), so the right certificate is not bounded by the
    parent's: the order is lexicographic on the left certificate, then the
    right one. *)
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition task_left (x : untyped_task) : nat :=
 match x with
 | utask_values _ _ _ _ _ _ _ _ _ _ _ certL _ => csize certL
 | utask_types _ _ _ _ _ _ _ certL _ => csize certL
 end.

Definition task_right (x : untyped_task) : nat :=
 match x with
 | utask_values _ _ _ _ _ _ _ _ _ _ _ _ certR => csize certR
 | utask_types _ _ _ _ _ _ _ _ certR => csize certR
 end.

Definition task_lt (child parent : untyped_task) : Prop :=
 task_left child < task_left parent \/
 (task_left child = task_left parent /\ task_right child < task_right parent).

Lemma task_lt_wf : well_founded task_lt.
Proof.
 intro x. remember (task_left x) as c eqn:ec. revert x ec.
 induction c as [c ihc] using lt_wf_ind. intros x ec.
 remember (task_right x) as n eqn:en. revert x ec en.
 induction n as [n ihn] using lt_wf_ind. intros x ec en.
 constructor. intros y [lower|[same lower]].
 - rewrite <- ec in lower. exact (ihc _ lower y eq_refl).
 - rewrite <- en in lower. exact (ihn _ lower y (eq_trans ec (eq_sym same)) eq_refl).
Qed.

(** ** Progress *)

Definition value_progress Γ t u A : Prop :=
 exists answer, graph body (untyped_conv (trans_local Γ) (trans t) (trans u)) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).

Definition task_progress (x : untyped_task) : Prop :=
 match x with
 | utask_values Γ t u A A' s s' _ _ _ _ _ _ =>
   typing Σ Γ t A -> typing Σ Γ u A' -> typing Σ Γ A (tSort s) -> typing Σ Γ A' (tSort s') ->
   cumulSpec0 typing Σ Γ Conv A A' (tSort s) -> value_progress Γ t u A
 | utask_types Γ A B sA sB _ _ _ _ =>
   typing Σ Γ A (tSort sA) -> typing Σ Γ B (tSort sB) -> value_progress Γ A B (tSort sA)
 end.

Record untyped_completeness_obligations := {
 obligation_types : forall Γ A B sA sB nA nB
   (certL : C.deep_type Σ Γ A nA sA) (certR : C.deep_type Σ Γ B nB sB),
   (forall child, task_lt child (utask_types Γ A B sA sB nA nB certL certR) -> task_progress child) ->
   typing Σ Γ A (tSort sA) -> typing Σ Γ B (tSort sB) -> value_progress Γ A B (tSort sA);
 obligation_values : forall Γ t u A A' s s' n n' nA nA'
   (certL : C.deep_normal Σ Γ t n A nA s) (certR : C.deep_normal Σ Γ u n' A' nA' s'),
   (forall child, task_lt child (utask_values Γ t u A A' s s' n n' nA nA' certL certR) -> task_progress child) ->
   typing Σ Γ t A -> typing Σ Γ u A' -> typing Σ Γ A (tSort s) -> typing Σ Γ A' (tSort s') ->
   cumulSpec0 typing Σ Γ Conv A A' (tSort s) -> value_progress Γ t u A }.

Theorem untyped_progress (co : untyped_completeness_obligations) : forall x, task_progress x.
Proof.
 apply (well_founded_induction task_lt_wf).
 intros [Γ t u A A' s s' n n' nA nA' certL certR|Γ A B sA sB nA nB certL certR] earlier.
 - exact (co.(obligation_values) _ _ _ _ _ _ _ _ _ _ _ certL certR earlier).
 - exact (co.(obligation_types) _ _ _ _ _ _ _ certL certR earlier).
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
 destruct (untyped_progress co (utask_values Γ t u A A s s n n' nA nA' certL certR)
   left right sorted sorted (cumul_Refl _ _ _ _ _ _ sorted)) as [answer [derivation correct]].
 exists answer. split; [|exact correct].
 exact (untyped_graph_value declarations universes _ _ derivation).
Qed.
End Completeness.
