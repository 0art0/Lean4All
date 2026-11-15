From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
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
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.SafeChecker Require  TemplateConversionVerdicts TemplateConversionSimulations.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionHeadRanks TemplateConversionSplitTotality.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedConversionSoundness.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import Wf_nat Lia.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionSplitTotality.TemplateConversionTwoContextsTotal.
Set Default Goal Selector "!".
From MetaRocq.Utils Require Import MRNoConfusion.

Module C := TypingCertificates.
Derive NoConfusion NoConfusionHom for orec.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}.
Local Abbreviation split := (@template_split_body declarations universes backend).
Local Abbreviation body := (@execution_step declarations universes backend engine).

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
 all: destruct q; cbn [UntypedConversion.split_rec embedded] in *;
   lazymatch goal with
   | |- @orec_graph _ _ _ ?a (o_rec ?request ?continuation) ?result =>
       refine (@rec_graph untyped_request untyped_response body a request continuation v result _ ihk)
   end;
   first [rewrite execution_local; cbn [Untyped.step] |
     rewrite execution_split; exact ihx].
 all: destruct (template_backend_execute_selected (split_local _)); [|exact ihx].
 all: destruct (@template_split_graph_execute _ _ backend _ _ child) as [ready returned];
   refine (grd_graph _ _ _ _ ready _); rewrite (returned ready); constructor.
Qed.

(** A local request's body is the split checker's local step. *)
Lemma transfer_local q r : graph split (split_local q) r -> graph body (untyped_local q) r.
Proof.
 intro derivation. unfold graph. rewrite execution_local. cbn [Untyped.step].
 destruct (template_backend_execute_selected (split_local q)).
 - destruct (@template_split_graph_execute _ _ backend _ _ derivation) as [ready returned].
   refine (grd_graph _ _ _ _ ready _). rewrite (returned ready). constructor.
 - exact (transfer_split_tree (split_local q) _ _ derivation).
Qed.

Lemma whnf_total Γ t (task : template_head_task (Σ := Σ) Γ t) A (typed : typing Σ Γ t A)
 (relevant : is_relevant typing Σ Γ A) :
 graph body (untyped_local (request_whnf (trans_local Γ) (trans t))) (Some (trans task.(head_task_end))).
Proof. apply transfer_local. exact (source_head_task_total _ _ _ translated Γ t task A typed relevant). Qed.

(** A type reduces to a weak head normal form convertible to it. *)
Lemma type_head_total Γ A s (sorted : typing Σ Γ A (tSort s)) :
 {H & convSpec0 typing Σ Γ  A H (tSort s) * C.whnf Σ Γ H *
   graph body (untyped_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof.
 destruct (source_type_head_total _ _ _ translated Γ A s sorted) as [H [[conv stop] derivation]].
 exists H. split; [split; [exact conv|exact stop]|]. apply transfer_local. exact derivation.
Qed.

Lemma infer_total Γ t A (typed : typing Σ Γ t A) :
 {t' & {X & (trans t' = trans t) * typing Σ Γ t' X * PCUICArityRaise.Raise Σ Γ X A *
   graph body (untyped_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}}.
Proof.
 destruct (source_infer_total _ _ _ translated t Γ A typed)
   as [t' [X [[[same typedX] raised] derivation]]].
 exists t', X. split; [split; [split; [exact same|exact typedX]|exact raised]|]. apply transfer_local. exact derivation.
Qed.

Lemma sort_total Γ A s (typed : typing Σ Γ A (tSort s)) :
 {A' & {s' & (trans A' = trans A) * typing Σ Γ A' (tSort s') * leq_sort (global_ext_constraints Σ) s' s *
   graph body (untyped_local (request_sort (trans_local Γ) (trans A))) (Some s')}}.
Proof.
 destruct (source_sort_total _ _ _ translated _ _ _ typed)
   as [A' [s' [[[same sorted] below] derivation]]].
 exists A', s'. split; [split; [split; [exact same|exact sorted]|exact below]|]. apply transfer_local. exact derivation.
Qed.

(** The size of a normal form ignoring its lifts. Normal forms that agree
    compare their annotations up to lifts ([el_gen]), so they have the same
    lift free size (TO_REVIEW note 80). *)
Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma nf_core_size_pos n : 0 < nf_core_size n.
Proof.
 induction n; cbn [PCUICNormalCoreSize.nf_core_size]; lia.
Qed.

Lemma normal_form_eqb_size phi x y : normal_form_eqb phi x y = true -> nf_core_size x = nf_core_size y.
Proof. exact (PCUICNormalCoreSize.nested_nf_eqb_core_size phi x y). Qed.

(** ** Tasks and their order *)

(** A task compares two operands in one context. Their types need not be
    the same: after a head agreement the arguments' types are convertible
    but distinct, and two types may live at distinct sorts. A task carries
    the left operand's certificate only: the right operand's is re-obtained
    where needed (5.2), and so is a child's left certificate when the
    algorithm descends in a context that differs from the certificate's
    (a lambda's own domain instead of its type's). Normal forms agree across
    convertible contexts (joint_comparison_induction), so the measure is the
    size of the left operand's normal form. *)
Inductive untyped_task : Type :=
 | utask_values Γ t (u : term) A (A' : term) s (s' : sort) n nA (certL : C.deep_normal Σ Γ t n A nA s).

Definition task_size (x : untyped_task) : nat :=
 match x with
 | utask_values _ _ _ _ _ _ _ n _ _ => nf_core_size n
 end.

Definition task_lt (child parent : untyped_task) : Prop := task_size child < task_size parent.

Lemma task_lt_wf : well_founded task_lt.
Proof. exact (Wf_nat.well_founded_ltof _ task_size). Qed.

(** ** Progress *)

(** What a completed comparison establishes (TO_REVIEW note 80): an
    accepted pair is joined up to erasure, and a pair is accepted when it is
    so joined or when it is a pair of types related by a chain.  Two types at
    distinct sorts need not be convertible at either type, so the join, not
    a conversion at the left type, is the internal specification. *)
Definition untyped_related Γ t u : Type :=
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u +
 (∑ s s', typing Σ Γ t (tSort s) × typing Σ Γ u (tSort s') × ∥ PCUICConversionChain.Chain Σ Γ t u ∥).

(** Semantic entry contracts are proved for each execution policy. *)
Class untyped_execution_correct := {
  execution_sound : forall q v, graph body q v ->
    sound_request (Σ := Σ) (declarations := declarations) q v;
  execution_enter : forall Γ t u A A' answer,
    typing Σ Γ t A -> typing Σ Γ u A' -> lazy_delta_base_types Σ Γ A A' ->
    orec_returns body (Untyped.conv_step declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) ->
    (untyped_related Γ t u -> answer = true) ->
    graph body (untyped_conv (trans_local Γ) (trans t) (trans u)) (Some answer)
}.

Definition value_progress Γ t u (A : term) : Prop :=
 exists answer, graph body (untyped_conv (trans_local Γ) (trans t) (trans u)) (Some answer) /\
   (answer = true -> untyped_convertible (Σ := Σ) Γ t u) /\ (untyped_related Γ t u -> answer = true).

Definition task_progress (x : untyped_task) : Prop :=
 match x with
 | utask_values Γ t u A A' s s' _ _ _ =>
   typing Σ Γ t A -> typing Σ Γ u A' -> typing Σ Γ A (tSort s) -> typing Σ Γ A' (tSort s') ->
   lazy_delta_base_types Σ Γ A A' -> value_progress Γ t u A
 end.

Record untyped_completeness_obligations := {
 obligation_values : forall Γ t u A A' s s' n nA (certL : C.deep_normal Σ Γ t n A nA s),
   (forall child, task_lt child (utask_values Γ t u A A' s s' n nA certL) -> task_progress child) ->
   typing Σ Γ t A -> typing Σ Γ u A' -> typing Σ Γ A (tSort s) -> typing Σ Γ A' (tSort s') ->
   lazy_delta_base_types Σ Γ A A' -> value_progress Γ t u A }.

Theorem untyped_progress (co : untyped_completeness_obligations) : forall x, task_progress x.
Proof.
 apply (well_founded_induction task_lt_wf).
 intros [Γ t u A A' s s' n nA certL] earlier.
 exact (co.(obligation_values) _ _ _ _ _ _ _ _ _ certL earlier).
Qed.

(** Completeness: on two typed operands the checker is defined and agrees
    with the specification. *)
Theorem untyped_engine_complete (co : untyped_completeness_obligations) Γ t u A s
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer, computational_pfix body (untyped_conv (trans_local Γ) (trans t) (trans u)) ↦ Some answer /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥).
Proof.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s left sorted) as [nA [n certL]].
 destruct (untyped_progress co (utask_values Γ t u A A s s n nA certL)
   left right sorted sorted (inl (PCUICConversionChain.chain_nil _ _ _))) as [answer [derivation [sound complete]]].
 exists answer. split; [exact (proj1 (computational_pfix_graph_iff body _ _) derivation)|split].
 - intro yes. exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
     wfΣ hInj hHeads hNorm hComparison
     (sound yes A A left right (inl (inl (PCUICConversionChain.chain_nil _ _ _)))) left right (PCUICConversionChain.chain_nil _ _ _)).
 - intros [conv]. apply complete. left. exact (conversion_join wfΣ conv).
Qed.
End Completeness.
