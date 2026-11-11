From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the one-context checker (TO_REVIEW.md, section 5.3).
    The property carried through the call graph: an accepted comparison of two
    terms typed in the same context at convertible types is a conversion of the
    specification, a weak head normal form is a reduct, an inferred type is a
    type and an inferred sort is a sort. The per-request obligations are
    collected in [untyped_soundness_obligations]; [untyped_sound] derives the
    theorem from them by induction over the graph. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionSplitNeutrals.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts TemplateConversionSplitNeutrals.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionSimulations.TemplateConversionSpine.
Set Default Goal Selector "!".

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Let body := Untyped.step declarations universes.

(** Unlike [template_heterogeneous_conversion], the operands' types are
    assumed related: proof irrelevance is decided before any descent, so two
    proofs of different propositions must not be related. Two types are
    compared whatever their sorts (the domains of two convertible products
    may live in different sorts, a lift moving one of them up); a type is
    never a proof. The property carried through the recursion is the
    lift-insensitive join of the split checker (TO_REVIEW note 75): each side
    converts, at its own type, to a term with the same erasure. Once the
    types are chain related, [template_erased_join_conversion] turns the join
    into a conversion at the left type. *)
Definition comparable_types Γ A B : Type :=
 PCUICConversionChain.Chain Σ Γ A B
 + (∑ s s', (A = tSort s) * (B = tSort s')).

Definition untyped_convertible Γ t u : Prop :=
 forall A B, typing Σ Γ t A -> typing Σ Γ u B -> comparable_types Γ A B ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.

(** A typed conversion gives an erased join. Conversion between type
    codes at a sort also gives a [Chain] step, as [comparable_conv] records. *)
Lemma conversion_join {Γ t u A} : convSpec0 typing Σ Γ  t u A ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
 intros c A' B' left right. apply sq. exists u, u. split; [|split].
 - exact (PCUICNormalSound.conversion_retype wfΣ c left).
 - exact (conv_Refl typing Σ Γ  u B' right).
 - reflexivity.
Qed.

Definition comparable_conv {Γ A B s} (c : convSpec0 typing Σ Γ  A B (tSort s)) :
 comparable_types Γ A B :=
 inl (PCUICConversionChain.chain_cons (s; c) (PCUICConversionChain.chain_nil _ _ _)).

Definition comparison_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 untyped_convertible Γ t u.

(** Neutral comparisons carry the stronger property of
    [template_heterogeneous_conversion]: a rigid head fixes the type, so no
    assumption on the operands' types is needed. The arguments of an
    application are compared under [comparison_sound]; their types are
    convertible by injectivity of products once the heads are. The property
    is stated below the lifts, which [trans] erases: a lifted neutral and its
    unlifted core have different types. *)
Definition neutral_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 template_heterogeneous_conversion Σ Γ (strip_up t) (strip_up u).

(** A heterogeneous conversion below the lifts is a join of the lifted terms. *)
Lemma heterogeneous_join {Γ t u} :
 template_heterogeneous_conversion Σ Γ (strip_up t) (strip_up u) ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
 intro h.
 enough (j : TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t (strip_up u))
   by exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_strip_up_right wfΣ u j).
 induction t; cbn [strip_up] in h |- *;
   try (intros A B left right; destruct (h A B left right) as [c]; exact (conversion_join c A B left right)).
 exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_up_left wfΣ (IHt h)).
Qed.

(** Weak head normalisation is only asked of terms whose type's sort is not
    [SProp]: the proof check comes first. *)
Definition whnf_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A s, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 forall w, r = Some w -> ∥ ∑ t0, (trans t0 = w) × convSpec0 typing Σ Γ  t t0 A ∥.

Definition infer_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A ->
 forall X, r = Some X -> ∥ ∑ t0 X0, (trans t0 = trans t) × typing Σ Γ t0 X0 × (trans X0 = X) ×
   PCUICArityRaise.Raise Σ Γ X0 A ∥.

Definition sort_sound Γ' A' (r : option sort) : Prop :=
 forall Γ A s0, Γ' = trans_local Γ -> A' = trans A -> typing Σ Γ A (tSort s0) ->
 forall s, r = Some s -> ∥ ∑ A0, (trans A0 = trans A) × typing Σ Γ A0 (tSort s) ×
   leq_sort (global_ext_constraints Σ) s s0 ∥.

Local Abbreviation split := (@template_split_body declarations universes backend).

(** The local requests carry the split checker's graph: on them this checker
    runs the split checker's own steps, with the single context on both
    sides, so their verdicts are the split checker's. *)
Definition sound_request (q : untyped_request) : untyped_response q -> Prop :=
 match q return untyped_response q -> Prop with
 | untyped_conv Γ t u => comparison_sound Γ t u
 | untyped_neutral Γ t u => neutral_sound Γ t u
 | untyped_local (request_whnf Γ t) => fun r => graph split (split_local (request_whnf Γ t)) r /\ whnf_sound Γ t r
 | untyped_local (request_infer Γ t) => fun r => graph split (split_local (request_infer Γ t)) r /\ infer_sound Γ t r
 | untyped_local (request_sort Γ A) => fun r => graph split (split_local (request_sort Γ A)) r /\ sort_sound Γ A r
 | untyped_local (request_compare Γ A s t u) => fun r => graph split (split_local (request_compare Γ A s t u)) r
 | untyped_local (request_neutral Γ t u) => fun r => graph split (split_local (request_neutral Γ t u)) r
 | untyped_split q => fun r => graph split q r
 end.

Local Abbreviation under := (returns_under declarations universes sound_request).

(** An execution of an imported split tree is a derivation of the split
    graph: the children are split requests, which carry their graph. *)
Lemma split_import_graph a (tree : orec template_split_request template_split_response (template_split_response a)) r :
 under (untyped_split_import tree) r -> orec_graph split tree r.
Proof.
 revert r. induction tree as [x|P k ih|q k ih]; intros r execution; cbn [untyped_split_import] in execution.
 - apply under_ret_inv in execution. subst r. constructor.
 - depelim execution. apply (grd_graph _ _ _ _ h). exact (ih _ _ execution).
 - destruct q; try match goal with q' : template_request |- _ => destruct q' end;
     cbn [split_rec]; depelim execution;
     match goal with h : sound_request _ _ |- _ => cbn [sound_request] in h;
       (eapply rec_graph; [first [exact h|exact (proj1 h)]|exact (ih _ _ execution)]) end.
Qed.


(** The remaining per-step obligations: the local requests' soundness, read
    off the split checker's graph, and this checker's two comparison steps. *)
Record untyped_soundness_obligations := {
 obligation_whnf : forall Γ t r, graph split (split_local (request_whnf Γ t)) r -> whnf_sound Γ t r;
 obligation_infer : forall Γ t r, graph split (split_local (request_infer Γ t)) r -> infer_sound Γ t r;
 obligation_sort : forall Γ A r, graph split (split_local (request_sort Γ A)) r -> sort_sound Γ A r;
 obligation_conv : forall Γ t u r,
   under (Untyped.conv_step declarations universes Γ t u) r -> comparison_sound Γ t u r;
 obligation_neutral : forall Γ t u r,
   under (Untyped.neutral_step declarations universes Γ t u) r -> neutral_sound Γ t u r }.

Lemma untyped_step_sound (ob : untyped_soundness_obligations) q r :
 under (body q) r -> sound_request q r.
Proof.
 destruct q as [[Γ t|Γ t|Γ A|Γ A s t u|Γ t u]|q|Γ t u|Γ t u]; cbn [body Untyped.step]; intro execution.
 - pose proof (derivation := split_import_graph (split_local (request_whnf Γ t)) _ _ execution). split; [exact derivation|].
   exact (ob.(obligation_whnf) Γ t r derivation).
 - pose proof (derivation := split_import_graph (split_local (request_infer Γ t)) _ _ execution). split; [exact derivation|].
   exact (ob.(obligation_infer) Γ t r derivation).
 - pose proof (derivation := split_import_graph (split_local (request_sort Γ A)) _ _ execution). split; [exact derivation|].
   exact (ob.(obligation_sort) Γ A r derivation).
 - exact (split_import_graph (split_local (request_compare Γ A s t u)) _ _ execution).
 - exact (split_import_graph (split_local (request_neutral Γ t u)) _ _ execution).
 - exact (split_import_graph q _ _ execution).
 - exact (ob.(obligation_conv) Γ t u r execution).
 - exact (ob.(obligation_neutral) Γ t u r execution).
Qed.

Theorem untyped_sound (ob : untyped_soundness_obligations) Γ t u :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible Γ t u.
Proof.
 unfold untyped_reference_conversion, untyped_run. intros [defined computed].
 pose proof (execution := computational_pfix_graph (Untyped.step declarations universes) _ defined).
 rewrite (computed defined) in execution.
 exact (untyped_graph_ind declarations universes sound_request (untyped_step_sound ob) _ _ execution
   eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.

(** At chain related types the join is a conversion at the left type. *)
Lemma untyped_convertible_conversion
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) {Γ t u A B} :
 untyped_convertible Γ t u -> typing Σ Γ t A -> typing Σ Γ u B -> PCUICConversionChain.Chain Σ Γ A B ->
 ∥ convSpec0 typing Σ Γ  t u A ∥.
Proof.
 intros h left right ch.
 exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
   wfΣ hInj hHeads hNorm hComparison (h A B left right (inl ch)) left right ch).
Qed.

(** ** Discharged pieces *)

(** The syntactic shortcut is sound without any typing assumption on the pair. *)
Lemma shortcut_sound Γ' t' u' :
 template_partial_shortcut t' u' = true -> comparison_sound Γ' t' u' (Some true).
Proof.
 intros accepted _ Γ t u -> -> -> A B left right _.
 exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
   wfΣ hInj hNorm t u Γ Γ accepted).
Qed.
End Soundness.
