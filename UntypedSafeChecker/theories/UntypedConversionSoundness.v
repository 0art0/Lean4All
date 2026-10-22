(* Distributed under the terms of the MIT license. *)
(** Soundness of the one-context checker (TO_REVIEW.md, section 5.3).
    The property carried through the call graph: an accepted comparison of two
    terms typed in the same context at convertible types is a conversion of the
    specification, a weak head normal form is a reduct, an inferred type is a
    type and an inferred sort is a sort. The per-request obligations are
    collected in [untyped_soundness_obligations]; [untyped_sound] derives the
    theorem from them by induction over the graph. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionSimulations TemplateConversionSplitNeutrals PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph.
From Partial Require Import Util Partial PFix.
Import TemplateConversionSimulations.TemplateConversionSpine.
Set Default Goal Selector "!".

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := Untyped.step declarations universes.

(** Unlike [template_heterogeneous_conversion], the operands' types are
    assumed convertible: proof irrelevance is decided before any descent, so
    two proofs of different propositions must not be related. Two types are
    compared whatever their sorts (the domains of two convertible products
    may live in different sorts); a type is never a proof. *)
Definition comparable_types Γ A B : Type :=
 (∑ s, cumulSpec0 typing Σ Γ Conv A B (tSort s))
 + (∑ s s', (A = tSort s) * (B = tSort s')).

Definition untyped_convertible Γ t u : Prop :=
 forall A B, typing Σ Γ t A -> typing Σ Γ u B -> comparable_types Γ A B ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Definition comparison_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 untyped_convertible Γ t u.

(** Neutral comparisons carry the stronger property of
    [template_heterogeneous_conversion]: a rigid head fixes the type, so no
    assumption on the operands' types is needed. The arguments of an
    application are compared under [comparison_sound]; their types are
    convertible by injectivity of products once the heads are. *)
Definition neutral_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 template_heterogeneous_conversion Σ Γ t u.

Definition whnf_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A ->
 forall w, r = Some w -> ∥ ∑ t0, (trans t0 = w) × cumulSpec0 typing Σ Γ Conv t t0 A ∥.

Definition infer_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A ->
 forall X, r = Some X -> ∥ ∑ X0, (trans X0 = X) × typing Σ Γ t X0 ∥.

Definition sort_sound Γ' A' (r : option sort) : Prop :=
 forall Γ A T, Γ' = trans_local Γ -> A' = trans A -> typing Σ Γ A T ->
 forall s, r = Some s -> ∥ typing Σ Γ A (tSort s) ∥.

Definition sound_request (q : untyped_request) : untyped_response q -> Prop :=
 match q return untyped_response q -> Prop with
 | untyped_conv Γ t u | untyped_local (request_compare Γ _ _ t u) => comparison_sound Γ t u
 | untyped_neutral Γ t u | untyped_local (request_neutral Γ t u) => neutral_sound Γ t u
 | untyped_local (request_whnf Γ t) => whnf_sound Γ t
 | untyped_local (request_infer Γ t) => infer_sound Γ t
 | untyped_local (request_sort Γ A) => sort_sound Γ A
 end.

Local Abbreviation under := (returns_under declarations universes sound_request).

(** The remaining per-step obligations; each is discharged by a lemma of the
    form [under (step q) r -> sound_request q r]. *)
Record untyped_soundness_obligations := {
 obligation_whnf : forall Γ t r,
   under (untyped_import (TemplatePartial.step declarations universes (request_whnf Γ t))) r ->
   whnf_sound Γ t r;
 obligation_infer : forall Γ t r,
   under (untyped_import (TemplatePartial.step declarations universes (request_infer Γ t))) r ->
   infer_sound Γ t r;
 obligation_sort : forall Γ A r,
   under (untyped_import (TemplatePartial.step declarations universes (request_sort Γ A))) r ->
   sort_sound Γ A r;
 obligation_conv : forall Γ t u r,
   under (Untyped.conv_step declarations universes Γ t u) r -> comparison_sound Γ t u r;
 obligation_neutral : forall Γ t u r,
   under (Untyped.neutral_step declarations universes Γ t u) r -> neutral_sound Γ t u r }.

Lemma untyped_step_sound (ob : untyped_soundness_obligations) q r :
 under (body q) r -> sound_request q r.
Proof.
 destruct q as [[Γ t|Γ t|Γ A|Γ A s t u|Γ t u]|Γ t u|Γ t u]; cbn [body Untyped.step].
 - exact (ob.(obligation_whnf) Γ t r).
 - exact (ob.(obligation_infer) Γ t r).
 - exact (ob.(obligation_sort) Γ A r).
 - exact (ob.(obligation_conv) Γ t u r).
 - exact (ob.(obligation_neutral) Γ t u r).
 - exact (ob.(obligation_conv) Γ t u r).
 - exact (ob.(obligation_neutral) Γ t u r).
Qed.

Theorem untyped_sound (ob : untyped_soundness_obligations) Γ t u :
 untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible Γ t u.
Proof.
 unfold untyped_conversion, untyped_run. intros [defined computed].
 pose proof (execution := computational_pfix_graph (Untyped.step declarations universes) _ defined).
 rewrite (computed defined) in execution.
 exact (untyped_graph_ind declarations universes sound_request (untyped_step_sound ob) _ _ execution
   eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.

(** ** Discharged pieces *)

(** The syntactic shortcut is sound without any typing assumption on the pair. *)
Lemma shortcut_sound Γ' t' u' :
 template_partial_shortcut t' u' = true -> comparison_sound Γ' t' u' (Some true).
Proof.
 intros accepted _ Γ t u -> -> -> A B left right _.
 exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
   wfΣ hInj hNorm t u Γ accepted A B left right).
Qed.
End Soundness.
