From MetaRocq.UntypedSafeChecker Require Import UntypedNativeBytes.
(* Distributed under the terms of the MIT license. *)
(** Typed operational contracts shared by direct checking over completed
    environments and environments with pending inductive signatures. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.UntypedSafeChecker Require UntypedConversionSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitNeutrals.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionEnvironmentModel
  TemplateConversionSplitTotality TemplateStaged
  TemplateConversionSplitInferred TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionLazyDeltaBackend TemplateConversionLazyDeltaInferred.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICNormalSound PCUICErasureNormalDeterminism PCUICRaiseJoin PCUICChainCollapse.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionGlobalSoundness
  TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal TemplateConversionTwoContextsInferredTotal.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition infer_template_backend_conversion_reference declarations universes
    `{backend : template_split_driver declarations universes} Γ t u : partial (option bool) :=
  infer_template_conversion_with (template_backend_run declarations universes) Γ t u.

(** Try matching constant applications before the reference comparison exposes
    their bodies. A failed argument probe resumes the original backend. *)
Definition infer_template_backend_argument_conversion declarations universes
    `{backend : template_split_driver declarations universes} Γ t u : partial (option bool) :=
  TemplateLazyDeltaBackend.compare
    (@infer_template_backend_conversion_reference declarations universes backend)
    declarations universes Γ t u.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaHeights TemplateConversionDeltaHeightCorrectness.
Definition infer_template_backend_conversion_frontend declarations universes
    `{backend : template_split_driver declarations universes} Γ t u : partial (option bool) :=
  TemplateLazyDeltaBackend.compare
    (TemplateDeltaHeights.compare
      (@infer_template_backend_argument_conversion declarations universes backend) declarations)
    declarations universes Γ t u.

From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedSource
  UntypedOpaqueConversion UntypedOpaqueCorrectness.

(** Ordinary completed and staged environments first compare arguments with
    marked definitions opaque, retaining unrestricted one-context fallback. Certified arithmetic drivers retain direct access to the split
    execution oracle, whose execution policy carries the shortcut refinements. *)
Definition infer_template_backend_conversion declarations universes
    `{backend : template_split_driver declarations universes} Γ t u : partial (option bool) :=
  if template_backend_prefer_split then
    infer_template_backend_conversion_reference declarations universes Γ t u
  else @native_opaque_conversion declarations universes backend Γ t u.

(** Cumulativity probes conversion before exposing heads at every recursive
    call. Domain and terminal comparisons use the production comparator. *)
Definition direct_cumul_run declarations universes
    `{backend : template_split_driver declarations universes}
    (q : template_split_request) : partial (template_split_response q) :=
  match q as q0 return partial (template_split_response q0) with
  | split_local request => template_backend_run declarations universes (split_local request)
  | split_compare Γ _ _ _ _ _ t u =>
      infer_template_backend_conversion declarations universes Γ t u
  | split_neutral Γ Δ t u =>
      template_backend_run declarations universes (split_neutral Γ Δ t u)
  end.

Definition direct_backend_cumul declarations universes
    `{backend : template_split_driver declarations universes} Γ B A :=
  if eqb_template_term B A then p_ret (Some (Some cumul_conv))
  else template_cumul_policy_with universes (@direct_cumul_run declarations universes backend) true Γ B A.

Section DirectCumulContract.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 (backend : template_split_backend declarations (template_universes Σ)).
Context (heads : forall Γ A s, typing Σ Γ A (tSort s) ->
 exists H, @template_backend_run declarations (template_universes Σ) backend
   (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
   ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ A H (tSort s) *
      TypingCertificates.whnf Σ Γ H ∥).
Context (types : forall Γ X Y a b,
 typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
 exists answer, @infer_template_backend_conversion declarations (template_universes Σ) backend
   (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
Import PCUICConversionChain PCUICErasureNormalDeterminism PCUICRaiseJoin PCUICChainCollapse.

Lemma direct_cumul_head Γ X s (typed : Σ ⨾ Γ ⊢ X : tSort s) :
 ∥∑ H sH, (@direct_cumul_run declarations (template_universes Σ) backend
   (split_local (request_whnf (trans_local Γ) (trans X))) ↦ Some (trans H)) ×
   Σ ⨾ Γ ⊢ H : tSort sH × TypingCertificates.whnf Σ Γ H × not_up H × Chain Σ Γ X H∥.
Proof.
 destruct (heads Γ X s typed) as [H0 [computed [[[h0 conv0] wh0]]]].
 pose proof (chain_cons (s; conv0) (chain_nil Σ Γ H0)) as ch0.
 destruct (lift_core_typing h0) as [s1 h1].
 destruct (whnf_lift_core wh0) as [wh1 nu1].
 assert (unlifted : not_up (lift_core H0)).
 { eapply PCUICErasureNormalDeterminism.not_up_of_type; try eassumption.
   destruct (lift_core H0); cbn in nu1 |- *; try exact I; discriminate. }
 apply sq. exists (lift_core H0), s1. split; [|split; [exact h1|split; [exact wh1|split; [exact unlifted|]]]].
 - rewrite trans_lift_core. exact computed.
 - exact (chain_trans ch0 (lift_core_chain h0)).
Qed.

Lemma direct_cumul_types Γ X Y a b (hX : Σ ⨾ Γ ⊢ X : tSort a)
 (hY : Σ ⨾ Γ ⊢ Y : tSort b) :
 exists answer, template_types_conv (@direct_cumul_run declarations (template_universes Σ) backend)
   (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
   (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof. exact (types Γ X Y a b hX hY). Qed.

Lemma direct_cumul_complete Γ X A sX sA :
 Σ ⨾ Γ ⊢ X : tSort sX -> Σ ⨾ Γ ⊢ A : tSort sA -> PCUICArityRaise.Raise Σ Γ X A ->
 exists plan, @direct_backend_cumul declarations (template_universes Σ) backend
   (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan).
Proof.
 unfold direct_backend_cumul.
 destruct (eqb_template_term (trans X) (trans A)).
 - intros. exists cumul_conv. apply hasdef_ret.
 - exact (template_cumul_certified_complete wfΣ hInj hNorm true
   (@direct_cumul_run declarations (template_universes Σ) backend)
   direct_cumul_head direct_cumul_types Γ X A sX sA).
Qed.

Lemma direct_cumul_total Γ X A sX sA :
 Σ ⨾ Γ ⊢ X : tSort sX -> Σ ⨾ Γ ⊢ A : tSort sA ->
 exists r, @direct_backend_cumul declarations (template_universes Σ) backend
   (trans_local Γ) (trans X) (trans A) ↦ Some r.
Proof.
 unfold direct_backend_cumul.
 destruct (eqb_template_term (trans X) (trans A)).
 - intros. exists (Some cumul_conv). apply hasdef_ret.
 - exact (template_cumul_certified_total wfΣ hInj hNorm true
   (@direct_cumul_run declarations (template_universes Σ) backend)
   direct_cumul_head direct_cumul_types Γ X A sX sA).
Qed.

Lemma direct_cumul_sound Γ B A sB sA plan
 (hB : Σ ⨾ Γ ⊢ B : tSort sB) (hA : Σ ⨾ Γ ⊢ A : tSort sA)
 (computed : @direct_backend_cumul declarations (template_universes Σ) backend
   (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan)) :
 TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan.
Proof.
 unfold direct_backend_cumul in computed.
 destruct (eqb_template_term (trans B) (trans A)) eqn:equal in computed.
 { destruct computed as [defined returned]. specialize (returned defined).
   change (Some (Some cumul_conv) = Some (Some plan)) in returned.
   assert (plan = cumul_conv) by congruence. subst plan.
   assert (shortcut : template_partial_shortcut (trans B) (trans A) = true).
   { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in equal.
     rw equal. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive. }
   pose proof (chain := UntypedConversionSoundness.shortcut_sound wfΣ hInj hHeads hNorm hComparison
     _ _ _ shortcut eq_refl Γ B A eq_refl eq_refl eq_refl
     (tSort sB) (tSort sA) hB hA (inl (inr (sB;sA;(eq_refl,eq_refl))))).
   exact (TemplateConversionCumulSound.cumul_conv_leaf chain). }
 refine (TemplateConversionCumulSound.template_cumul_policy_sound wfΣ hNorm hInj hComparison
   (@direct_cumul_run declarations (template_universes Σ) backend) _ _ true hB hA computed).
 - intros Γ0 A0 a typed.
   destruct (heads Γ0 A0 a typed) as [H [head_computed [[[hH converted] normal]]]].
   exists H. split; [exact head_computed|]. apply sq. now split.
 - intros Γ0 B0 A0 b a hb ha accepted.
   change (@infer_template_backend_conversion declarations (template_universes Σ) backend
     (trans_local Γ0) (trans B0) (trans A0) ↦ Some true) in accepted.
   destruct (types Γ0 B0 A0 b a hb ha) as [answer [result agrees]].
   apply agrees. destruct result as [d result], accepted as [_ accepts].
   specialize (result d). specialize (accepts d). congruence.
Qed.
End DirectCumulContract.

Class direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    declarations (backend : template_split_backend declarations (template_universes Σ)) : Prop := {
  direct_model_head_complete : forall Γ A s, typing Σ Γ A (tSort s) ->
    exists H,
      @template_backend_run declarations (template_universes Σ) backend
        (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
      ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ  A H (tSort s) *
        TypingCertificates.whnf Σ Γ H ∥;
  direct_model_conversion_total : forall Γ t u A s,
    ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    exists answer,
      @infer_template_backend_conversion declarations (template_universes Σ) backend
        (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥);
  (** Two types of possibly different sorts, compared up to a chain (an inferred type
      against an expected one, until the Cumul check of note 46 replaces it). *)
  direct_model_types_total : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer,
      @infer_template_backend_conversion declarations (template_universes Σ) backend
        (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥);
  (** The Cumul comparison of a declaration's top level check (note 63):
      it accepts every raise, and an accepted plan means the inferred type
      is raised into the expected one. *)
  direct_model_conv_complete : forall Γ X A sX sA,
    typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> PCUICArityRaise.Raise Σ Γ X A ->
    exists plan, @direct_backend_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan);
  direct_model_conv_total : forall Γ X A sX sA,
    typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
    exists r, @direct_backend_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans X) (trans A) ↦ Some r;
  direct_model_conv_sound : forall Γ B A sB sA plan,
    typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
    @direct_backend_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan) ->
    TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan;
  (** Uniformity workers use the raw request runner. Retain its conversion
      contract alongside the optimized term-checking entry point. *)
  direct_model_reference_conversion_total : forall Γ t u A s,
    ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    exists answer,
      @infer_template_backend_conversion_reference declarations (template_universes Σ) backend
        (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)
}.

Lemma direct_model_head_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations backend} (conversion : direct_conversion_contract Σ declarations backend)
    Γ A s (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists H,
    @template_backend_run declarations (template_universes Σ) backend
      (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
    ∥ (Σ ⨾ Γ ⊢ H : tSort s) * (Σ ⨾ Γ ⊢ A ≡ H : tSort s) ∥.
Proof.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ A s sorted)
    as [H [computed [[[typed converted] normal]]]].
  exists H. split; [exact computed|]. apply sq. now split.
Qed.

Lemma direct_model_conversion_iff {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations backend} (conversion : direct_conversion_contract Σ declarations backend)
    {Γ t u A s} (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
    (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
  @infer_template_backend_conversion declarations (template_universes Σ) backend
    (trans_local Γ) (trans t) (trans u) ↦ Some true <->
  ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Proof.
  destruct (@direct_model_conversion_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
    left right sorted) as [answer [computed correct]].
  split.
  - intro accepted. apply correct. assert (same : Some answer = Some true).
    { destruct computed as [h hx], accepted as [_ hy]. rw -(hx h). exact (hy h). }
    now injection same.
  - intro converted. apply correct in converted. now subst answer.
Qed.

Definition completed_direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations):
  direct_conversion_contract Σ declarations
    (template_completed_backend declarations (template_universes Σ)).
Proof.
  assert (heads : forall Γ A s, typing Σ Γ A (tSort s) ->
    exists H, @template_backend_run declarations (template_universes Σ) (template_completed_backend declarations (template_universes Σ))
      (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
      ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ A H (tSort s) *
        TypingCertificates.whnf Σ Γ H ∥).
  { intros Γ A s typed.
    destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
      as [H [[converted normal] computed]].
    exists H. split.
    + exact (template_split_graph_value _ _ _ _ computed).
    + apply sq. split; [split; [|exact converted]|exact normal].
      exact (conv_typing wfΣ _  _ _ _ converted).2. }
  assert (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer, @infer_template_backend_conversion declarations (template_universes Σ) (template_completed_backend declarations (template_universes Σ))
      (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
  { intros Γ X Y a b hX hY.
    change (exists answer, native_opaque_conversion declarations (template_universes Σ)
       (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
       (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
    exact (UntypedNativeBytes.native_opaque_types_complete wfΣ hInj hHeads hNorm hComparison
      (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated) Γ X Y a b hX hY). }
  constructor.
  - exact heads.
  - intros Γ t u A s [left] [right] [sorted].
    change (exists answer, native_opaque_conversion declarations (template_universes Σ)
       (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
       (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).
    exact (UntypedNativeBytes.native_opaque_complete wfΣ hInj hHeads hNorm hComparison
      (completed_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated) Γ t u A s left right sorted).
  - exact types.
  - exact (direct_cumul_complete wfΣ hInj hNorm declarations (template_completed_backend declarations (template_universes Σ)) heads types).
  - exact (direct_cumul_total wfΣ hInj hNorm declarations (template_completed_backend declarations (template_universes Σ)) heads types).
  - exact (direct_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations (template_completed_backend declarations (template_universes Σ)) heads types).
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison
      translated left right sorted).
Qed.

Definition staged_direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds):
  direct_conversion_contract Σ (staged_completed_view ds)
    (staged_split_backend ds (template_universes Σ)).
Proof.
  assert (heads : forall Γ A s, typing Σ Γ A (tSort s) ->
    exists H, @template_backend_run (staged_completed_view ds) (template_universes Σ) (staged_split_backend ds (template_universes Σ))
      (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
      ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ A H (tSort s) *
        TypingCertificates.whnf Σ Γ H ∥).
  { intros Γ A s typed.
    destruct (staged_type_head_total wfΣ hInj hHeads hNorm hComparison ds translated Γ A s typed)
      as [H [[converted normal] computed]].
    exists H. split.
    + exact (staged_split_graph_value _ _ _ _ computed).
    + apply sq. split; [split; [|exact converted]|exact normal].
      exact (conv_typing wfΣ _  _ _ _ converted).2. }
  assert (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer, @infer_template_backend_conversion (staged_completed_view ds) (template_universes Σ) (staged_split_backend ds (template_universes Σ))
      (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
  { intros Γ X Y a b hX hY.
    exact (UntypedNativeBytes.native_opaque_types_complete wfΣ hInj hHeads hNorm hComparison
      (staged_untyped_source wfΣ hInj hHeads hNorm hComparison ds translated) Γ X Y a b hX hY). }
  constructor.
  - exact heads.
  - intros Γ t u A s [left] [right] [sorted].
    exact (UntypedNativeBytes.native_opaque_complete wfΣ hInj hHeads hNorm hComparison
      (staged_untyped_source wfΣ hInj hHeads hNorm hComparison ds translated) Γ t u A s left right sorted).
  - exact types.
  - exact (direct_cumul_complete wfΣ hInj hNorm (staged_completed_view ds) (staged_split_backend ds (template_universes Σ)) heads types).
  - exact (direct_cumul_total wfΣ hInj hNorm (staged_completed_view ds) (staged_split_backend ds (template_universes Σ)) heads types).
  - exact (direct_cumul_sound wfΣ hInj hHeads hNorm hComparison (staged_completed_view ds) (staged_split_backend ds (template_universes Σ)) heads types).
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_staged_total wfΣ hInj hHeads hNorm hComparison
      ds translated left right sorted).
Qed.

(** Reading an inductive signature does not confer constructor or elimination
    capabilities. Completed lookups retain their separate reflection proof. *)
Class direct_signature_backend (declarations : Ast.Env.global_declarations) := {
  direct_signature_lookup : inductive -> option (template_mutual_signature * template_inductive_signature)
}.
Arguments direct_signature_lookup {declarations direct_signature_backend} _.

#[global] Instance completed_direct_signatures declarations : direct_signature_backend declarations | 100 := {
  direct_signature_lookup := fun ind => option_map
    (fun pair => (completed_mutual_signature pair.1, completed_inductive_signature pair.2))
    (template_inductive declarations ind)
}.

Definition staged_direct_signatures ds : direct_signature_backend (staged_completed_view ds) := {|
  direct_signature_lookup := staged_signature ds
|}.

Class direct_environment_contract {cf : checker_flags} (Σ : global_env_ext)
    declarations (signatures : direct_signature_backend declarations) : Prop := {
  direct_environment_view : template_environment_view Σ declarations;
  direct_completed_reflection : forall kn raw, template_lookup declarations kn = Some raw ->
    exists d, lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d /\
      trans_global_decl kn d = Some raw;
  direct_signature_forward : forall ind md id, declared_inductive Σ ind md id ->
    @direct_signature_lookup declarations signatures ind =
      Some (trans_mutual_signature md, trans_inductive_signature id);
  direct_signature_reflection : forall ind sm sb,
    @direct_signature_lookup declarations signatures ind = Some (sm, sb) ->
    exists md id, declared_inductive Σ ind md id /\
      sm = trans_mutual_signature md /\ sb = trans_inductive_signature id
}.

Lemma completed_direct_signature_lookup declarations ind :
  @direct_signature_lookup declarations (completed_direct_signatures declarations) ind =
    staged_signature (stage_completed declarations) ind.
Proof.
  cbn [direct_signature_lookup completed_direct_signatures].
  rewrite staged_signature_exact. unfold staged_signature_reference. rw staged_lookup_completed.
  unfold template_inductive. destruct (template_lookup declarations ind.(inductive_mind)) as [[cb|md]|];
    try reflexivity.
  cbn. rw nth_error_map.
  destruct (nth_error md.(Ast.Env.ind_bodies) ind.(inductive_ind)); reflexivity.
Qed.

Definition staged_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds) :
  direct_environment_contract Σ (staged_completed_view ds) (staged_direct_signatures ds).
Proof.
  constructor.
  - exact (staged_environment_view wfΣ ds translated).
  - intros kn raw found. rw staged_completed_view_lookup in found.
    exact (staged_completed_lookup_translation _ _ _ _ translated found).
  - intros ind md id declared.
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exact (staged_signature_translation _ _ _ _ _ translated global position).
  - intros ind sm sb found.
    destruct (staged_signature_lookup _ _ _ _ _ translated found)
      as [md [id [global [position [block one]]]]].
    exists md, id. split; [|now split].
    apply declared_inductive_from_gen. split; assumption.
Qed.

Definition completed_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations):
  direct_environment_contract Σ declarations (completed_direct_signatures declarations).
Proof.
  pose proof (staged := staged_translation_completed _ _ translated).
  constructor.
  - exact (template_completed_environment_view wfΣ declarations translated).
  - intros kn raw found.
    assert (lookup : staged_completed_lookup (stage_completed declarations) kn = Some raw).
    { unfold staged_completed_lookup. now rw staged_lookup_completed found. }
    exact (staged_completed_lookup_translation _ _ _ _ staged lookup).
  - intros ind md id declared. rw completed_direct_signature_lookup.
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exact (staged_signature_translation _ _ _ _ _ staged global position).
  - intros ind sm sb found. rw completed_direct_signature_lookup in found.
    destruct (staged_signature_lookup _ _ _ _ _ staged found)
      as [md [id [global [position [block one]]]]].
    exists md, id. split; [|now split].
    apply declared_inductive_from_gen. split; assumption.
Qed.

Lemma direct_global_lookup {cf : checker_flags} {Σ : global_env_ext} {declarations signatures}
    (environment : direct_environment_contract Σ declarations signatures) kn raw
    (found : template_lookup declarations kn = Some raw) :
  ∑ d, (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d) *
    (trans_global_decl kn d = Some raw).
Proof.
  destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) kn) as [d|] eqn:lookup.
  - exists d. split; [reflexivity|].
    destruct (@direct_completed_reflection cf Σ declarations signatures environment kn raw found) as [d' [same erased]].
    rw lookup in same. now injection same as <-.
  - exfalso. destruct (@direct_completed_reflection cf Σ declarations signatures environment kn raw found)
      as [d [same erased]]. rw lookup in same. discriminate.
Qed.

(** The environment and conversion capabilities shared by correctness,
    totality, and completeness. Validators and guard completeness stay with
    their respective consumers, so this bundle adds no proof obligations. *)
Record direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  direct_model_environment : wf Σ;
  direct_model_injectivity : DeepTypeCtorInjStatement Σ;
  direct_model_retro : RetroknowledgeWellformed Σ;
  direct_model_normalization : TypingCertificates.DeepNormalizationIn Σ;
  direct_model_comparison : DeclarativeComparisonInjectivity Σ;
  direct_model_declarations : Ast.Env.global_declarations;
  direct_model_signatures : direct_signature_backend direct_model_declarations;
  direct_model_backend : template_split_backend direct_model_declarations (template_universes Σ);
  direct_model_translation : direct_environment_contract Σ direct_model_declarations direct_model_signatures;
  direct_model_conversion : direct_conversion_contract Σ direct_model_declarations direct_model_backend
}.

Arguments direct_model_environment {cf gc pc pst Σ} _.
Arguments direct_model_injectivity {cf gc pc pst Σ} _.
Arguments direct_model_retro {cf gc pc pst Σ} _.
Arguments direct_model_normalization {cf gc pc pst Σ} _.
Arguments direct_model_comparison {cf gc pc pst Σ} _.
Arguments direct_model_declarations {cf gc pc pst Σ} _.
Arguments direct_model_signatures {cf gc pc pst Σ} _.
Arguments direct_model_backend {cf gc pc pst Σ} _.
Arguments direct_model_translation {cf gc pc pst Σ} _.
Arguments direct_model_conversion {cf gc pc pst Σ} _.

(** The neutral injectivity is the comparison's first component. *)
Definition direct_model_heads {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (model : direct_check_model Σ) : DeclarativeNeutralInjectivity Σ :=
  comparison_neutral_injectivity model.(direct_model_comparison).

Definition completed_direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations): direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := declarations;
  direct_model_signatures := completed_direct_signatures declarations;
  direct_model_backend := template_completed_backend declarations (template_universes Σ);
  direct_model_translation := completed_direct_environment_contract wfΣ declarations translated;
  direct_model_conversion := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated
|}.

Definition staged_direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds): direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := staged_completed_view ds;
  direct_model_signatures := staged_direct_signatures ds;
  direct_model_backend := staged_split_backend ds (template_universes Σ);
  direct_model_translation := staged_direct_environment_contract wfΣ ds translated;
  direct_model_conversion := staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated
|}.
