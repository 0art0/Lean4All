(* Distributed under the terms of the MIT license. *)
(** Constant-head congruence preserves conversion while leaving negative answers to the reference comparator. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionVerdicts TemplateConversionAgreements TemplateConversionSplitNeutrals TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCaseSoundness UntypedFixSoundness.
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICEquality PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.SafeChecker Require PCUICSafeConversionElChains TemplateCheckCompleteness.
Import TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionVerdicts.TemplateConversionErasureCoherence.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaCorrectness TemplateConversionLazyDeltaBackend.
From MetaRocq.UntypedSafeChecker Require Import UntypedNeutralSoundness.
From MetaRocq.UntypedSafeChecker Require UntypedSpineNormal.
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

(** Argument conversion needs only chain-related types. This is sufficient
    once matching function heads establish the corresponding product domains. *)
Section ArgumentSemantics.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext}.
Definition lazy_delta_convertible Γ t u : Prop :=
  forall A B, Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : B -> PCUICConversionChain.Chain Σ Γ A B ->
    ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥.
Definition lazy_delta_comparison_sound Γ' t' u' : Prop :=
  forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
    lazy_delta_convertible Γ t u.
End ArgumentSemantics.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
  (reference_sound : forall Γ t u, reference Γ t u ↦ Some true -> lazy_delta_comparison_sound (Σ := Σ) Γ t u).
Local Abbreviation universes := (template_universes Σ).

Lemma lazy_delta_constant_heads Γ' f g :
  TemplateLazyDeltaBackend.same_constant universes f g = true ->
  neutral_sound (Σ := Σ) Γ' f g (Some true).
Proof.
  intro same. destruct f; destruct g;
    cbn [TemplateLazyDeltaBackend.same_constant] in same; try discriminate.
  match type of same with context [eqb ?a ?b] => destruct (eqb a b) eqn:names end;
    [|discriminate].
  apply ReflectEq.eqb_eq in names. subst.
  match type of same with context [template_instance_compare _ ?a ?b] =>
    destruct (template_instance_compare universes a b) as [[|]|] eqn:instances end; try discriminate.
  apply template_constraint_instance_accepts in instances.
  intros _ Γ sourceL sourceR -> et eu plL plR.
  rewrite (trans_const_inv _ _ _ plL (eq_sym et)), (trans_const_inv _ _ _ plR (eq_sym eu)).
  apply (heterogeneous_neutral wfΣ hInj hHeads hNorm hComparison). intros A B left right.
  destruct (inversion_tConst (wfΣ := wfΣ) left) as [decl [local [declared consistent]]].
  destruct (const_node_data (sq wfΣ) declared (sq right)) as [[_ consistent']].
  apply sq. eapply (conversion_retype wfΣ); [|exact left].
  eapply conv_Const; [exact local|exact declared|exact consistent|exact consistent'|exact instances].
Qed.

Lemma lazy_delta_application_congruence Γ' f g xs ys
    (same : TemplateLazyDeltaBackend.same_constant universes f g = true)
    (pairs : Forall2 (fun x y => lazy_delta_comparison_sound (Σ := Σ) Γ' x y) xs ys) :
  neutral_sound (Σ := Σ) Γ' (Ast.tApp f xs) (Ast.tApp g ys) (Some true).
Proof.
  intros _ Γ t u -> et eu plT plU.
  apply (heterogeneous_neutral wfΣ hInj hHeads hNorm hComparison). intros A B left right.
  assert (global : template_global_head f = false /\ template_global_head g = false).
  { destruct f; destruct g; cbn [TemplateLazyDeltaBackend.same_constant] in same;
      try discriminate; split; reflexivity. }
  destruct global as [global global'].
  destruct (ordinary_application_origin wfΣ hInj hNorm left (spine_plain_strip_up _ plT)
    (eq_trans (trans_strip_up_eq t) (eq_sym et)) global) as [nonemptyL [headL argsL]].
  destruct (ordinary_application_origin wfΣ hInj hNorm right (spine_plain_strip_up _ plU)
    (eq_trans (trans_strip_up_eq u) (eq_sym eu)) global') as [nonemptyR [headR argsR]].
  rewrite strip_up_strip_up in nonemptyL, headL, argsL, nonemptyR, headR, argsR.
  pose proof (uL := spine_head_unlifted wfΣ hInj hNorm left nonemptyL).
  pose proof (uR := spine_head_unlifted wfΣ hInj hNorm right nonemptyR).
  rewrite <- (spine_mkApps (strip_up t)) in left |- *.
  rewrite <- (spine_mkApps (strip_up u)) in right |- *.
  refine (application_spine_conversion_with wfΣ hInj hNorm Γ _ _ _ _ (lazy_delta_convertible (Σ := Σ) Γ)
    (fun a b related A B left right chain => related A B left right chain) _ _ A B left right).
  - (* The heads of plain spines are plain (TO_REVIEW note 99). *)
    assert (plL : UntypedSpineNormal.spine_plain (spine (strip_up t)).1).
    { unfold UntypedSpineNormal.spine_plain. rewrite uL, spine_app_head. exact (plain_app_head _ plT). }
    assert (plR : UntypedSpineNormal.spine_plain (spine (strip_up u)).1).
    { unfold UntypedSpineNormal.spine_plain. rewrite uR, spine_app_head. exact (plain_app_head _ plU). }
    rewrite <- uL, <- uR.
    pose proof (h := lazy_delta_constant_heads _ _ _ same eq_refl Γ _ _ eq_refl (eq_sym headL) (eq_sym headR) plL plR).
    destruct f; cbn [TemplateLazyDeltaBackend.same_constant] in same; try discriminate.
    rewrite (trans_const_inv _ _ _ plL headL) in h |- *. exact h.
  - eapply Forall2_All2; [|exact (fun _ _ shape => shape)]. rewrite <- argsL, <- argsR in pairs.
    apply Forall2_map_inv in pairs. eapply Forall2_impl; [exact pairs|].
    cbn. intros a b sound. exact (sound Γ _ _ eq_refl eq_refl eq_refl).
Qed.
Lemma lazy_delta_head_state Γ f g current :
  TemplateLazyDeltaBackend.head_state declarations Γ f g ↦ Some current -> current = Γ.
Proof.
  unfold TemplateLazyDeltaBackend.head_state.
  destruct (TemplateLazyDeltaBackend.head_relevance declarations f) as [[|]|]; intro computed;
    pose proof (hasdef_ret_inv _ _ computed) as equal; try discriminate.
  all: now injection equal.
Qed.

Lemma lazy_delta_neutral_comparison Γ' t' u' :
  neutral_sound (Σ := Σ) Γ' t' u' (Some true) ->
  lazy_delta_comparison_sound (Σ := Σ) Γ' t' u'.
Proof.
  intros neutral Γ t u context_eq et eu A B left right chain.
  (* Both sources are first normalised to plain spines (TO_REVIEW note 99). *)
  pose proof (joined := neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison neutral eq_refl Γ t u context_eq et eu).
  exact (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison joined left right chain).
Qed.

Lemma lazy_delta_probe_sound Γ' t' u' :
  TemplateLazyDelta.compare reference
    (TemplateLazyDeltaBackend.same_constant universes)
    (TemplateLazyDeltaBackend.head_state declarations) TemplateLazyDeltaBackend.argument_state t' Γ' u' ↦ Some true ->
  lazy_delta_comparison_sound (Σ := Σ) Γ' t' u'.
Proof.
  intro computed.
  eapply TemplateLazyDeltaCorrectness.compare_sound
    with (reference := reference)
      (same_constant := TemplateLazyDeltaBackend.same_constant universes)
      (head_state := TemplateLazyDeltaBackend.head_state declarations)
      (argument_state := TemplateLazyDeltaBackend.argument_state)
      (accepted := fun Γ t u => lazy_delta_comparison_sound (Σ := Σ) Γ t u)
      (spine_accepted := fun Γ xs ys =>
        Forall2 (fun x y => lazy_delta_comparison_sound (Σ := Σ) Γ x y) xs ys).
  - exact reference_sound.
  - intro Γ. constructor.
  - intros current local next a b xs ys prepared pair rest.
    unfold TemplateLazyDeltaBackend.argument_state in prepared.
    pose proof (hasdef_ret_inv _ _ prepared) as states. injection states as <- <-. now constructor.
  - intros state f g x xs y ys current same headed pairs.
    apply lazy_delta_head_state in headed. subst current.
    apply lazy_delta_neutral_comparison. exact (lazy_delta_application_congruence _ _ _ _ _ same pairs).
  - exact computed.
Qed.

Lemma lazy_delta_acceptance_origin Γ t u :
  TemplateLazyDeltaBackend.compare reference declarations universes Γ t u ↦ Some true ->
  reference Γ t u ↦ Some true \/ neutral_sound (Σ := Σ) Γ t u (Some true).
Proof.
  unfold TemplateLazyDeltaBackend.compare.
  destruct (template_partial_shortcut t u); [now left|].
  intro computed. destruct t; try now left.
  match type of computed with context [Ast.tApp ?f ?xs] =>
    rename f into headL; rename xs into argsL end.
  destruct argsL as [|x xs]; [now left|].
  destruct u; try now left.
  match type of computed with context [Ast.tApp ?g ?ys] =>
    rename g into headR; rename ys into argsR end.
  destruct argsR as [|y ys]; [now left|].
  cbn [TemplateLazyDelta.compare] in computed.
  destruct (TemplateLazyDeltaBackend.same_constant universes headL headR) eqn:same;
    [|now left].
  apply positive_or_else_accept_inv in computed as [probe|fallback]; [|now left].
  apply hasdef_bind_inv in probe as [initial [headed tail]].
  destruct initial as [current|]; [|discriminate (hasdef_ret_inv _ _ tail)].
  apply lazy_delta_head_state in headed. subst current. right.
  eapply lazy_delta_application_congruence; [exact same|].
  eapply TemplateLazyDeltaCorrectness.arguments_sound
    with (argument_state := TemplateLazyDeltaBackend.argument_state)
      (accepted := fun Γ t u => lazy_delta_comparison_sound (Σ := Σ) Γ t u)
      (spine_accepted := fun Γ xs ys =>
        Forall2 (fun x y => lazy_delta_comparison_sound (Σ := Σ) Γ x y) xs ys).
  - intro. constructor.
  - intros current local next a b xs0 ys0 prepared pair rest.
    unfold TemplateLazyDeltaBackend.argument_state in prepared.
    pose proof (hasdef_ret_inv _ _ prepared) as equal. injection equal as <- <-.
    now constructor.
  - clear tail. induction (x :: xs) as [|a args earlier]; constructor.
    + intros state other execution. now apply lazy_delta_probe_sound.
    + exact earlier.
  - exact tail.
Qed.

Theorem lazy_delta_checker_sound Γ t u :
  TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
  lazy_delta_convertible (Σ := Σ) Γ t u.
Proof.
  unfold TemplateLazyDeltaBackend.compare.
  destruct (template_partial_shortcut (trans t) (trans u)).
  - intro computed. exact (reference_sound _ _ _ computed Γ t u eq_refl eq_refl eq_refl).
  - intro computed. exact (lazy_delta_probe_sound _ _ _ computed Γ t u eq_refl eq_refl eq_refl).
Qed.
End Soundness.
