(* Distributed under the terms of the MIT license. *)
(** Structural speculative comparison preserves definedness and completeness, including dependent argument spines. *)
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
Import TemplateLazyDeltaCorrectness.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaSoundness.
From MetaRocq.UntypedSafeChecker Require UntypedSpineNormal.
Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool))
  (reference_sound : forall Γ t u, reference Γ t u ↦ Some true -> lazy_delta_comparison_sound (Σ := Σ) Γ t u)
  {related : context -> term -> term -> Type}
  {related_base : forall Γ A B, lazy_delta_base_types Σ Γ A B -> related Γ A B}
  (reference_defined : forall Γ t u A B s r,
    typing Σ Γ t A -> typing Σ Γ u B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort r) ->
    related Γ A B ->
    exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer)
  (reference_complete : forall Γ t u A s,
    typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort s) ->
    exists answer : bool, reference (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).
Local Abbreviation universes := (template_universes Σ).


Record lazy_delta_pair (Γ' : Ast.Env.context) (t' u' : Ast.term) := {
  pair_context : context;
  pair_left : term;
  pair_right : term;
  pair_left_type : term;
  pair_right_type : term;
  pair_left_sort : sort;
  pair_right_sort : sort;
  pair_context_eq : Γ' = trans_local pair_context;
  pair_left_eq : t' = trans pair_left;
  pair_right_eq : u' = trans pair_right;
  pair_left_typed : typing Σ pair_context pair_left pair_left_type;
  pair_right_typed : typing Σ pair_context pair_right pair_right_type;
  pair_left_sorted : typing Σ pair_context pair_left_type (tSort pair_left_sort);
  pair_right_sorted : typing Σ pair_context pair_right_type (tSort pair_right_sort);
  pair_types : related pair_context pair_left_type pair_right_type
}.
Definition lazy_delta_domain Γ' t' u' := ∥ lazy_delta_pair Γ' t' u' ∥.

Record lazy_delta_spine (Γ' : Ast.Env.context) (xs ys : list Ast.term) := {
  spine_context : context;
  spine_left : term;
  spine_right : term;
  spine_left_arguments : list app_annot;
  spine_right_arguments : list app_annot;
  spine_left_result : term;
  spine_right_result : term;
  spine_context_eq : Γ' = trans_local spine_context;
  spine_left_eq : map (fun a => trans a.(aa_arg)) spine_left_arguments = xs;
  spine_right_eq : map (fun b => trans b.(aa_arg)) spine_right_arguments = ys;
  spine_heads_agree : template_heterogeneous_conversion Σ spine_context spine_left spine_right;
  spine_left_typed : typing Σ spine_context (mkApps spine_left spine_left_arguments) spine_left_result;
  spine_right_typed : typing Σ spine_context (mkApps spine_right spine_right_arguments) spine_right_result
}.
Definition lazy_delta_spine_domain Γ' xs ys := ∥ lazy_delta_spine Γ' xs ys ∥.

Lemma lazy_delta_reference_ready Γ' t' u' : lazy_delta_domain Γ' t' u' ->
  exists answer, reference Γ' t' u' ↦ answer /\
    (answer = Some true -> lazy_delta_comparison_sound (Σ := Σ) Γ' t' u').
Proof.
  intros [[Γ t u A B s r context_eq et eu left right sortedL sortedR comparable]].
  subst Γ' t' u'.
  destruct (reference_defined Γ t u A B s r left right sortedL sortedR comparable) as [answer executed].
  exists (Some answer). split; [exact executed|].
  intro same. injection same as ->. exact (reference_sound _ _ _ executed).
Qed.

Lemma lazy_delta_initial_spine Γ' f g x xs y ys :
  lazy_delta_domain Γ' (Ast.tApp f (x :: xs)) (Ast.tApp g (y :: ys)) ->
  TemplateLazyDeltaBackend.same_constant universes f g = true ->
  lazy_delta_spine_domain Γ' (x :: xs) (y :: ys).
Proof.
  intros [[Γ t u A B s r context_eq et eu left right sortedL sortedR comparable]] same.
  subst Γ'.
  assert (global : template_global_head f = false /\ template_global_head g = false).
  { destruct f; destruct g; cbn [TemplateLazyDeltaBackend.same_constant] in same;
      try discriminate; split; reflexivity. }
  destruct global as [global global'].
  (* Each source is first normalised to a plain spine, read below its root
     lifts (TO_REVIEW notes 99 and 115): an arity lift inside a spine is not
     an argument of the spine the checker reads. *)
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj t _ _ left) as (t0 & et0 & ct & pt).
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj u _ _ right) as (u0 & eu0 & cu & pu).
  destruct (UntypedSpineNormal.strip_lifts_typing
    (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ ct).2) as [A0 left0].
  destruct (UntypedSpineNormal.strip_lifts_typing
    (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cu).2) as [B0 right0].
  pose proof (stL := UntypedSpineNormal.strip_up_strip_lifts t0).
  pose proof (stR := UntypedSpineNormal.strip_up_strip_lifts u0).
  revert stL stR pt pu left0 right0.
  generalize (eq_trans (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.trans_strip_lifts t0)
    (eq_trans et0 (eq_sym et))).
  generalize (eq_trans (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.trans_strip_lifts u0)
    (eq_trans eu0 (eq_sym eu))).
  generalize (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts t0).
  generalize (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts u0).
  clear t u t0 u0 et eu left right sortedL sortedR comparable et0 eu0 ct cu.
  intros u t eu et stL stR pt pu left0 right0.
  assert (plT : UntypedSpineNormal.spine_plain t)
    by (unfold UntypedSpineNormal.spine_plain; rewrite stL; exact pt).
  assert (plU : UntypedSpineNormal.spine_plain u)
    by (unfold UntypedSpineNormal.spine_plain; rewrite stR; exact pu).
  destruct (ordinary_application_origin wfΣ hInj hNorm left0 plT et global)
    as [nonemptyL [headL argsL]].
  destruct (ordinary_application_origin wfΣ hInj hNorm right0 plU eu global')
    as [nonemptyR [headR argsR]].
  rewrite stL in nonemptyL, headL, argsL. rewrite stR in nonemptyR, headR, argsR.
  pose proof (uL := spine_head_unlifted wfΣ hInj hNorm left0 nonemptyL).
  pose proof (uR := spine_head_unlifted wfΣ hInj hNorm right0 nonemptyR).
  apply sq. refine {| spine_context := Γ; spine_left := (spine t).1;
    spine_right := (spine u).1;
    spine_left_arguments := (spine t).2;
    spine_right_arguments := (spine u).2;
    spine_left_result := A0; spine_right_result := B0;
    spine_context_eq := eq_refl; spine_left_eq := argsL; spine_right_eq := argsR |}.
  - assert (plL : UntypedSpineNormal.spine_plain (spine t).1).
    { unfold UntypedSpineNormal.spine_plain. rewrite uL, spine_app_head. exact (plain_app_head _ pt). }
    assert (plR : UntypedSpineNormal.spine_plain (spine u).1).
    { unfold UntypedSpineNormal.spine_plain. rewrite uR, spine_app_head. exact (plain_app_head _ pu). }
    rewrite <- uL, <- uR.
    pose proof (h := lazy_delta_constant_heads wfΣ hInj hHeads hNorm hComparison _ _ _ same eq_refl Γ _ _ eq_refl
      (eq_sym headL) (eq_sym headR) plL plR).
    destruct f; cbn [TemplateLazyDeltaBackend.same_constant] in same; try discriminate.
    rewrite (trans_const_inv _ _ _ plL headL) in h |- *. exact h.
  - now rewrite spine_mkApps.
  - now rewrite spine_mkApps.
Qed.
Lemma lazy_delta_arguments_ready current a xs b ys :
  lazy_delta_spine_domain current (a :: xs) (b :: ys) ->
  exists prepared, TemplateLazyDeltaBackend.argument_state current a b ↦ prepared /\
    forall local next, prepared = Some (local, next) ->
      lazy_delta_domain local a b /\
      (lazy_delta_comparison_sound (Σ := Σ) local a b -> lazy_delta_spine_domain next xs ys).
Proof.
  intros [[Γ h k args bs A B context_eq args_eq bs_eq heads left right]].
  destruct args as [|arg args]; [discriminate args_eq|].
  destruct bs as [|arg' bs]; [discriminate bs_eq|].
  cbn in args_eq, bs_eq. injection args_eq as arg_eq rest_eq. injection bs_eq as arg'_eq rest'_eq.
  subst current a b xs ys.
  exists (Some (trans_local Γ, trans_local Γ)). split; [apply hasdef_ret|].
  intros local next equal. injection equal as <- <-. split.
  - change (typing Σ Γ (mkApps (mkApp arg h) args) A) in left.
    change (typing Σ Γ (mkApps (mkApp arg' k) bs) B) in right.
    destruct (annotated_mkApps_head left) as [Th typedL].
    destruct (annotated_mkApps_head right) as [Tk typedR].
    unfold mkApp in typedL, typedR.
    pose proof (headL := annotated_app_head typedL).
    pose proof (headR := annotated_app_head typedR).
    pose proof (argL := annotated_app_argument typedL).
    pose proof (argR := annotated_app_argument typedR).
    destruct (heads _ _ headL headR) as [head_conversion].
    pose proof (products := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _
      (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ head_conversion).2 headR).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) headL) as [s productL].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) headR) as [r productR].
    destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj productL productR products)
      as [_ [_ domains]].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) argL) as [sA sortedL].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) argR) as [sB sortedR].
    apply sq. refine {| pair_context := Γ; pair_left := arg.(aa_arg); pair_right := arg'.(aa_arg);
      pair_left_type := arg.(aa_dom); pair_right_type := arg'.(aa_dom);
      pair_left_sort := sA; pair_right_sort := sB;
      pair_context_eq := eq_refl; pair_left_eq := eq_refl; pair_right_eq := eq_refl;
      pair_left_typed := argL; pair_right_typed := argR;
      pair_left_sorted := sortedL; pair_right_sorted := sortedR;
      pair_types := related_base _ _ _ (inl domains) |}.
  - intro accepted.
    pose proof (pair := accepted Γ arg.(aa_arg) arg'.(aa_arg) eq_refl eq_refl eq_refl).
    assert (next_heads : template_heterogeneous_conversion Σ Γ (mkApp arg h) (mkApp arg' k)).
    { change (template_heterogeneous_conversion Σ Γ (mkApps h [arg]) (mkApps k [arg'])).
      eapply application_spine_conversion_with; [exact wfΣ|exact hInj|exact hNorm| |exact heads|].
      { intros a b relatedAB argA argB typedArgL typedArgR chain. exact (relatedAB argA argB typedArgL typedArgR chain). }
      constructor; [exact pair|constructor]. }
    apply sq. refine {| spine_context := Γ; spine_left := mkApp arg h; spine_right := mkApp arg' k;
      spine_left_arguments := args; spine_right_arguments := bs;
      spine_left_result := A; spine_right_result := B;
      spine_context_eq := eq_refl; spine_left_eq := eq_refl; spine_right_eq := eq_refl;
      spine_heads_agree := next_heads; spine_left_typed := left; spine_right_typed := right |}.
Qed.
Lemma lazy_delta_probe_progress Γ' t' u' (ready : lazy_delta_domain Γ' t' u') :
  exists answer,
    TemplateLazyDelta.compare (reference)
      (TemplateLazyDeltaBackend.same_constant universes)
      (TemplateLazyDeltaBackend.head_state declarations) TemplateLazyDeltaBackend.argument_state t' Γ' u' ↦ answer /\
    (answer = Some true -> lazy_delta_comparison_sound (Σ := Σ) Γ' t' u') /\
    (reference Γ' t' u' ↦ Some true -> answer = Some true).
Proof.
  eapply TemplateLazyDeltaCorrectness.compare_progress
    with (reference := reference)
      (same_constant := TemplateLazyDeltaBackend.same_constant universes)
      (head_state := TemplateLazyDeltaBackend.head_state declarations)
      (argument_state := TemplateLazyDeltaBackend.argument_state)
      (domain := lazy_delta_domain)
      (accepted := fun Γ t u => lazy_delta_comparison_sound (Σ := Σ) Γ t u)
      (spine_domain := lazy_delta_spine_domain)
      (spine_accepted := fun Γ xs ys =>
        Forall2 (fun x y => lazy_delta_comparison_sound (Σ := Σ) Γ x y) xs ys).
  - exact lazy_delta_reference_ready.
  - intros state f g x xs y ys domain same.
    pose proof (spine := lazy_delta_initial_spine _ _ _ _ _ _ _ domain same).
    unfold TemplateLazyDeltaBackend.head_state.
    destruct (TemplateLazyDeltaBackend.head_relevance declarations f) as [[|]|].
    all: eexists; split.
    all: first [apply hasdef_ret | intros current equal; try discriminate; injection equal as <-; exact spine].
  - exact lazy_delta_arguments_ready.
  - intros current _. constructor.
  - intros current local next a b xs ys prepared pair rest.
    unfold TemplateLazyDeltaBackend.argument_state in prepared.
    pose proof (hasdef_ret_inv _ _ prepared) as states. injection states as <- <-. now constructor.
  - intros state f g x xs y ys current _ same headed pairs.
    apply lazy_delta_head_state in headed. subst current.
    apply lazy_delta_neutral_comparison; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact hComparison|].
    exact (lazy_delta_application_congruence wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ same pairs).
  - exact ready.
Qed.

Theorem lazy_delta_defined Γ t u A B s r
    (left : typing Σ Γ t A) (right : typing Σ Γ u B)
    (sortedL : typing Σ Γ A (tSort s)) (sortedR : typing Σ Γ B (tSort r))
    (related_types : related Γ A B) :
  exists answer : bool,
    TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
  destruct (reference_defined Γ t u A B s r left right sortedL sortedR related_types) as [original original_run].
  unfold TemplateLazyDeltaBackend.compare.
  destruct (template_partial_shortcut (trans t) (trans u)); [now exists original|].
  assert (ready : lazy_delta_domain (trans_local Γ) (trans t) (trans u)).
  { apply sq. refine {| pair_context := Γ; pair_left := t; pair_right := u;
      pair_left_type := A; pair_right_type := B; pair_left_sort := s; pair_right_sort := r;
      pair_context_eq := eq_refl; pair_left_eq := eq_refl; pair_right_eq := eq_refl;
      pair_left_typed := left; pair_right_typed := right;
      pair_left_sorted := sortedL; pair_right_sorted := sortedR;
      pair_types := related_types |}. }
  destruct (lazy_delta_probe_progress _ _ _ ready) as [result [computed _]].
  assert (nonempty : exists answer : bool, result = Some answer).
  { destruct (compare_result_inv _ _ _ _ _ _ _ _ computed) as [yes|fallback].
    - now exists true.
    - exists original. exact (hasdef_unique _ _ _ fallback original_run). }
  destruct nonempty as [answer ->]. now exists answer.
Qed.

Theorem lazy_delta_complete Γ t u A s
    (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
    (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥).
Proof.
  destruct (reference_complete Γ t u A s left right sorted) as [original [original_run complete]].
  unfold TemplateLazyDeltaBackend.compare.
  destruct (template_partial_shortcut (trans t) (trans u)); [now exists original|].
  assert (ready : lazy_delta_domain (trans_local Γ) (trans t) (trans u)).
  { apply sq. refine {| pair_context := Γ; pair_left := t; pair_right := u;
      pair_left_type := A; pair_right_type := A; pair_left_sort := s; pair_right_sort := s;
      pair_context_eq := eq_refl; pair_left_eq := eq_refl; pair_right_eq := eq_refl;
      pair_left_typed := left; pair_right_typed := right;
      pair_left_sorted := sorted; pair_right_sorted := sorted;
      pair_types := related_base _ _ _ (inl (PCUICConversionChain.chain_nil _ _ _)) |}. }
  destruct (lazy_delta_probe_progress _ _ _ ready) as [result [computed [sound preserves]]].
  assert (nonempty : exists answer : bool, result = Some answer).
  { destruct (compare_result_inv _ _ _ _ _ _ _ _ computed) as [yes|fallback].
    - now exists true.
    - exists original. exact (hasdef_unique _ _ _ fallback original_run). }
  destruct nonempty as [answer ->]. exists answer. split; [exact computed|]. split.
  - intro yes. subst answer.
    exact (sound eq_refl Γ t u eq_refl eq_refl eq_refl
      A A left right (PCUICConversionChain.chain_nil _ _ _)).
  - intro converted. assert (original = true) by (now apply complete). subst original.
    pose proof (same := preserves original_run). now injection same.
Qed.
Theorem lazy_delta_types_complete
    (types_complete : forall Γ X Y a b,
      typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
      exists answer : bool, reference (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
        (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥))
    Γ X Y a b (left : typing Σ Γ X (tSort a)) (right : typing Σ Γ Y (tSort b)) :
  exists answer,
    TemplateLazyDeltaBackend.compare reference declarations universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥).
Proof.
  destruct (types_complete Γ X Y a b left right) as [original [original_run complete]].
  destruct (template_partial_shortcut (trans X) (trans Y)) eqn:shortcut.
  { exists original. unfold TemplateLazyDeltaBackend.compare. now rewrite shortcut. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) left) as [sa sortedL].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) right) as [sb sortedR].
  assert (ready : lazy_delta_domain (trans_local Γ) (trans X) (trans Y)).
  { apply sq. refine {| pair_context := Γ; pair_left := X; pair_right := Y;
      pair_left_type := tSort a; pair_right_type := tSort b; pair_left_sort := sa; pair_right_sort := sb;
      pair_context_eq := eq_refl; pair_left_eq := eq_refl; pair_right_eq := eq_refl;
      pair_left_typed := left; pair_right_typed := right;
      pair_left_sorted := sortedL; pair_right_sorted := sortedR;
      pair_types := related_base _ _ _ (inr (a; b; (eq_refl, eq_refl))) |}. }
  destruct (lazy_delta_probe_progress _ _ _ ready) as [result [computed [_ preserves]]].
  assert (nonempty : exists answer : bool, result = Some answer).
  { destruct (compare_result_inv _ _ _ _ _ _ _ _ computed) as [yes|fallback].
    - now exists true.
    - exists original. exact (hasdef_unique _ _ _ fallback original_run). }
  destruct nonempty as [answer ->].
  assert (run : TemplateLazyDeltaBackend.compare reference declarations universes
      (trans_local Γ) (trans X) (trans Y) ↦ Some answer).
  { unfold TemplateLazyDeltaBackend.compare. now rewrite shortcut. }
  exists answer. split; [exact run|]. split.
  - intro yes. subst answer.
    destruct (lazy_delta_acceptance_origin wfΣ hInj hHeads hNorm hComparison reference reference_sound
      _ _ _ run) as [fallback|neutral].
    + apply complete. pose proof (same := hasdef_unique _ _ _ original_run fallback). now injection same.
    + exact (neutral_convertible_sound wfΣ hInj hHeads hNorm hComparison neutral eq_refl Γ X Y eq_refl eq_refl eq_refl
        _ _ left right (inl (inr (a; b; (eq_refl, eq_refl))))).
  - intro converted. assert (original = true) by (now apply complete). subst original.
    pose proof (same := preserves original_run). now injection same.
Qed.
End Completeness.
