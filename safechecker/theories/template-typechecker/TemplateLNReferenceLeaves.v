(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List PeanoNat Lia Arith.Wf_nat.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import All_Forall.
From MetaRocq.PCUIC Require Import PCUICCases PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism.
From MetaRocq.Common Require Import BasicAst Kernames Reflect config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.Utils Require Import MRSquash PartialFixpoint.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelConversion
  TemplateLNNatShortcut TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateConversionBackend
  TemplateConversionSplitInferred TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness TemplateConversionPartial TemplateLNKernelShortcuts
  TemplateConversionSplitTotality TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeTotality TemplateConversionDeltaFreeFusion.
From MetaRocq.PCUIC Require Import PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.UntypedSafeChecker Require UntypedHeadCompleteness OracleWhnfAtoms.
From MetaRocq.Utils Require Import MRProd.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateLNLeafBackend TemplateNatArithmeticSource
  TemplateNatContextStage TemplateNatStagedContext.
From MetaRocq.UntypedSafeChecker Require UntypedConversion UntypedRecursiveCompleteness UntypedNativeBytes.

Module TemplateLNReferenceLeaves.
(* Extracted definitions must name the kernel module directly: a reference through
   a module alias makes extraction emit the whole aliased module, proofs included. *)
Import TemplateLNKernelConversion.TemplateLNKernelConversion.
Import ListNotations.
Module K := TemplateLNKernelReadback.

(** At a sorted neutral leaf both inputs are types. Pass the whole pair to
    the reference type comparator, which can recover the types of their
    indices. Free names are closed in the current, possibly extended context. *)
Definition reference_leaf declarations universes (locals : K.context) (lhs rhs : K.term) :=
  template_types_conv (@template_backend_run declarations universes
    (template_completed_backend declarations universes))
    (K.close_context locals)
    (K.close (length locals) lhs) (K.close (length locals) rhs).

(** The sorted leaf used at run time: the lazy-unfolding comparator of the
    reference checker with its shared argument comparisons, over the
    arithmetic backend of the reference checker (context-validated oracle
    proposals included).  The backend receives the recursion guard of the
    checker: Lean recursors are translated to fixpoints, and the arithmetic
    proposals type-check their operands with that guard. *)
Definition arithmetic_leaf_reference declarations universes valid_sort valid_instance
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (locals : K.context) (lhs rhs : K.term) :=
  @MetaRocq.UntypedSafeChecker.UntypedNativeBytes.native_opaque_conversion declarations universes
    (@TemplateNatContextStage.arithmetic_worker_driver TemplateNatStagedContext.arithmetic_stage_context
       declarations universes valid_sort valid_instance guard)
    (K.close_context locals)
    (K.close (length locals) lhs) (K.close (length locals) rhs).

(** The run-time leaf shares its positive answers through the two transparent
    hooks of the LN runner ([comparison_recall] is [false] and
    [comparison_record] is the identity in Rocq; extraction maps them to the
    native table of positive comparison answers, see TO_REVIEW.md).  The
    constant [leaf_unfolds] and the fuel [0] only separate the entries of
    this leaf from those of the runner in that table. *)
Definition leaf_unfolds : kername -> bool := fun _ => true.
Definition arithmetic_leaf declarations universes valid_sort valid_instance
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (locals : K.context) (lhs rhs : K.term) : partial (option bool) :=
  if TemplateLNNatShortcut.comparison_recall guard 0 declarations universes leaf_unfolds
       valid_sort valid_instance locals lhs rhs
  then p_ret (Some true)
  else p_bind (arithmetic_leaf_reference declarations universes valid_sort valid_instance guard locals lhs rhs)
    (fun answer => p_ret (TemplateLNNatShortcut.comparison_record guard 0 declarations universes leaf_unfolds
       valid_sort valid_instance locals lhs rhs answer)).

Definition step declarations universes (leaf : K.context -> K.term -> K.term -> partial (option bool))
    unfolds (q : kernel_request) : orec kernel_request kernel_response (kernel_response q) :=
  match q as req return orec kernel_request kernel_response (kernel_response req) with
  | sorted_comparison_request ctx lhs rhs =>
      TemplateLNKernelConversion.TemplateLNKernelConversion.comparison_in_kernel_with declarations universes (compare ctx lhs rhs) TemplateLNKernelConversion.TemplateLNKernelConversion.lift_sorted_products
        (fun locals left right => o_lift (leaf locals left right))
  | req => kernel_step declarations universes unfolds req
  end.

Definition run declarations universes leaf unfolds :=
  TemplateLNNatShortcut.short_run_cached_request (step declarations universes leaf unfolds).

(** The ordinary policy remains available to callers that supply a custom unfolding
    predicate. Environment checking uses the transparent LN-only policy. *)
Inductive conversion_policy :=
| custom_unfolding (unfolds : kername -> bool)
| reference_leaves (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
| ln_only (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Definition head declarations universes mode :=
  match mode with
  | custom_unfolding unfolds => TemplateLNKernelConversion.TemplateLNKernelConversion.expose_cached declarations universes unfolds
  | ln_only _ => TemplateLNKernelConversion.TemplateLNKernelConversion.expose_cached declarations universes (fun _ => true)
  | reference_leaves _ => fun ctx rel t =>
      run declarations universes (reference_leaf declarations universes) (fun _ => true) (exposure_request ctx rel t)
  end.

Definition sorted declarations universes leaf ctx lhs rhs :=
  run declarations universes leaf (fun _ => true) (sorted_comparison_request ctx lhs rhs).

(** Before running a sorted comparison, try the certified Nat shortcut on the
    whole pair. Only a positive answer is kept; otherwise the comparison runs
    as before. *)
Definition sorted_shortcut declarations universes valid_sort valid_instance
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) leaf
    (ctx : K.context) (lhs rhs : K.term) : partial (option bool) :=
  match TemplateLNNatShortcut.shortcut_plan declarations ctx lhs rhs with
  | Some (boolean, ind) =>
      p_bind (TemplateLNNatShortcut.shortcut_check_guarded guard guard TemplateNatContextStage.arithmetic_oracle_fuel
                declarations universes valid_sort valid_instance boolean ind ctx lhs rhs)
        (fun fired => match fired with
                      | Some true => p_ret (Some true)
                      | _ => sorted declarations universes leaf ctx lhs rhs
                      end)
  | None => sorted declarations universes leaf ctx lhs rhs
  end.

(** The same attempt in front of an arbitrary comparison. The guarded check
    is the one whose context validation is total under a valid guard. *)
Definition shortcut_first declarations universes valid_sort valid_instance
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (fallback : K.context -> K.term -> K.term -> partial (option bool))
    (ctx : K.context) (lhs rhs : K.term) : partial (option bool) :=
  match TemplateLNNatShortcut.shortcut_plan declarations ctx lhs rhs with
  | Some (boolean, ind) =>
      p_bind (TemplateLNNatShortcut.shortcut_check_guarded guard guard TemplateNatContextStage.arithmetic_oracle_fuel
                declarations universes valid_sort valid_instance boolean ind ctx lhs rhs)
        (fun fired => match fired with
                      | Some true => p_ret (Some true)
                      | _ => fallback ctx lhs rhs
                      end)
  | None => fallback ctx lhs rhs
  end.

(** Sorted comparisons of the reference-leaf policy use the arithmetic leaf;
    head exposure keeps the plain reference leaf. The LN-only policy tries
    the certified Nat shortcut on the whole pair before its LN comparison. *)
Definition cumulative declarations universes valid_sort valid_instance mode :=
  match mode with
  | custom_unfolding unfolds => TemplateLNKernelConversion.TemplateLNKernelConversion.run_cached_sorted_cumul declarations universes unfolds
  | ln_only guard => shortcut_first declarations universes valid_sort valid_instance guard
      (TemplateLNKernelConversion.TemplateLNKernelConversion.run_cached_sorted_cumul declarations universes (fun _ => true))
  | reference_leaves guard => fun ctx lhs rhs => computational_pfix
      (TemplateLNKernelConversion.TemplateLNKernelConversion.cumul_step_with universes (head declarations universes (reference_leaves guard))
        (sorted_shortcut declarations universes valid_sort valid_instance guard
          (arithmetic_leaf declarations universes valid_sort valid_instance guard)))
      (cumul ctx lhs rhs)
  end.

Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.
Module H := TemplateLNKernelSubstitution.
Import TemplateLNKernelShortcuts TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {retro : PCUICPrimitiveFree.RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation locals Γ := (K.read_context (trans_local Γ)).
Local Abbreviation quote Γ t := (K.read (length Γ) (trans t)).

Import TemplateConversionSplitInferred.TemplateConversionTwoContextsInferredTotal.
Import TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.
Local Instance backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance reader : template_split_source_reader Σ declarations universes backend :=
  template_completed_source_reader wfΣ declarations translated universes.

(** The completed reference backend decides the same comparisons. Its execution
    graph supplies the work measure of the totality proofs below. *)
Local Lemma completed_types_total Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  exists answer, template_types_conv (@template_backend_run declarations universes backend)
      (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros typedX typedY.
  exact (template_reference_types_total wfΣ hInj hHeads hNorm hComparison
    (template_completed_environment_view wfΣ declarations translated)
    (TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
      (model := template_split_local_model declarations universes)
      (template_universes_quot_complete Σ declarations translated))
    Γ X Y s r typedX typedY).
Qed.

Theorem reference_leaf_total Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  exists answer, reference_leaf declarations universes (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros typedX typedY. unfold reference_leaf.
  rewrite K.close_read_context, K.read_context_length, trans_local_length, !K.close_read.
  exact (template_reference_types_total wfΣ hInj hHeads hNorm hComparison
    (template_completed_environment_view wfΣ declarations translated)
    (TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
      (model := template_split_local_model declarations universes)
      (template_universes_quot_complete Σ declarations translated))
    Γ X Y s r typedX typedY).
Qed.

(** The replay proofs only use that the leaf decides chains of typed sorts. *)
Section Leaves.
Context (leaf : K.context -> K.term -> K.term -> partial (option bool))
  (leaf_total : forall Γ X Y s r,
    typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
    exists answer, leaf (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some answer /\
      (answer = true <-> ∥ Chain Σ Γ X Y ∥)).

Local Abbreviation worker := (step declarations universes leaf (fun _ => true)).

Local Lemma sorted_residuals_observe Γ lhs rhs s r left right result :
  typing Σ Γ lhs (tSort s) -> typing Σ Γ rhs (tSort r) ->
  computational_pfix worker (exposure_request (locals Γ) Relevant (quote Γ lhs)) ↦ left ->
  computational_pfix worker (exposure_request (locals Γ) Relevant (quote Γ rhs)) ↦ right ->
  (template_partial_shortcut (K.syntax left) (K.syntax right) = false ->
  orec_returns worker
    (C.dispatch_residuals universes (locals Γ) left right (C.lift_sorted_products left right)
      (fun _ => o_lift (leaf (locals Γ) left right))) result) ->
  computational_pfix worker (sorted_comparison_request (locals Γ) (quote Γ lhs) (quote Γ rhs)) ↦
    (if C.input_or_head_shortcut (quote Γ lhs) (quote Γ rhs) left right
     then Some true else result).
Proof.
  intros lhs_sorted rhs_sorted left_head right_head residuals.
  pose proof (view := template_completed_environment_view wfΣ declarations translated).
  pose proof (lhs_sort := type_Sort Σ Γ s (typing_wf_local lhs_sorted) (typing_wf_sort wfΣ lhs_sorted)).
  pose proof (rhs_sort := type_Sort Σ Γ r (typing_wf_local rhs_sorted) (typing_wf_sort wfΣ rhs_sorted)).
  pose proof (lhs_marked := H.term_relevance_typed wfΣ hInj hNorm declarations Γ lhs
    (tSort s) (Sort.super s) view lhs_sorted lhs_sort).
  pose proof (rhs_marked := H.term_relevance_typed wfΣ hInj hNorm declarations Γ rhs
    (tSort r) (Sort.super r) view rhs_sorted rhs_sort).
  assert (lhs_relevant : H.term_relevance declarations (locals Γ) (quote Γ lhs) = Some Relevant).
  { rewrite lhs_marked. destruct s; reflexivity. }
  assert (rhs_relevant : H.term_relevance declarations (locals Γ) (quote Γ rhs) = Some Relevant).
  { rewrite rhs_marked. destruct r; reflexivity. }


  apply (proj1 (computational_pfix_graph_iff worker
    (sorted_comparison_request (locals Γ) (quote Γ lhs) (quote Γ rhs)) _)).
  unfold graph. apply orec_returns_graph.
  cbn [step C.comparison_in_kernel_with C.dispatch_comparison].
  rewrite lhs_relevant.
  unfold C.input_or_head_shortcut.
  destruct (template_partial_shortcut (K.syntax (quote Γ lhs)) (K.syntax (quote Γ rhs))) eqn:equal;
    [constructor|].
  assert (disjoint : template_native_disjoint (K.syntax (quote Γ lhs))
      (K.syntax (quote Γ rhs)) = false).
  { transitivity (template_native_disjoint (trans lhs) (trans rhs)).
    - generalize (trans lhs), (trans rhs). intros t u. now destruct t, u.
    - exact (template_native_disjoint_code_false wfΣ hNorm hInj Γ lhs rhs s lhs_sorted). }
  rewrite disjoint, rhs_relevant.
  eapply returns_call with (value := left).
  { exact (proj2 (computational_pfix_graph_iff worker
      (exposure_request (locals Γ) Relevant (quote Γ lhs)) left) left_head). }
  eapply returns_call with (value := right).
  { exact (proj2 (computational_pfix_graph_iff worker
      (exposure_request (locals Γ) Relevant (quote Γ rhs)) right) right_head). }
  unfold C.coupled_residuals_with.
  destruct (template_partial_shortcut (K.syntax left) (K.syntax right)); [constructor|exact (residuals eq_refl)].
Qed.

(** With both heads exposed, a non-shortcut neutral pair receives exactly
    the counted split verdict, even when the source binder types differ. *)
Theorem sorted_neutral_replay Γ Δ target X Y l h s r answer count :
  C.split_comparison_context (Σ := Σ) Γ target ->
  C.split_comparison_context (Σ := Σ) Δ target ->
  typing Σ Γ X (tSort s) -> typing Σ Δ Y (tSort r) ->
  C.counted_type_call (Σ := Σ) (declarations := declarations) Γ Δ X Y (Some answer) count ->
  convSpec0 typing Σ target X l (tSort s) -> convSpec0 typing Σ target Y h (tSort r) ->
  template_partial_shortcut (trans X) (trans Y) = false ->
  template_partial_shortcut (trans l) (trans h) = false ->
  UntypedHeadCompleteness.head_plain (trans l) (trans h) = true ->
  forall (left_head : run declarations universes leaf (fun _ => true)
      (exposure_request (locals target) Relevant (quote target X)) ↦ quote target l)
    (right_head : run declarations universes leaf (fun _ => true)
      (exposure_request (locals target) Relevant (quote target Y)) ↦ quote target h),
  run declarations universes leaf (fun _ => true)
    (sorted_comparison_request (locals target) (quote target X) (quote target Y)) ↦ Some answer.
Proof.
  intros movedL movedR sourceX sourceY counted convL convR initial exposed plain left_head right_head.
  pose proof (criterion := C.counted_split_verdict wfΣ hInj hHeads hNorm hComparison translated
    Γ Δ target X Y s r answer count movedL movedR sourceX sourceY counted).
  destruct (conv_typing wfΣ _ _ _ _ convL) as [typedX typedL].
  destruct (conv_typing wfΣ _ _ _ _ convR) as [typedY typedH].
  destruct (leaf_total target l h s r typedL typedH) as (decision & observed & agrees).
  pose proof (left := chain_cons (s; convL) (chain_nil Σ target l)).
  pose proof (right := chain_cons (r; convR) (chain_nil Σ target h)).
  assert (same : decision = answer).
  { destruct decision, answer; try reflexivity.
    - symmetry. apply (proj2 criterion). destruct (proj1 agrees eq_refl) as [joined].
      exact (sq (chain_trans left (chain_trans joined (chain_sym right)))).
    - apply (proj2 agrees). destruct (proj1 criterion eq_refl) as [joined].
      exact (sq (chain_trans (chain_sym left) (chain_trans joined right))). }
  subst decision.
  unfold run in *. apply TemplateLNNatShortcut.short_run_cached_request_spec in left_head, right_head.
  apply TemplateLNNatShortcut.short_run_cached_request_spec.
  assert (distinct : trans l <> trans h).
  { intro same. rewrite same, template_partial_shortcut_reflexive in exposed. discriminate. }
  pose proof (dispatch := C.plain_residual_dispatch (Σ := Σ) target l h
    (C.lift_sorted_products (quote target l) (quote target h))
    (fun _ => @o_lift kernel_request kernel_response _ (leaf
      (locals target) (quote target l) (quote target h))) distinct plain).
  pose proof (executed := sorted_residuals_observe target X Y s r _ _ (Some answer)
    typedX typedY left_head right_head ltac:(intros _; rewrite dispatch; exact (o_lift_returns _ _ _ observed))).
  unfold C.input_or_head_shortcut in executed.
  now rewrite !read_shortcut, initial, exposed in executed.
Qed.

Local Definition hybrid_guard (ctx : K.context) (lhs rhs : K.term) :=
  (computational_pfix worker (sorted_comparison_request ctx lhs rhs)).
Local Abbreviation expose ctx subject :=
  (computational_pfix worker (exposure_request ctx Relevant subject)).
Local Abbreviation reference := (leaf).

Local Lemma reference_counted Γ X Y s r result count :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  C.counted_type_call (Σ := Σ) (declarations := declarations) Γ Γ X Y result count ->
  reference (locals Γ) (quote Γ X) (quote Γ Y) ↦ result.
Proof.
  intros typedX typedY measured.
  destruct (H.typed_counted_guard_verdict wfΣ hInj hHeads hNorm hComparison translated Γ X Y s r
    result count typedX typedY measured) as (decision & -> & expected).
  destruct (leaf_total Γ X Y s r typedX typedY) as (actual & observed & criterion).
  assert (actual = decision) as ->; [|exact observed].
  destruct actual, decision; try reflexivity.
  - symmetry. exact (proj2 expected (proj1 criterion eq_refl)).
  - exact (proj2 criterion (proj1 expected eq_refl)).
Qed.

Local Lemma exposure_after_guard ctx input exposed next result :
  H.reduce_head declarations universes (fun _ => true) ctx Relevant input ↦ exposed ->
  H.contract_singleton_in_head declarations universes hybrid_guard ctx Relevant exposed ↦ next ->
  (match next with None => exposed = result | Some target => expose ctx target ↦ result end) ->
  expose ctx input ↦ result.
Proof.
  intros head contracted continuation.
  apply (proj1 (computational_pfix_graph_iff worker (exposure_request ctx Relevant input) result)).
  unfold graph. apply orec_returns_graph. cbn [step kernel_step C.expose_in_kernel].
  eapply orec_returns_bind; [exact (o_lift_returns _ _ _ head)|].
  apply H.prepare_singleton_request_observes in contracted.
  destruct (H.prepare_singleton_request declarations universes ctx Relevant exposed)
    as [plan|] in contracted |- *; cbn [H.execute_singleton_request] in contracted.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in contracted as <-. subst result. constructor. }
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ contracted)
    as (answer & observed & returned).
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned as <-.
  eapply returns_call with (value := answer).
  - exact (proj2 (computational_pfix_graph_iff worker (sorted_comparison_request plan.(H.singleton_locals) plan.(H.singleton_left) plan.(H.singleton_right)) answer) observed).
  - destruct answer as [[|]|]; cbn beta iota in continuation; try (subst result; constructor).
    destruct (plan.(H.singleton_finish) tt) as [target|] in continuation |- *.
    + eapply returns_call with (value := result); [|constructor].
      exact (proj2 (computational_pfix_graph_iff worker (exposure_request ctx Relevant target) result) continuation).
    + subst result. constructor.
Qed.

Local Definition comparisons_below limit : Prop :=
  forall Γ Δ target X Y s r result count, count < limit ->
    C.split_comparison_context (Σ := Σ) Γ target -> C.split_comparison_context (Σ := Σ) Δ target ->
    typing Σ Γ X (tSort s) -> typing Σ Δ Y (tSort r) ->
    C.counted_type_call (Σ := Σ) (declarations := declarations) Γ Δ X Y result count ->
    hybrid_guard (locals target) (quote target X) (quote target Y) ↦ result.

Local Abbreviation work Γ := (TemplateDeltaFreeFusion.head_work declarations universes backend (trans_local Γ)).

(** Replay a source head trace in the selected binder. Every guard in that
    trace has strictly less reference work, including those under proof fields. *)
Local Lemma replay_head Γ target source A s head cost :
  comparisons_below cost -> C.split_comparison_context (Σ := Σ) Γ target ->
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  work Γ (trans source) (trans head) cost ->
  expose (locals target) (quote target source) ↦ quote target head.
Proof.
  intros earlier moved typed sorted relevant measured.
  pose proof (lengths := C.split_context_lengths Γ target moved).
  assert (sound : forall Δ X Y u, typing Σ Δ X (tSort u) -> typing Σ Δ Y (tSort u) ->
    reference (locals Δ) (quote Δ X) (quote Δ Y) ↦ Some true -> ∥ Chain Σ Δ X Y ∥).
  { intros Δ X Y u tX tY accepted. destruct (leaf_total Δ X Y u u tX tY) as (b & seen & ok).
    apply (proj1 ok). now injection (C.same_partial_result _ _ _ seen accepted). }
  assert (ready : forall subject plan, OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ subject ->
    H.prepare_singleton_request declarations universes (locals Γ) Relevant (quote Γ subject) = Some plan ->
    defined (reference plan.(H.singleton_locals) plan.(H.singleton_left) plan.(H.singleton_right))).
  { intros subject plan typed_subject prepared.
    destruct (H.prepare_singleton_request_typed wfΣ hInj hNorm declarations universes Γ subject plan
      (template_completed_environment_view wfΣ declarations translated) typed_subject prepared)
      as [(Δ & X & Y & u & ctx & lhs & rhs & tX & tY)]. rewrite ctx, lhs, rhs.
    destruct (leaf_total Δ X Y u u tX tY) as (b & seen & _). exact (proj1 seen). }
  assert (observe : forall input subject remaining next,
    OracleWhnfAtoms.typed_relevant (Σ := Σ) Γ subject ->
    H.reduce_head declarations universes (fun _ => true) (locals Γ) Relevant input ↦ quote Γ subject ->
    H.head_step declarations universes (fun _ => true) (locals Γ) Relevant (quote Γ subject) = None ->
    work Γ (trans subject) (trans head) remaining -> remaining <= cost ->
    H.contract_singleton_in_head declarations universes reference (locals Γ) Relevant (quote Γ subject) ↦ next ->
    match next with
    | None => expose (locals target) input ↦ quote Γ subject
    | Some t => forall result, expose (locals target) t ↦ result -> expose (locals target) input ↦ result
    end).
  { intros input subject remaining next tS ordinary stable trace bounded contracted.
    pose proof (reduced := H.reduce_head_head_context declarations universes (fun _ => true)
      (locals Γ) (locals target) Relevant input (quote Γ subject) moved.2 ordinary).
    assert (target_step : H.contract_singleton_in_head declarations universes hybrid_guard
      (locals target) Relevant (quote Γ subject) ↦ next).
    { apply H.prepare_singleton_request_observes in contracted. apply H.prepare_singleton_request_observes.
      assert (encoded_lengths : length (locals Γ) = length (locals target))
        by now rewrite !K.read_context_length, !trans_local_length.
      pose proof (plans := H.prepare_singleton_request_contexts declarations universes
        (locals Γ) (locals target) Relevant (quote Γ subject) encoded_lengths).
      remember (H.prepare_singleton_request declarations universes (locals Γ) Relevant (quote Γ subject))
        as plan eqn:planned in plans, contracted.
      destruct plans as [|fields lhs rhs finish]; [exact contracted|].
      cbn [H.execute_singleton_request] in contracted |- *.
      destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ contracted)
        as (answer & seen & finish_seen). eapply hasdef_bind; [|exact finish_seen].
      symmetry in planned.
      destruct (C.reference_guard_call_typed wfΣ hInj hNorm translated Γ subject _ remaining tS planned
        (H.prepared_singleton_trace_call_bounded wfΣ hInj hNorm translated backend Γ subject
          (trans head) remaining _ tS stable planned trace))
        as [(under & X & Y & u & tX & tY & ctx & encX & encY & [extension [-> _]] &
          recorded & child & lower & called)].
      cbn in ctx, encX, encY. rewrite encX, encY, ctx in seen.
      pose proof (same := C.same_partial_result _ _ _ seen (reference_counted _ X Y u u recorded child tX tY called)).
      subst answer. destruct (C.quote_context_extension Γ target extension lengths) as (prefix & src & dst).
      rewrite src in ctx. apply app_inv_tail in ctx. subst prefix.
      rewrite <- dst, encX, encY. replace (length (extension ++ Γ)) with (length (extension ++ target))
        by now rewrite !length_app, lengths.
      pose proof (extended := C.split_context_extend Γ target extension moved (typing_wf_local tX)).
      exact (earlier _ _ _ X Y u u recorded child (Nat.lt_le_trans _ _ _ lower bounded) extended extended tX tY called). }
    destruct next as [t|].
    - intros result continuation. exact (exposure_after_guard _ _ _ (Some t) _ reduced target_step continuation).
    - exact (exposure_after_guard _ _ _ None _ reduced target_step eq_refl). }
  destruct (C.singleton_head_replays_using wfΣ hInj hHeads hNorm hComparison translated (fun _ => true) Γ
    reference (fun input => expose (locals target) input) A s (trans head) cost sound observe sorted relevant
    (fun subject plan remaining tS planned _ _ _ => ready subject plan tS planned)
    cost source typed measured (Nat.le_refl _))
    as (result & remaining & seen & trace & bounded & stable & stopped & [(endpoint & tE & ->)]).
  rewrite K.close_read in trace.
  pose proof (same := H.typed_head_stopping_from_counted_calls wfΣ hInj hNorm translated reference Γ
    endpoint (trans head) remaining (fun Δ X Y u answer count _ tX tY called =>
      reference_counted Δ X Y u u answer count tX tY called) tE stable stopped trace).
  now rewrite same, lengths in seen.
Qed.

Local Lemma operand Γ target X s head_raw cost limit :
  comparisons_below limit ->
  cost < limit ->
  C.split_comparison_context (Σ := Σ) Γ target ->
  typing Σ Γ X (tSort s) ->
  TemplateDeltaFreeFusion.head_work declarations universes (template_completed_backend declarations universes) (trans_local Γ)
    (trans X) head_raw cost ->
  ∥ {head : term & (trans head = head_raw) ×
    convSpec0 typing Σ Γ X head (tSort s) ×
    convSpec0 typing Σ target X head (tSort s) ×
    TypingCertificates.whnf Σ target head × (expose (locals target) (quote target X) ↦ quote target head)} ∥.
Proof.
  intros earlier smaller moved typed measured.
  destruct (TemplateConversionTwoContextsReaderTotal.template_split_type_head_total
    wfΣ hInj hHeads hNorm hComparison (declarations := declarations)
    translated Γ X s typed) as [head [[converted normal] retained]].
  pose (query := split_local (request_whnf (trans_local Γ) (trans X))).
  pose (body := @template_split_body declarations universes (template_completed_backend declarations universes)).
  pose proof (observed := TemplateDeltaFreeTotality.execution_work_graph body query (body query)
    (Some head_raw) cost measured).
  pose proof (same := graph_functional body query _ _ retained observed).
  injection same as same.
  apply sq. exists head.
  refine (same, (converted, (C.EC.ctx_moves_conv wfΣ moved.1 converted, (_, _)))).
  - exact (C.ranked_stopped_type_transport wfΣ hInj hNorm hComparison Γ target head s (C.split_context_ranked Γ target moved)
      (snd (conv_typing wfΣ _ _ _ _ converted)) normal).
  - apply (replay_head Γ target X (tSort s) (Sort.super s) head cost).
    + intros Δ1 Δ2 Λ P Q u v answer child lower. apply earlier. lia.
    + exact moved.
    + exact typed.
    + exact (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
    + destruct s; reflexivity.
    + now rewrite same.
Qed.

Local Abbreviation residual Γ l h :=
  (C.dispatch_residuals universes (locals Γ) (quote Γ l) (quote Γ h)
    (C.lift_sorted_products (quote Γ l) (quote Γ h))
    (fun _ => o_lift (reference (locals Γ) (quote Γ l) (quote Γ h)))).
Local Abbreviation measured_heads Γ Δ l h answer cost :=
  (TemplateDeltaFreeWork.weighted (TemplateDeltaFreeWork.split_calls declarations universes backend)
    (C.counted_split_guard_heads universes (trans_local Γ) (trans_local Δ) (trans l) (trans h))
    (Some answer) cost).

Local Lemma distinct_quoted (Γ : context) l h :
  template_partial_shortcut (trans l) (trans h) = false ->
  eqb_template_term (K.syntax (quote Γ l)) (K.syntax (quote Γ h)) = false.
Proof.
  intro shortcut. destruct (eqb_template_term _ _) eqn:same; [|reflexivity].
  apply (ReflectEq.elimP (eqb_template_term_spec _ _)) in same.
  apply (f_equal K.encode) in same. apply (f_equal (K.close (length Γ))) in same.
  change (K.close (length Γ) (quote Γ l) = K.close (length Γ) (quote Γ h)) in same.
  rewrite !K.close_read in same. rewrite same, template_partial_shortcut_reflexive in shortcut. discriminate.
Qed.

Local Lemma replay_product Γ Δ target na nb sa sb sc sd A B P Q s r answer count cost :
  comparisons_below count -> cost < count ->
  C.split_comparison_context (Σ := Σ) Γ target -> C.split_comparison_context (Σ := Σ) Δ target ->
  typing Σ Γ (tProd na sa sb A B) (tSort s) -> typing Σ Δ (tProd nb sc sd P Q) (tSort r) ->
  template_partial_shortcut (trans (tProd na sa sb A B)) (trans (tProd nb sc sd P Q)) = false ->
  measured_heads Γ Δ (tProd na sa sb A B) (tProd nb sc sd P Q) answer cost ->
  orec_returns worker (residual target (tProd na sa sb A B) (tProd nb sc sd P Q)) (Some answer).
Proof.
  intros earlier lower movedL movedR left right shortcut measured.
  pose proof (distinct := distinct_quoted target _ _ shortcut).
  unfold C.dispatch_residuals. rewrite distinct.
  change (orec_returns worker (if ReflectEq.eqb na.(binder_relevance) nb.(binder_relevance) then
    C.lift_sorted_children (C.and_then (compare (locals target) (quote target A) (quote target P))
      (fun _ => C.under_binder (locals target) na (K.syntax (quote target A))
        (K.syntax (K.read_at (length target) 1 (trans B))) (K.syntax (K.read_at (length target) 1 (trans Q)))))
    else o_ret (Some false)) (Some answer)).
  destruct (ReflectEq.eqb na.(binder_relevance) nb.(binder_relevance)) eqn:relevance.
  2: { cbn [trans C.counted_split_guard_heads] in measured. rewrite relevance in measured.
       depelim measured. constructor. }
  destruct (C.counted_split_product_work declarations universes _ _ na nb _ _ _ _ answer cost relevance measured)
    as (domain & called & compared & smaller & continued).
  destruct (inversion_tProd left) as [domL codL]. destruct (inversion_tProd right) as [domR codR].
  pose proof (tA := conv_boundary_vass_typ domL). pose proof (tP := conv_boundary_vass_typ domR).
  pose proof (domain_call := earlier Γ Δ target A P sa sc (Some domain) called
    ltac:(lia) movedL movedR tA tP compared).
  cbn [C.and_then C.lift_sorted_children].
  eapply returns_call with (value := Some domain).
  { exact (proj2 (computational_pfix_graph_iff worker (sorted_comparison_request (locals target)
      (quote target A) (quote target P)) (Some domain)) domain_call). }
  destruct domain; [|subst answer; constructor].
  destruct continued as (used & body & below).
  destruct (proj1 (C.counted_split_verdict wfΣ hInj hHeads hNorm hComparison translated Γ Δ target A P sa sc
    true called movedL movedR tA tP compared) eq_refl) as [joined].
  assert (local_target : wf_local Σ (target ,, vass na sa A))
    by exact (fst movedL.1.1.1 [vass na sa A] (typing_wf_local codL)).
  apply ReflectEq.eqb_eq in relevance.
  pose proof (child := earlier (Γ ,, vass na sa A) (Δ ,, vass nb sc P) (target ,, vass na sa A)
    B Q sb sd (Some answer) used ltac:(lia)
    (C.split_comparison_context_assumption wfΣ _ _ _ _ _ _ _ _ movedL local_target
      (typing_wf_local codL) (chain_nil Σ target A) eq_refl)
    (C.split_comparison_context_assumption wfΣ _ _ _ _ _ _ _ _ movedR local_target
      (typing_wf_local codR) joined relevance) codL codR body).
  assert (context_read : locals (target ,, vass na sa A) =
      TemplateBasicAst.mkdecl na None (quote target A) :: locals target).
  { change (K.read_context (Ast.Env.vass na (trans A) :: trans_local target) =
      TemplateBasicAst.mkdecl na None (quote target A) :: locals target).
    cbn [K.read_context TemplateBasicAst.map_decl]. now rewrite trans_local_length. }
  cbn [C.under_binder C.compare_child C.lift_sorted_children].
  eapply returns_call with (value := Some answer); [|constructor].
  change (graph worker (sorted_comparison_request (TemplateBasicAst.mkdecl na None (quote target A) :: locals target)
    (K.open_binder (length (locals target)) (K.read_at (length target) 1 (trans B)))
    (K.open_binder (length (locals target)) (K.read_at (length target) 1 (trans Q)))) (Some answer)).
  rewrite <- context_read, K.read_context_length, trans_local_length, !K.open_binder_read.
  exact (proj2 (computational_pfix_graph_iff worker (sorted_comparison_request (locals (target ,, vass na sa A))
    (quote (target ,, vass na sa A) B) (quote (target ,, vass na sa A) Q)) (Some answer)) child).
Qed.

Local Lemma shortcut_chain Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  template_partial_shortcut (trans X) (trans Y) = true -> ∥ Chain Σ Γ X Y ∥.
Proof.
  intros tX tY shortcut.
  apply (C.product_child_chain wfΣ hInj hHeads hNorm hComparison translated false Γ X Y s r tX tY).
  exact (C.run_coupled_shortcut_complete wfΣ hInj hNorm translated (fun _ => true) Γ X Y
    (tSort s) (Sort.super s) tX (type_Sort Σ Γ s (typing_wf_local tX) (typing_wf_sort wfΣ tX)) shortcut).
Qed.

Local Lemma input_shortcut Γ X Y s :
  typing Σ Γ X (tSort s) -> template_partial_shortcut (trans X) (trans Y) = true ->
  hybrid_guard (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true.
Proof.
  intros tX shortcut. pose proof (marked := H.term_relevance_typed wfΣ hInj hNorm declarations Γ X
    (tSort s) (Sort.super s) (template_completed_environment_view wfΣ declarations translated) tX
    (type_Sort Σ Γ s (typing_wf_local tX) (typing_wf_sort wfΣ tX))).
  apply (proj1 (computational_pfix_graph_iff worker (sorted_comparison_request (locals Γ)
    (quote Γ X) (quote Γ Y)) (Some true))). unfold graph. apply orec_returns_graph.
  cbn [step C.comparison_in_kernel_with C.dispatch_comparison]. rewrite marked, read_shortcut, shortcut.
  destruct s; constructor.
Qed.

Local Lemma mismatched_reference Γ Δ (left right : Ast.term) answer cost :
  UntypedHeadCompleteness.head_mismatch left right = true ->
  template_partial_shortcut left right = false ->
  TemplateDeltaFreeWork.weighted (TemplateDeltaFreeWork.split_calls declarations universes backend)
    (C.counted_split_guard_heads universes Γ Δ left right) (Some answer) cost -> answer = false.
Proof.
  intros mismatch shortcut measured.
  assert (tree : C.counted_split_guard_heads universes Γ Δ left right = TemplateSplit.neutral Γ Δ left right)
    by (destruct left, right; try discriminate mismatch; reflexivity).
  rewrite tree in measured. unfold TemplateSplit.neutral in measured.
  destruct (TemplateDeltaFreeWork.weighted_request _ (split_neutral Γ Δ left right) (Some answer) cost measured) as (n & called & _).
  apply TemplateDeltaFreeWork.execution_weighted in called.
  change (TemplateDeltaFreeWork.weighted (TemplateDeltaFreeWork.split_calls declarations universes backend) (TemplateSplit.neutral_step declarations universes Γ Δ left right)
    (Some answer) n) in called.
  unfold TemplateSplit.neutral_step in called. rewrite shortcut in called.
  assert (raw : TemplateSplit.neutral_step declarations universes Γ Δ left right = o_ret (Some false)).
  { unfold TemplateSplit.neutral_step. rewrite shortcut. destruct left, right; try discriminate mismatch; reflexivity. }
  unfold TemplateSplit.neutral_step in raw. rewrite shortcut in raw. rewrite raw in called. now depelim called.
Qed.

Local Lemma mismatch_residual Γ Δ target l h answer cost :
  template_partial_shortcut (trans l) (trans h) = false ->
  UntypedHeadCompleteness.head_mismatch (trans l) (trans h) = true ->
  measured_heads Γ Δ l h answer cost ->
  orec_returns worker (residual target l h) (Some answer).
Proof.
  intros shortcut mismatch measured.
  pose proof (rejected := mismatched_reference _ _ _ _ _ _ mismatch shortcut measured). subst answer.
  unfold C.dispatch_residuals. rewrite (distinct_quoted target l h shortcut).
  revert mismatch. generalize (trans l), (trans h). intros a b mismatch.
  destruct a, b; try discriminate mismatch; constructor.
Qed.

Local Lemma sort_residual Γ Δ target l h u v answer cost :
  trans l = Ast.tSort u -> trans h = Ast.tSort v ->
  template_partial_shortcut (trans l) (trans h) = false ->
  measured_heads Γ Δ l h answer cost ->
  orec_returns worker (residual target l h) (Some answer).
Proof.
  intros left right shortcut measured. unfold C.dispatch_residuals. rewrite (distinct_quoted target l h shortcut).
  rewrite left, right in measured |- *. cbn [C.counted_split_guard_heads] in measured.
  inversion measured; subst. constructor.
Qed.

Local Lemma sorted_shapes (left right : Ast.term) :
  Ast.isLambda left = false -> Ast.isLambda right = false ->
  UntypedHeadCompleteness.head_plain left right = true \/
  UntypedHeadCompleteness.head_mismatch left right = true \/
  (exists u v, left = Ast.tSort u /\ right = Ast.tSort v) \/
  (UntypedHeadCompleteness.ast_shape_prod left = true /\ UntypedHeadCompleteness.ast_shape_prod right = true).
Proof.
  destruct left, right; intros; try discriminate; first
    [left; reflexivity | right; left; reflexivity | right; right; left; do 2 eexists; split; reflexivity
    |right; right; right; split; reflexivity].
Qed.

Local Lemma all_comparisons limit : comparisons_below limit.
Proof.
  intros Γ Δ target X Y s r result count lower. clear limit lower.
  revert Γ Δ target X Y s r result. induction count as [count IH] using lt_wf_ind.
  assert (earlier : comparisons_below count).
  { intros Γ Δ target X Y s r result used lower. exact (IH used lower Γ Δ target X Y s r result). }
  intros Γ Δ target X Y s r result movedL movedR sourceX sourceY called.
  pose proof (tX := C.EC.ctx_moves_typing wfΣ movedL.1 sourceX).
  pose proof (tY := C.EC.ctx_moves_typing wfΣ movedR.1 sourceY).
  destruct (template_partial_shortcut (trans X) (trans Y)) eqn:initial.
  { rewrite (C.counted_split_shortcut Γ Δ X Y result count initial called).
    exact (input_shortcut _ _ _ _ tX initial). }
  destruct (H.typed_counted_split_type_verdict wfΣ hInj hHeads hNorm hComparison translated Γ Δ X Y s r
    result count sourceX sourceY (sq (C.EC.ctx_moves_trans (C.EC.ctx_moves_sym movedL.1) movedR.1)) called)
    as (answer & -> & _).
  destruct (C.counted_split_guard_operand_work declarations universes (trans_local Γ) (trans_local Δ)
    (trans X) (trans Y) answer count initial (template_native_disjoint_code_false wfΣ hNorm hInj target X Y s tX) called)
    as (rawL & rawR & usedL & usedR & cost & workL & workR & boundL & boundR & measured & bound).
  destruct (operand Γ target X s rawL usedL count earlier boundL movedL sourceX workL)
    as [(l & <- & srcL & cvL & stopL & seenL)].
  destruct (operand Δ target Y r rawR usedR count earlier boundR movedR sourceY workR)
    as [(h & <- & srcR & cvR & stopR & seenR)].
  pose proof (tL := snd (conv_typing wfΣ _ _ _ _ cvL)).
  pose proof (tH := snd (conv_typing wfΣ _ _ _ _ cvR)).
  destruct (template_partial_shortcut (trans l) (trans h)) eqn:shortcut.
  { destruct (shortcut_chain target l h s r tL tH shortcut) as [joined].
    assert (accepted : answer = true).
    { apply (proj2 (C.counted_split_verdict wfΣ hInj hHeads hNorm hComparison translated Γ Δ target X Y s r
        answer count movedL movedR sourceX sourceY called)).
      exact (sq (chain_cons (s; cvL) (chain_trans joined (chain_sym (chain_cons (r; cvR) (chain_nil Σ target h)))))). }
    subst answer.
    pose proof (seen := sorted_residuals_observe target X Y s r _ _ (Some true) tX tY seenL seenR
      ltac:(rewrite read_shortcut, shortcut; discriminate)).
    unfold C.input_or_head_shortcut in seen. now rewrite !read_shortcut, initial, shortcut in seen. }
  destruct (sorted_shapes _ _ (C.sorted_lambda_excluded wfΣ hInj hNorm _ _ _ tL)
    (C.sorted_lambda_excluded wfΣ hInj hNorm _ _ _ tH)) as [plain|other].
  { apply TemplateLNNatShortcut.short_run_cached_request_spec.
    apply (sorted_neutral_replay Γ Δ target X Y l h s r answer count movedL movedR sourceX sourceY called
      cvL cvR initial shortcut plain); now apply TemplateLNNatShortcut.short_run_cached_request_spec. }
  assert (res : orec_returns worker (residual target l h) (Some answer)).
  { destruct other as [mismatch|[(u & v & a & b)|[a b]]].
    - exact (mismatch_residual Γ Δ target l h answer cost shortcut mismatch measured).
    - exact (sort_residual Γ Δ target l h u v answer cost a b shortcut measured).
    - rewrite (proj2 (C.counted_sorted_head_shapes wfΣ hInj hNorm target l s tL stopL)) in a.
      rewrite (proj2 (C.counted_sorted_head_shapes wfΣ hInj hNorm target h r tH stopR)) in b.
      destruct l; try discriminate a. destruct h; try discriminate b.
      eapply replay_product; [exact earlier|exact bound|exact movedL|exact movedR|
        exact (snd (conv_typing wfΣ _ _ _ _ srcL))|exact (snd (conv_typing wfΣ _ _ _ _ srcR))|
        exact shortcut|exact measured]. }
  pose proof (seen := sorted_residuals_observe target X Y s r _ _ (Some answer) tX tY seenL seenR (fun _ => res)).
  unfold C.input_or_head_shortcut in seen. now rewrite !read_shortcut, initial, shortcut in seen.
Qed.

Theorem leaf_sorted_total Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  exists answer, run declarations universes leaf (fun _ => true)
    (sorted_comparison_request (locals Γ) (quote Γ X) (quote Γ Y)) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros tX tY. destruct (completed_types_total Γ X Y s r tX tY) as (answer & reference_seen & criterion).
  exists answer. split; [|exact criterion]. unfold run. apply TemplateLNNatShortcut.short_run_cached_request_spec.
  pose (query := split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
    (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans X) (trans Y)).
  pose proof (g := proj2 (computational_pfix_graph_iff (@template_split_body declarations universes backend)
    query (Some answer)) reference_seen).
  destruct (TemplateDeltaFreeTotality.finite_graph_has_work _ _ _ _ g) as [count measured].
  assert (moved : C.split_comparison_context (Σ := Σ) Γ Γ).
  { split; [apply C.EC.ctx_moves_refl; exact (typing_wf_local tX)|reflexivity]. }
  exact (all_comparisons (S count) Γ Γ Γ X Y s r (Some answer) count (Nat.lt_succ_diag_r _) moved moved tX tY measured).
Qed.

Theorem leaf_head_total Γ source A s :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  ∥ {head : term &
    (run declarations universes leaf (fun _ => true) (exposure_request (locals Γ) Relevant (quote Γ source)) ↦ quote Γ head) ×
    (Σ ⨾ Γ ⊢ source ≡ head : A) × TypingCertificates.whnf Σ Γ head} ∥.
Proof.
  intros typed sorted relevant.
  destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ source A s
    typed sorted) as [nA [n certificate]].
  depelim certificate; [|discriminate relevant].
  depelim certificate2.
  pose (task := {| TemplateConversionHeadRanks.TemplateConversionRank.head_task_end := t';
    TemplateConversionHeadRanks.TemplateConversionRank.head_task_red := certificate2_1;
    TemplateConversionHeadRanks.TemplateConversionRank.head_task_stop := certificate2_2 |}).
  constructor. exists t'.
  split.
  { unfold run. apply TemplateLNNatShortcut.short_run_cached_request_spec.
    assert (execution : graph (@template_split_body declarations universes backend)
      (split_local (request_whnf (trans_local Γ) (trans source))) (Some (trans t'))).
    { apply (TemplateConversionTwoContextsReaderTotal.template_split_head_task_total
        wfΣ hInj hHeads hNorm hComparison translated Γ source task A typed).
      exists s. split; [exact sorted|].
      destruct s; cbn in relevant; try discriminate; constructor; constructor. }
    apply TemplateDeltaFreeTotality.finite_graph_has_work in execution as [cost measured].
    assert (same : C.split_comparison_context (Σ := Σ) Γ Γ).
    { split; [apply C.EC.ctx_moves_refl; exact (typing_wf_local typed)|reflexivity]. }
    exact (replay_head Γ Γ source A s t' cost (all_comparisons cost) same typed sorted relevant measured). }
  exact (PCUICNormalSound.conversion_retype wfΣ c typed, certificate2_2).
Qed.

Lemma leaf_sorted_acceptance Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  (sorted declarations universes leaf (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros tX tY. destruct (leaf_sorted_total Γ X Y s r tX tY) as (b & seen & criterion).
  split.
  - intro accepted. apply (proj1 criterion). now injection (C.same_partial_result _ _ _ seen accepted).
  - intro related. now rewrite (proj2 criterion related) in seen.
Qed.

End Leaves.

Theorem sorted_total Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  exists answer, run declarations universes (reference_leaf declarations universes) (fun _ => true)
    (sorted_comparison_request (locals Γ) (quote Γ X) (quote Γ Y)) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof. exact (leaf_sorted_total _ reference_leaf_total Γ X Y s r). Qed.

Theorem head_total Γ source A s :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  ∥ {head : term &
    (run declarations universes (reference_leaf declarations universes) (fun _ => true) (exposure_request (locals Γ) Relevant (quote Γ source)) ↦ quote Γ head) ×
    (Σ ⨾ Γ ⊢ source ≡ head : A) × TypingCertificates.whnf Σ Γ head} ∥.
Proof. exact (leaf_head_total _ reference_leaf_total Γ source A s). Qed.

Theorem ln_head_from_certificates
    (certificates : C.ln_certificates_exist (Σ := Σ) (declarations := declarations))
    guard Γ source A s :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  ∥ {head_term : term &
    (head declarations universes (ln_only guard) (locals Γ) Relevant (quote Γ source) ↦ quote Γ head_term) ×
    (Σ ⨾ Γ ⊢ source ≡ head_term : A) × TypingCertificates.whnf Σ Γ head_term} ∥.
Proof.
  intros typed sorted relevant.
  destruct (C.ln_certify_exposure certificates Γ source A s typed sorted relevant)
    as [endpoint [certificate [[converted stopped]]]].
  constructor. exists endpoint. split; [|exact (converted, stopped)].
  exact (proj2 (C.run_cached_request_spec declarations universes (fun _ => true) _ _)
    (proj1 (computational_pfix_graph_iff _ _ _)
      (C.ln_request_certificate_graph _ _ certificate))).
Qed.

Theorem head_sound mode Γ source A s result :
  typing Σ Γ source A -> typing Σ Γ A (tSort s) -> Sort.is_sprop s = false ->
  head declarations universes mode (locals Γ) Relevant (quote Γ source) ↦ result ->
  ∥ { endpoint : term & (result = quote Γ endpoint) × (Σ ⨾ Γ ⊢ source ≡ endpoint : A) } ∥.
Proof.
  destruct mode as [unfolds|guard|guard].
  - exact (C.expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds
      Γ source A s result).
  - intros typed sorted relevant seen.
    destruct (head_total Γ source A s typed sorted relevant) as [(endpoint & computed & conversion & normal)].
    constructor. exists endpoint. split; [exact (C.same_partial_result _ _ _ seen computed)|exact conversion].
  - exact (C.expose_cached_relevant_sound wfΣ hInj hHeads hNorm hComparison declarations translated (fun _ => true)
      Γ source A s result).
Qed.

Section Arithmetic.
Context (valid_sort : Sort.t -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

(** Leaves use the completed reference backend extended with certified
    arithmetic proposals. *)
Local Definition leaf_backend : template_split_backend declarations universes :=
  TemplateLNLeafBackend.leaf_certified_backend wfΣ hInj hHeads hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances.
Local Definition leaf_reader : template_split_source_reader Σ declarations universes leaf_backend.
Proof.
  constructor. intros Γ ind inst md id declared.
  exact (@template_view_inductive_reader cf Σ declarations universes
    (template_completed_backend declarations universes)
    (template_completed_source_reader wfΣ declarations translated universes)
    Γ ind inst md id declared).
Defined.

Section Guarded.
Context (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_valid : MetaRocq.SafeChecker.TemplateDirectCheckEliminations.direct_recursive_guard_spec (Σ := Σ) guard).

Theorem arithmetic_leaf_total Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  exists answer, arithmetic_leaf declarations universes valid_sort valid_instance guard (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros typedX typedY.
  unfold arithmetic_leaf, TemplateLNNatShortcut.comparison_recall, TemplateLNNatShortcut.comparison_record.
  assert (reference : exists answer,
    arithmetic_leaf_reference declarations universes valid_sort valid_instance guard
      (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some answer /\
    (answer = true <-> ∥ Chain Σ Γ X Y ∥)).
  { unfold arithmetic_leaf_reference.
    rewrite K.close_read_context, K.read_context_length, trans_local_length, !K.close_read.
    exact (MetaRocq.UntypedSafeChecker.UntypedNativeBytes.native_opaque_types_complete
    wfΣ hInj hHeads hNorm hComparison
    (TemplateNatContextStage.ProofStage7.arithmetic_untyped_source wfΣ hInj hHeads hNorm hComparison
      declarations translated valid_sort valid_instance sorts instances guard guard_valid
      (context_validation := TemplateNatStagedContext.arithmetic_stage_context)
      (validation_correct := TemplateNatStagedContext.staged_context_correct wfΣ hInj hHeads hNorm hComparison
         declarations translated valid_sort valid_instance sorts instances))
    Γ X Y s r typedX typedY). }
  destruct reference as (answer & run & meaning). exists answer. split; [|exact meaning].
  eapply hasdef_bind; [exact run|apply hasdef_ret].
Qed.

Local Lemma sorted_shortcut_acceptance Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  (sorted_shortcut declarations universes valid_sort valid_instance guard
     (arithmetic_leaf declarations universes valid_sort valid_instance guard)
     (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true <-> ∥ Chain Σ Γ X Y ∥).
Proof.
  intros tX tY.
  pose proof (leaf_sorted_acceptance _ arithmetic_leaf_total Γ X Y s r tX tY) as plain.
  unfold sorted_shortcut.
  destruct (TemplateLNNatShortcut.shortcut_plan declarations (locals Γ) (quote Γ X) (quote Γ Y))
    as [[boolean ind]|] eqn:plan; [|exact plain].
  destruct (TemplateLNNatShortcut.shortcut_check_guarded_total guard wfΣ hInj hHeads hNorm hComparison
    translated TemplateNatContextStage.arithmetic_oracle_fuel valid_sort valid_instance
    sorts instances guard_valid guard guard_valid boolean ind (locals Γ) (quote Γ X) (quote Γ Y)) as [fired checked].
  split.
  - intros accepted.
    destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ accepted) as (seen & first & rest).
    pose proof (C.same_partial_result _ _ _ first checked) as ->.
    destruct fired as [[|]|]; [|exact (proj1 plain rest)..].
    pose proof (TemplateLNNatShortcut.shortcut_check_guarded_sound guard wfΣ hInj hHeads hNorm hComparison
      translated TemplateNatContextStage.arithmetic_oracle_fuel valid_sort valid_instance
      sorts instances guard boolean ind (locals Γ) (quote Γ X) (quote Γ Y) plan checked) as sound.
    refine (sound (trans_local Γ) (trans X) (trans Y) eq_refl _ _ eq_refl Γ X Y eq_refl eq_refl eq_refl
      (tSort s) (tSort r) tX tY (inl (inr _))).
    + now rewrite trans_local_length.
    + now rewrite trans_local_length.
    + exists s, r. split; reflexivity.
  - intros related. eapply hasdef_bind; [exact checked|].
    destruct fired as [[|]|]; [apply hasdef_ret|exact (proj2 plain related)..].
Qed.

Import PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin PCUICErasureNormalDeterminism.
Local Lemma sorted_head
  Γ t s :
  typing Σ Γ t (tSort s) ->
  ∥ { h : term & { r : sort & (head declarations universes (reference_leaves guard) (locals Γ) Relevant (K.read (length (trans_local Γ)) (trans t)) ↦ K.read (length (trans_local Γ)) (trans h)) ×
    typing Σ Γ h (tSort r) × TypingCertificates.whnf Σ Γ h × PCUICErasureNormalDeterminism.not_up h × Chain Σ Γ t h } } ∥.
Proof.
  intros typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
  assert (relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
  destruct (head_total Γ t (tSort s) (Sort.super s) typed sorted relevant)
    as [[head [observed [converted normal]]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as head_typed.
  destruct (lift_core_typing head_typed) as [r sorted_core].
  destruct (whnf_lift_core normal) as [normal_core plain_core].
  assert (unlifted : PCUICErasureNormalDeterminism.not_up (lift_core head)).
  { eapply PCUICErasureNormalDeterminism.not_up_of_type; eassumption. }
  pose proof (chain_cons (s; converted) (chain_nil Σ Γ head)) as chain.
  constructor. exists (lift_core head), r.
  split; [|exact (sorted_core, (normal_core, (unlifted, chain_trans chain (lift_core_chain head_typed))))].
  now rewrite trans_local_length, TemplateConversionTwoContextsInferredTotal.trans_lift_core.
Qed.

Theorem cumulative_complete Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) -> Raise Σ Γ X Y ->
  cumulative declarations universes valid_sort valid_instance (reference_leaves guard) (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true.
Proof.
  intros tX tY raised. rewrite <- (trans_local_length Γ).
  eapply (C.run_cumul_with_complete wfΣ hInj hNorm (head declarations universes (reference_leaves guard))
    (sorted_shortcut declarations universes valid_sort valid_instance guard
      (arithmetic_leaf declarations universes valid_sort valid_instance guard))); [exact sorted_head| |exact tX|exact tY|exact raised].
  intros Δ P Q u v tP tQ related. rewrite trans_local_length.
  exact (proj2 (sorted_shortcut_acceptance Δ P Q u v tP tQ) (sq related)).
Qed.

(** Under a valid guard the shortcut attempt always answers, so it keeps
    every positive answer of the comparison it precedes. *)
Lemma shortcut_first_accepts fallback ctx lhs rhs :
  fallback ctx lhs rhs ↦ Some true ->
  shortcut_first declarations universes valid_sort valid_instance guard fallback ctx lhs rhs ↦ Some true.
Proof.
  intros base. unfold shortcut_first.
  destruct (TemplateLNNatShortcut.shortcut_plan declarations ctx lhs rhs) as [[boolean ind]|]; [|exact base].
  destruct (TemplateLNNatShortcut.shortcut_check_guarded_total guard wfΣ hInj hHeads hNorm hComparison
    translated TemplateNatContextStage.arithmetic_oracle_fuel valid_sort valid_instance
    sorts instances guard_valid guard guard_valid boolean ind ctx lhs rhs) as [fired checked].
  eapply hasdef_bind; [exact checked|].
  destruct fired as [[|]|]; [apply hasdef_ret|exact base..].
Qed.

Theorem ln_cumulative_accepts ctx lhs rhs :
  C.run_cached_sorted_cumul declarations universes (fun _ => true) ctx lhs rhs ↦ Some true ->
  cumulative declarations universes valid_sort valid_instance (ln_only guard) ctx lhs rhs ↦ Some true.
Proof. exact (shortcut_first_accepts _ ctx lhs rhs). Qed.

End Guarded.

(** A positive answer of the shortcut attempt is sound for any guard. *)
Lemma shortcut_first_sound guard fallback Γ X Y s r :
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  (fallback (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true -> ∥ PCUICArityRaise.Raise Σ Γ X Y ∥) ->
  shortcut_first declarations universes valid_sort valid_instance guard fallback
    (locals Γ) (quote Γ X) (quote Γ Y) ↦ Some true ->
  ∥ PCUICArityRaise.Raise Σ Γ X Y ∥.
Proof.
  intros tX tY base. unfold shortcut_first.
  destruct (TemplateLNNatShortcut.shortcut_plan declarations (locals Γ) (quote Γ X) (quote Γ Y))
    as [[boolean ind]|] eqn:plan; [|exact base].
  intros accepted.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ accepted) as (fired & first & rest).
  destruct fired as [[|]|]; [|exact (base rest)..].
  pose proof (TemplateLNNatShortcut.shortcut_check_guarded_sound guard wfΣ hInj hHeads hNorm hComparison
    translated TemplateNatContextStage.arithmetic_oracle_fuel valid_sort valid_instance
    sorts instances guard boolean ind (locals Γ) (quote Γ X) (quote Γ Y) plan first) as sound.
  assert (joined : ∥ Chain Σ Γ X Y ∥).
  { refine (sound (trans_local Γ) (trans X) (trans Y) eq_refl _ _ eq_refl Γ X Y eq_refl eq_refl eq_refl
      (tSort s) (tSort r) tX tY (inl (inr _))).
    + now rewrite trans_local_length.
    + now rewrite trans_local_length.
    + exists s, r. split; reflexivity. }
  destruct joined as [chain]. constructor. apply PCUICArityRaise.raise_chain. exact chain.
Qed.

(** The reference-leaf policy carries the recursion guard given to its leaves.
    Soundness of the LN-only policy holds for any guard. *)
Definition policy_valid mode : Prop :=
  match mode with
  | custom_unfolding _ | ln_only _ => True
  | reference_leaves guard =>
      MetaRocq.SafeChecker.TemplateDirectCheckEliminations.direct_recursive_guard_spec (Σ := Σ) guard
  end.

Theorem cumulative_sound mode Γ X Y s r :
  policy_valid mode ->
  typing Σ Γ X (tSort s) -> typing Σ Γ Y (tSort r) ->
  cumulative declarations universes valid_sort valid_instance mode (locals Γ)
    (K.read (length (trans_local Γ)) (trans X)) (K.read (length (trans_local Γ)) (trans Y)) ↦ Some true ->
  ∥ Raise Σ Γ X Y ∥.
Proof.
  intros valid. destruct mode as [unfolds|guard|guard].
  - exact (C.run_cached_sorted_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations translated unfolds
      Γ X Y s r).
  - intros tX tY compared.
    eapply (C.run_cumul_with_sound wfΣ hInj hHeads hNorm hComparison); [| |exact tX|exact tY|exact compared].
    + exact (head_sound (reference_leaves guard)).
    + intros Δ P Q u v tP tQ. exact (proj1 (sorted_shortcut_acceptance guard valid Δ P Q u v tP tQ)).
  - intros tX tY. rewrite trans_local_length.
    apply (shortcut_first_sound guard _ Γ X Y s r tX tY).
    rewrite <- (trans_local_length Γ).
    exact (C.run_cached_sorted_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations translated (fun _ => true)
      Γ X Y s r tX tY).
Qed.
End Arithmetic.
End Correctness.
End TemplateLNReferenceLeaves.
