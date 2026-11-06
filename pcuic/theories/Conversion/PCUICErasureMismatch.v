(* Distributed under the terms of the MIT license. *)
(** Settling the head mismatches of erasure determinism.

    Two well-typed terms with equal erasure may reach weak head normal forms
    where one side is stuck on a redex the erasure forgets the reason for
    (an irrelevant scrutinee, a [Quot.ind] or [Quot.lift] spine).  The lemmas
    here show that typing places such stuck terms in proof position, where
    the deep normal forms of both sides collapse to [nfProof]. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICLiftSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping
  PCUICNormalComparisonInduction PCUICErasureSimulation PCUICFixArgumentRelevance
  PCUICNormalForms PCUICNormalComplete PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification.
From MetaRocq.PCUIC Require Import PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Erasure keeps product and let binders and drops lifts, so a binder read
    off a telescope survives it. *)
Lemma erase_strip_up t : ea (strip_up t) = ea t.
Proof. induction t; cbn; auto. Qed.

Lemma telescope_binder_erase k t na :
  telescope_binder k t = Some na -> telescope_binder k (ea t) = Some na.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - destruct k; auto.
  - auto.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Section ErasureMismatch.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** An application node whose stored codomain is a sort is typed at it. *)
Lemma app_node_sort_codomain {Γ na sA sB A s f a U} :
  Σ ;;; Γ |- tApp na sA sB A (tSort s) f a : U ->
  Σ ;;; Γ |- tApp na sA sB A (tSort s) f a : tSort s.
Proof.
  intro h.
  pose proof (annotated_app_head h) as hf.
  pose proof (annotated_app_argument h) as ha.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  exact (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp) (inversion_Prod_codom hp) hf ha).
Qed.

(** A [Quot.ind] spine with its five arguments is a proof: its type is the
    motive applied to the quotient element, a proposition. *)
Lemma quot_ind_spine_irrelevant Γ ind u decl n1 n2 n3 n4 n5 T :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  Σ ;;; Γ |- mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
  is_irrelevant typing Σ Γ T.
Proof.
  intros d hk h.
  destruct (quot_declared_schema wfΣ d hk) as [quot [mkr [eq [declq [dq hq hty hun _ hrq hrm]]]]].
  cbn in h.
  pose proof (annotated_app_head h) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ ind u decl (typing_wf_local h0) d hu) as hc.
  rw hty in hc. unfold quot_type in hc. rewrite <- (subst_empty 0) in hc.
  destruct (spine_step_subst wfΣ hNorm hInj h1 hc) as [_ h1'].
  destruct (spine_step_subst wfΣ hNorm hInj h2 h1') as [_ h2'].
  destruct (spine_step_subst wfΣ hNorm hInj h3 h2') as [_ h3'].
  destruct (spine_step_subst wfΣ hNorm hInj h4 h3') as [_ h4'].
  destruct (spine_step_subst wfΣ hNorm hInj h h4') as [_ h5'].
  simpl in h5'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h5') as [r5 hT5].
  pose proof (app_node_sort_codomain hT5) as hT5'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [s hs].
  pose proof (typing_unique wfΣ Γ _ _ _ h h5') as ch.
  exists s. split; [exact hs|]. constructor.
  exact (chain_sort_relevance wfΣ hNorm hInj ch hs hT5').
Qed.
(** The guard of an irrelevant case compares the predicate at the
    scrutinee's indices with the predicate at the constructor's.  Two cases
    with equal erasure have their two tested types related by chains, each
    side at its own predicate sort; then the conversion one side's guard
    records transports to the other side, since a chain between two types at
    one sort is a conversion.  So the guards of the two sides agree, which
    settles the risk that an erasure forgets why a singleton elimination
    reduces on one side only. *)
Lemma case_guard_conversion_transport
    (headInjectivity : DeclarativeComparisonInjectivity Σ) {Δ lt rt lu ru s s'} :
  Chain Σ Δ lt lu -> Chain Σ Δ rt ru ->
  Σ ;;; Δ |- lu : tSort s' -> Σ ;;; Δ |- ru : tSort s' ->
  cumulSpec0 typing Σ Δ Conv lt rt (tSort s) ->
  cumulSpec0 typing Σ Δ Conv lu ru (tSort s').
Proof.
  intros cl cr hl hr c.
  pose proof (chain_trans (chain_sym cl) (chain_trans (chain_of_conv c) cr)) as ch.
  exact (chain_conversion_at_sort wfΣ hNorm hInj headInjectivity ch hl hr (normal_sort_eqb_refl _ _)).
Qed.
(** The [n]-th argument of a typed spine is typed at its stored domain, and
    the domain at the stored domain sort. *)
Lemma spine_argument_typing {Γ f args T n a} :
  Σ ;;; Γ |- mkApps f args : T -> nth_error args n = Some a ->
  (Σ ;;; Γ |- a.(aa_arg) : a.(aa_dom)) × (Σ ;;; Γ |- a.(aa_dom) : tSort a.(aa_sdom)).
Proof.
  induction args as [|b args ih] in f, T, n |- *;
    [intros typed selected; destruct n; discriminate selected|].
  intros typed selected. cbn in typed. destruct n.
  - injection selected as <-. destruct (annotated_mkApps_head typed) as [U head].
    destruct (annotated_app_inversion head) as [domain [codomain [function argument]]].
    split; [exact argument|].
    destruct domain.2 as [s [sorted [[equal relevance]]]]. cbn in equal. now subst s.
  - exact (ih _ _ _ typed selected).
Qed.

(** Settling [hm_fix_irrel]: the relevance of a fixpoint's recursive argument
    is read from a binder of the declared type, which erasure keeps.  So two
    typed fixpoint spines with equal erased definitions are stuck at an
    irrelevant recursive argument together. *)
Lemma fix_argument_relevance_erasure {Γ Γ' mfix mfix' idx args args' T T' narg fn a a'} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  Σ ;;; Γ' |- mkApps (tFix mfix' idx) args' : T' ->
  map erase_def mfix = map erase_def mfix' ->
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some a -> nth_error args' narg = Some a' ->
  relevance_of_sort a.(aa_sdom) = relevance_of_sort a'.(aa_sdom).
Proof.
  intros typed typed' emfix unfolded selected selected'.
  unfold unfold_fix in unfolded.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  injection unfolded as <- _.
  assert (hd : nth_error (map erase_def mfix') idx = Some (erase_def d)).
  { rw -emfix nth_error_map declared. reflexivity. }
  rw nth_error_map in hd.
  destruct (nth_error mfix' idx) as [d'|] eqn:declared'; [|discriminate].
  injection hd as _ et _ er.
  destruct (spine_argument_typing typed selected) as [arg sorted].
  rw -er in selected'.
  destruct (spine_argument_typing typed' selected') as [arg' sorted'].
  destruct (fix_argument_binder wfΣ hInj hNorm typed declared selected arg sorted)
    as [na [binder relevance]].
  destruct (fix_argument_binder wfΣ hInj hNorm typed' declared' selected' arg' sorted')
    as [na' [binder' relevance']].
  apply telescope_binder_erase in binder, binder'.
  rw erase_strip_up in binder. rw !erase_strip_up et er binder in binder'.
  injection binder' as <-. congruence.
Qed.

(** Settling [hm_quot_lift_irrel]: the quotient argument of a typed
    [Quot.lift] spine is relevant, since the schema binds it relevantly.  So
    this mismatch never occurs on a typed term. *)
Lemma quot_lift_argument_relevant {Γ c u decl n1 n2 n3 n4 n5 n6 T} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  Σ ;;; Γ |- mkApps (tConst c u) [n1; n2; n3; n4; n5; n6] : T ->
  isSortRel n6.(aa_sdom) Relevant.
Proof.
  intros d hk typed.
  destruct (quot_eliminator_schema wfΣ d hk I) as [quot [mk [eq [declq [_ [_ hty]]]]]].
  destruct (annotated_mkApps_head typed) as [U head].
  destruct (inversion_Const_parts head) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ c u decl (typing_wf_local head) d hu) as hc.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [S hS].
  assert (binder : telescope_binder 5 (subst_instance u decl.(cst_type)) =
    Some {| binder_name := nNamed "q"; binder_relevance := Relevant |}).
  { rw hty. reflexivity. }
  destruct (spine_argument_typing (n := 5) typed eq_refl) as [arg sorted].
  destruct (spine_binder_relevance wfΣ hInj hNorm [n1; n2; n3; n4; n5; n6] Γ (tConst c u) _ _ S 5 _ n6
    n6.(aa_dom) T typed hc hS (chain_nil _ _ _) binder eq_refl arg) as [s [hs rel]].
  rw -(sort_relevance_unique wfΣ hInj hNorm hs sorted). exact rel.
Qed.

Lemma quot_lift_irrelevant_absurd {Γ c u decl n1 n2 n3 n4 n5 n6 T} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  Σ ;;; Γ |- mkApps (tConst c u) [n1; n2; n3; n4; n5; n6] : T ->
  isSortRel n6.(aa_sdom) Irrelevant -> False.
Proof.
  intros d hk typed hi. rw (quot_lift_argument_relevant d hk typed) in hi. discriminate hi.
Qed.
(** Settling [hm_case_irrel]: the guard of an irrelevant singleton case is
    decided by comparing the deep forms of its two tested types.  When one
    side's guard holds, its tested types are convertible; chains carry that
    conversion to the other side's tested types, whose deep forms are then
    equal by completeness.  So the two guards agree. *)
Lemma case_guard_transport_forms
    (headInjectivity : DeclarativeComparisonInjectivity Σ)
    {Δ cd lt rt lu ru s s' sl sr nl nr} :
  Chain Σ Δ lt lu -> Chain Σ Δ rt ru ->
  Σ ;;; Δ |- lu : tSort s' -> Σ ;;; Δ |- ru : tSort s' ->
  cumulSpec0 typing Σ Δ Conv lt rt (tSort s) ->
  TypingCertificates.deep_type Σ Δ lu nl sl -> TypingCertificates.deep_type Σ Δ ru nr sr ->
  constructor_fields_are_proofs cd = true ->
  normal_case_guard Σ cd nl nr = true.
Proof.
  intros cl cr hl hr c dl dr fields.
  pose proof (case_guard_conversion_transport headInjectivity cl cr hl hr c) as c'.
  unfold normal_case_guard. apply andb_true_intro. split; [exact fields|].
  exact (type_comparison_complete_of_conversion wfΣ hNorm hInj
    (joint_steps_certified_neutral_app wfΣ hNorm hInj headInjectivity) c' _ _ _ _ dl dr).
Qed.

(** The conversion a holding guard records, at the case node's own
    context. *)
Lemma case_guard_conversion
    (headInjectivity : DeclarativeComparisonInjectivity Σ)
    {Γ ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  constructor_fields_are_proofs (ic_cdecl d) = true ×
  cumulSpec0 typing Σ (ic_context d) Conv (ic_left d) (ic_right d) (tSort p.(psort)).
Proof.
  intros typed dl dr guard.
  destruct (normal_case_guard_true _ _ _ _ guard) as [fields eqb].
  split; [exact fields|].
  exact (ComputationalComparison.comp_irrelevant_iota_guard_conversion wfΣ hNorm hInj
    (comparison_neutral_injectivity headInjectivity) Γ ci p c brs d nl nr dl dr eqb T typed).
Qed.

(** The guard on the other side, from its computational type forms. *)
Lemma case_guard_transport
    (headInjectivity : DeclarativeComparisonInjectivity Σ)
    {Δ cd lt rt lu ru s s' nl nr} :
  Chain Σ Δ lt lu -> Chain Σ Δ rt ru ->
  Σ ;;; Δ |- lu : tSort s' -> Σ ;;; Δ |- ru : tSort s' ->
  cumulSpec0 typing Σ Δ Conv lt rt (tSort s) ->
  normal_derivation Σ (nj_type Δ lu nl s') -> normal_derivation Σ (nj_type Δ ru nr s') ->
  constructor_fields_are_proofs cd = true ->
  normal_case_guard Σ cd nl nr = true.
Proof.
  intros cl cr hl hr c dl dr fields.
  pose proof (ComputationalCertification.computational_derivation_certification wfΣ hNorm hInj
    (comparison_neutral_injectivity headInjectivity) dl s' hl) as [_ dl'].
  pose proof (ComputationalCertification.computational_derivation_certification wfΣ hNorm hInj
    (comparison_neutral_injectivity headInjectivity) dr s' hr) as [_ dr'].
  exact (case_guard_transport_forms headInjectivity cl cr hl hr c dl' dr' fields).
Qed.
End ErasureMismatch.
End AbstractPositivity.
