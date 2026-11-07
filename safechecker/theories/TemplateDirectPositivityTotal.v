(* Distributed under the terms of the MIT license. *)
(** Positivity is total on checked types. The normalization certificate and
    its rank occur only in the proof of the partial function's domain. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalCertification PCUICNormalComplete PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.SafeChecker Require PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityReflection
  TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
  PCUICPositivityTypedReduction PCUICCertifiedComparisonOrder PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia Wf_nat.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import TemplateConversionTranslation TemplateConversionSimulation.

Lemma direct_positive_let_inv t na b A body
  (unlifted : match t with tUp _ _ _ => False | _ => True end) : trans t = Ast.tLetIn na b A body ->
  ∑ s value ty result T,
    (t = tLetIn na s value ty result T) * (trans value = b) * (trans ty = A) * (trans result = body).
Proof.
  destruct t; cbn [trans]; try discriminate; try contradiction.
  all: first
    [ intros [= <- <- <- <-]; do 5 eexists; repeat split; reflexivity
    | cbn [Ast.mkApps]; destruct (trans t3); discriminate
    | destruct args; discriminate
    | destruct prim as [tag value]; destruct value; discriminate ].
Qed.

Section Peel.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

(** A lift steps by one of its contractions, which keep the erasure, or
    inside its body. *)
Lemma whred1_up_classify Γ s s' A u :
  C.whred1 Σ Γ (tUp s s' A) u ->
  (trans u = trans A) +
  {A1 & (u = tUp s s' A1) * C.whred1 Σ Γ A A1 * (match A with tUp _ _ _ => False | _ => True end : Prop)}.
Proof.
  unfold C.whred1. intros h. inversion h; subst.
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (left; cbn [trans]; reflexivity).
  all: right; eexists; split; [split; [reflexivity|]|]; [exact X|exact H5].
Qed.

Lemma whnf_up_peel_size Γ s s' A (w : C.whnf Σ Γ (tUp s s' A)) :
  ∑ w' : C.whnf Σ Γ A, certified_derivation_size _ w' <= certified_derivation_size _ w.
Proof.
  unfold C.whnf in w. depelim w.
  all: try (exfalso; eapply PCUICNormalComplete.whne_not_up; eassumption).
  all: try (exfalso; match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end).
  all: try (exfalso; match goal with e : tUp _ _ _ = mkApps _ _ |- _ => pose proof (PCUICNormalSound.mkApps_eq_up _ _ _ _ _ (eq_sym e)); discriminate end).
  all: first [ match goal with H : C.certified_derivation _ (C.nj_whne _ _) |- _ => exists (C.dn_whnf_ne Σ Γ _ H) end
    | exists (C.dn_whnf_ind Σ Γ _ _ _) | exists (C.dn_whnf_sort Σ Γ _) ].
  all: cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]; lia.
Qed.

(** A normalization certificate of a lift yields a smaller one for a term
    with the same erasure, or the lifted body steps. *)
Lemma deep_type_up_peel Γ s s' A n S (cert : C.deep_type Σ Γ (tUp s s' A) n S) :
  (∑ t' n' S' (c : C.deep_type Σ Γ t' n' S'),
    (trans t' = trans A) * (certified_derivation_size _ c < certified_derivation_size _ cert)) +
  (∑ A1 (step : C.whred1 Σ Γ A A1) (c : C.deep_type Σ Γ (tUp s s' A1) n S),
    (certified_derivation_size _ c < certified_derivation_size _ cert) *
    (match A with tUp _ _ _ => False | _ => True end : Prop)).
Proof.
  unfold C.deep_type in cert. depelim cert.
  rename cert1 into reducing. rename cert2 into normal.
  unfold C.deep_red_type in reducing. depelim reducing.
  rename t into typed.
  unfold C.whred in reducing1. depelim reducing1.
  - destruct (whnf_up_peel_size _ _ _ _ reducing2) as [w' le].
    unfold C.deep_type_whnf in normal. depelim normal.
    all: try (exfalso; eapply PCUICNormalComplete.whne_not_up; eassumption).
    pose proof ((PCUICConversionBoundary.inversion_tUp typed).1) as typedA.
    left. exists A, nA, s,
      (C.dn_type_red Σ Γ A A nA s
        (C.dn_red_type Σ Γ A A s typedA (C.dn_red_refl Σ Γ A) w' ltac:(now apply cumul_Refl)) normal).
    split; [reflexivity|].
    cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec] in le |- *. lia.
  - pose proof (computed := PCUICCertifiedHeadComputation.certified_head_derivation_computation wfΣ hNorm hInj hHeads
      (PCUICCertifiedNormalComputation.certified_type_computation wfΣ hNorm hInj hHeads hComparison)
      (PCUICCertifiedNormalComputation.certified_args_computation wfΣ hNorm hInj hHeads hComparison) _ reducing1_1 _ typed).
    destruct (PCUICComputationalNormalCertification.ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads computed typed)
      as [typedU converted].
    assert (conversion : cumulSpec0 typing Σ Γ Conv u A' (tSort S)).
    { eapply cumul_Trans; [exact (PCUICClosedTyp.typing_closed_context (wfΣ := wfΣ) typed)| |exact c].
      now apply cumul_Sym. }
    set (reduct := C.dn_type_red Σ Γ u A' n S
      (C.dn_red_type Σ Γ u A' S typedU reducing1_2 reducing2 conversion) normal).
    assert (less : certified_derivation_size _ reduct <
      certified_derivation_size _ (C.dn_type_red Σ Γ (tUp s s' A) A' n S
        (C.dn_red_type Σ Γ (tUp s s' A) A' S typed (C.dn_red_step Σ Γ (tUp s s' A) u A' reducing1_1 reducing1_2) reducing2 c) normal)).
    { subst reduct. cbv beta iota zeta delta [certified_derivation_size C.certified_derivation_rec]. lia. }
    clearbody reduct.
    destruct (whred1_up_classify _ _ _ _ _ reducing1_1) as [same|[A1 [[-> step] unlifted]]].
    + left. exists u, n, S, reduct. split; [exact same|exact less].
    + right. exists A1, step, reduct. split; [exact less|exact unlifted].
Qed.
End Peel.

Definition direct_positive_request (kind : option nat) t :=
  match kind with
  | Some i => positive_constructor_request i t
  | None => positive_argument_request t
  end.

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (u : Instance.t) (arities : list nat).
Let worker := direct_positivity_body declarations kn u arities.

Lemma direct_positivity_unlifted_total Γ t s (typed : typing Σ Γ t (tSort s))
  (root : match t with tUp _ _ _ => False | _ => True end)
  (product : forall na sa sb A B, t = tProd na sa sb A B -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer)
  (next : forall result, positivity_step Σ Γ t result -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans result)) answer) :
  forall kind, exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  assert (product' : forall na rawA rawB, trans t = Ast.tProd na rawA rawB -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawA rawB erased.
    destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape _] _]]]]].
    apply (product na sa sb A B).
    clear -root shape. destruct t; cbn [source_surface_core] in shape; try exact shape; contradiction. }
  assert (letin : forall na rawb rawA rawbody, trans t = Ast.tLetIn na rawb rawA rawbody -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawb rawA rawbody erased mode.
    destruct (direct_positive_let_inv _ _ _ _ _ root erased) as [sb [value [A [body [T [[[shape values] types] bodies]]]]]].
    subst t rawb rawA rawbody.
    destruct (next _ (pos_zeta Σ Γ na sb value A body T) mode) as [answer execution].
    destruct mode as [i|].
    - exists answer. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
      rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans value) && template_no_ind_occ kn (trans A) && template_no_ind_occ kn (trans body));
        [exists true; constructor|].
      exists answer. rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor]. }
  intros kind.
  destruct kind as [i|].
  - destruct (trans t) eqn:erased;
      try (eexists; cbn [direct_positive_request graph worker direct_positivity_body]; constructor).
    + exact (product' _ _ _ eq_refl (Some i)).
    + exact (letin _ _ _ _ eq_refl (Some i)).
  - unfold direct_positive_request, graph, worker.
    cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans t)) eqn:free; [exists true; constructor|].
    assert (fallback : exists answer, orec_returns worker
      (if direct_positive_occurrence kn u arities (trans t) then o_ret true else
       match direct_positivity_reduct declarations (trans t) with
       | Some next => o_rec (positive_argument_request next) o_ret
       | None => o_ret false end) answer).
    { destruct (direct_positive_occurrence kn u arities (trans t)); [exists true; constructor|].
      destruct (direct_positivity_reduct declarations (trans t)) as [raw|] eqn:reduced; [|exists false; constructor].
      destruct (direct_positivity_reduct_sound wfΣ hInj hNorm view _ _ _ _ typed
        (typed_root_unlifted wfΣ hInj hNorm typed root) reduced) as [[result [step erased]]].
      destruct (next _ step None) as [answer execution].
      exists answer. eapply returns_call; [now rw -erased|constructor]. }
    destruct (trans t) eqn:erased;
      try (destruct fallback as [answer execution]; exists answer; apply orec_returns_graph; exact execution).
    + destruct (product' _ _ _ eq_refl None) as [answer execution].
      exists answer. unfold graph, worker in execution. cbn [direct_positive_request direct_positivity_body] in execution.
      rw free in execution. exact execution.
Qed.

Lemma direct_positivity_domain_rank rank : forall Γ t n s (cert : C.deep_type Σ Γ t n s),
  certified_derivation_size _ cert < rank -> forall kind,
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  induction rank as [rank ih] using lt_wf_ind.
  intros Γ t n s cert smaller kind.
  assert (recurse : forall Δ v nv sv (child : C.deep_type Σ Δ v nv sv),
    certified_derivation_size _ child < certified_derivation_size _ cert -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans v)) answer).
  { intros. eapply ih; [exact smaller|eassumption]. }
  pose proof (C.deep_type_has_type _ _ _ _ _ cert) as typed.
  assert (lifted : forall su su' A, t = tUp su su' A ->
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros su su' A ->.
    destruct (deep_type_up_peel wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _ cert)
      as [[t' [n' [S' [c [same less]]]]]|[A1 [step [c [less unl]]]]].
    - cbn [trans]. rw -same. exact (recurse _ _ _ _ c less kind).
    - cbn [trans].
      pose proof ((PCUICConversionBoundary.inversion_tUp typed).1) as typedA.
      apply (direct_positivity_unlifted_total Γ A _ typedA unl).
      + intros na sa sb B D ->. exfalso. clear -step. unfold C.whred1 in step. inversion step; subst.
        all: match goal with
          | H : mkApps _ ?l = _ |- _ =>
              destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
          | H : _ = mkApps _ ?l |- _ =>
              destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
          end.
      + intros result pstep mode.
        pose proof (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ pstep _ typedA) as checked.
        pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ step checked) as same. subst result.
        exact (recurse _ _ _ _ c less mode). }
  assert (product : forall na sa sb A B, t = tProd na sa sb A B -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na sa sb A B -> mode.
    destruct (positivity_product_children_smaller wfΣ hInj hNorm _ _ _ _ _ _ _ _ cert)
      as [nA [nB [ca [cb [lessA lessB]]]]].
    destruct (recurse _ _ _ _ cb lessB mode) as [b codomain].
    destruct mode as [i|].
    - destruct (recurse _ _ _ _ ca lessA None) as [a domain].
      destruct a.
      + exists b. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|]. eapply returns_call; [exact codomain|constructor].
      + exists false. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans A)), (template_no_ind_occ kn (trans B)); cbn;
        try (eexists; constructor).
      exists b. apply orec_returns_graph. eapply returns_call; [exact codomain|constructor]. }
  assert (next : forall result, positivity_step Σ Γ t result -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans result)) answer).
  { intros result step mode.
    destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert step) as [child less].
    exact (recurse _ _ _ _ child less mode). }
  destruct t; try exact (lifted _ _ _ eq_refl).
  all: exact (direct_positivity_unlifted_total _ _ _ typed I product next kind).
Qed.

Theorem direct_positivity_typed_total Γ t s kind (typed : typing Σ Γ t (tSort s)) :
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  destruct (comparison_type_normalization wfΣ hNorm typed) as [n cert].
  exact (direct_positivity_domain_rank (S (certified_derivation_size _ cert)) Γ t n s cert ltac:(lia) kind).
Qed.
End Total.

(** This certificate is a proposition. No source term or normalization
    certificate is inspected by the extracted positivity checker. *)
Inductive direct_positivity_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (raw : Ast.term) : Prop :=
| certify_direct_positivity {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ C.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ template_environment_view Σ declarations ∥ ->
    ∥ ∑ Γ t s, typing Σ Γ t (tSort s) * (trans t = raw) ∥ ->
    direct_positivity_certificate declarations raw.

Lemma direct_positivity_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) :
  defined (direct_positivity declarations kn u arities (direct_positive_request kind raw)).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [view] [[Γ [t [s [typed erased]]]]]].
  subst raw.
  destruct (direct_positivity_typed_total wfΣ hInj hHeads hNorm hComparison view kn u arities Γ t s kind typed)
    as [answer execution].
  exact (proj1 (direct_positivity_graph_value _ _ _ _ _ _ execution)).
Qed.

Definition check_template_direct_positivity {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) : bool :=
  value (direct_positivity declarations kn u arities (direct_positive_request kind raw))
    (direct_positivity_domain declarations kn u arities kind raw certificate).

Lemma check_template_direct_positivity_graph {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw certificate :
  graph (direct_positivity_body declarations kn u arities) (direct_positive_request kind raw)
    (check_template_direct_positivity declarations kn u arities kind raw certificate).
Proof. apply computational_pfix_graph. Qed.
