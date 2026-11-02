(* Distributed under the terms of the MIT license. *)
(** Positivity is total on checked types. The normalization certificate and
    its rank occur only in the proof of the partial function's domain. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityReflection
  TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
  PCUICPositivityTypedReduction PCUICCertifiedComparisonOrder PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia Wf_nat.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import TemplateConversionTranslation TemplateConversionSimulation.

Lemma direct_positive_let_inv t na b A body : trans t = Ast.tLetIn na b A body ->
  ∑ s value ty result T,
    (t = tLetIn na s value ty result T) * (trans value = b) * (trans ty = A) * (trans result = body).
Proof.
  destruct t; cbn [trans]; try discriminate.
  - intros [= names values types bodies]. exists sB, t1, t2, t3, t4.
    repeat split; try assumption. now rw names.
  - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Definition direct_positive_request (kind : option nat) t :=
  match kind with
  | Some i => positive_constructor_request i t
  | None => positive_argument_request t
  end.

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (u : Instance.t) (arities : list nat).
Let worker := direct_positivity_body declarations kn u arities.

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
  assert (product : forall na rawA rawB, trans t = Ast.tProd na rawA rawB -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawA rawB erased mode.
    destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
    subst t rawA rawB.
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
  assert (letin : forall na rawb rawA rawbody, trans t = Ast.tLetIn na rawb rawA rawbody -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawb rawA rawbody erased mode.
    destruct (direct_positive_let_inv _ _ _ _ _ erased) as [sb [value [A [body [T [[[shape values] types] bodies]]]]]].
    subst t rawb rawA rawbody.
    destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert
      (pos_zeta Σ Γ na sb value A body T)) as [child less].
    destruct (recurse _ _ _ _ child less mode) as [answer execution].
    destruct mode as [i|].
    - exists answer. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
      rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans value) && template_no_ind_occ kn (trans A) && template_no_ind_occ kn (trans body));
        [exists true; constructor|].
      exists answer. rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor]. }
  destruct kind as [i|].
  - destruct (trans t) eqn:erased;
      try (eexists; cbn [direct_positive_request graph worker direct_positivity_body]; constructor).
    + exact (product _ _ _ eq_refl (Some i)).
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
      destruct (direct_positivity_reduct declarations (trans t)) as [next|] eqn:reduced; [|exists false; constructor].
      destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ (C.deep_type_has_type _ _ _ _ _ cert) reduced)
        as [[result [step erased]]].
      destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert step) as [child less].
      destruct (recurse _ _ _ _ child less None) as [answer execution].
      exists answer. eapply returns_call; [now rw -erased|constructor]. }
    destruct (trans t) eqn:erased;
      try (destruct fallback as [answer execution]; exists answer; apply orec_returns_graph; exact execution).
    + destruct (product _ _ _ eq_refl None) as [answer execution].
      exists answer. unfold graph, worker in execution. cbn [direct_positive_request direct_positivity_body] in execution.
      rw free in execution. exact execution.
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
    ∥ template_environment_view Σ declarations ∥ ->
    ∥ ∑ Γ t s, typing Σ Γ t (tSort s) * (trans t = raw) ∥ ->
    direct_positivity_certificate declarations raw.

Lemma direct_positivity_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) :
  defined (direct_positivity declarations kn u arities (direct_positive_request kind raw)).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [view] [[Γ [t [s [typed erased]]]]]].
  subst raw.
  destruct (direct_positivity_typed_total wfΣ hInj hHeads hNorm view kn u arities Γ t s kind typed)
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
