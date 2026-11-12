(* Distributed under the terms of the MIT license. *)
(** * Computational weak-head judgments from certified derivations

    Operational rules are translated by induction on their certificates,
    assuming [CertifiedTypeComputation]. Irrelevant singleton cases use this
    hypothesis to translate the deep type forms compared by their guards. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICWfUniverses PCUICCumulativitySpec PCUICEquality PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound
  PCUICComputationalNormalSound PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete PCUICChainCollapse.
From MetaRocq.SafeChecker Require Export PCUICCertifiedTypeComputation.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import ComputationalSoundness ComputationalCertification.

Section HeadComputation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma certified_argument_relevance Γ (a : app_annot) T r :
  typing Σ Γ a.(aa_arg) T ->
  typing Σ Γ a.(aa_arg) a.(aa_dom) ->
  typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)) ->
  (∑ s, typing Σ Γ T (tSort s) * Box (relevance_of_sort s = r)) ->
  isSortRel a.(aa_sdom) r.
Proof.
  intros inferred annotated sorted [s [sortedT [relevant]]].
  pose proof (PCUICNormalComplete.chain_sort_indices wfΣ hNorm hInj
    (typing_unique wfΣ Γ _ _ _ inferred annotated) sortedT sorted) as equal.
  congruence.
Qed.

Lemma certified_case_constraints Γ ci p c brs md id T :
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ Γ (tCase ci p c brs) T ->
  normal_case_constraints Σ ci p p.(psort) md id.
Proof.
  intros declared source.
  destruct (annotated_case_parts source) as [ps [md' [id' [declared' [hp [hc [hs hb]]]]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof declared as hd. pose proof declared' as hd'.
    unshelve eapply declared_inductive_to_gen in hd; tea.
    unshelve eapply declared_inductive_to_gen in hd'; tea.
    pose proof (declared_inductive_inj hd' hd); intuition congruence. }
  destruct hs. subst ps. constructor; try assumption; reflexivity.
Qed.

Definition computational_case_data Γ ci p c brs
    (d : C.irrelevant_case_data Σ Γ ci p c brs) :
    irrelevant_case_data Σ Γ ci p c brs.
Proof.
  assert (constraints : normal_case_constraints Σ ci p p.(psort) d.(C.ic_mdecl) d.(C.ic_idecl)).
  { exact (certified_case_constraints _ _ _ _ _ _ _ _ d.(C.ic_declared) d.(C.ic_case_typing)). }
  refine {| ic_mdecl := d.(C.ic_mdecl); ic_idecl := d.(C.ic_idecl);
    ic_cdecl := d.(C.ic_cdecl); ic_branch := d.(C.ic_branch);
    ic_declared := d.(C.ic_declared); ic_relevance := d.(C.ic_relevance);
    ic_elimination := d.(C.ic_elimination); ic_one_constructor := d.(C.ic_one_constructor);
    ic_one_branch := d.(C.ic_one_branch); ic_constraints := constraints |}.
  destruct (annotated_case_parts d.(C.ic_case_typing))
    as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = d.(C.ic_mdecl) /\ id = d.(C.ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof d.(C.ic_declared) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'); intuition congruence. }
  destruct hb as [_ branches].
  assert (ctor : nth_error d.(C.ic_idecl).(ind_ctors) 0 = Some d.(C.ic_cdecl)).
  { rw d.(C.ic_one_constructor). reflexivity. }
  assert (branch : nth_error brs 0 = Some d.(C.ic_branch)).
  { exact (f_equal (fun bs => nth_error bs 0) d.(C.ic_one_branch)). }
  exact (All2i_nth_error branches ctor branch).1.
Defined.

(** Two nodes of one block related by a chain pass the instance test of
    [dn_iota]: equal instances, or equal up to the irrelevant levels of a
    movable block (TO_REVIEW notes 141 and 146). *)
Lemma chain_nodes_iota_instance Γ ind u v args args' r r' md id :
  declared_inductive Σ ind md id ->
  typing Σ Γ (tInd ind u args) (tSort r) ->
  typing Σ Γ (tInd ind v args') (tSort r') ->
  PCUICConversionChain.Chain Σ Γ (tInd ind u args) (tInd ind v args') ->
  PCUICDeepNormal.iota_instance_eqb Σ ind md id u v = true.
Proof.
  intros declared sorted sortedTarget chain.
  assert (same : forall md0 id0, declared_inductive Σ ind md0 id0 -> md0 = md /\ id0 = id).
  { intros md0 id0 d0. pose proof declared as hg. pose proof d0 as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'); intuition congruence. }
  destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj sorted chain) as [converted|nodes].
  - destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted sortedTarget converted)
      as [[md0 [id0 [declared0 [leftInstance [rightInstance [equal arguments]]]]]]
         |[md0 [id0 [v0 [declared0 [variance [_ [_ [instances arguments]]]]]]]]].
    + apply PCUICDeepNormal.iota_instance_eqb_of_normal.
      apply normal_instance_eqb_spec. exact equal.
    + destruct (same _ _ declared0) as [-> ->].
      unfold PCUICDeepNormal.iota_instance_eqb. rewrite variance.
      exact (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ instances).
  - destruct nodes as [i0 [ul [ur [al [ar [md0 [id0 [v0 [el [er [declared0 [variance [instances _]]]]]]]]]]]]].
    injection el as <- <- _. injection er as <- _.
    destruct (same _ _ declared0) as [-> ->].
    unfold PCUICDeepNormal.iota_instance_eqb. rewrite variance.
    exact (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ instances).
Qed.

Lemma certified_constructor_instance Γ ind k u args v indices md id :
  declared_inductive Σ ind md id ->
  typing Σ Γ (tConstruct ind k u args) (tInd ind v indices) ->
  PCUICDeepNormal.iota_instance_eqb Σ ind md id u v = true.
Proof.
  intros declared typed.
  destruct (typing_principal typed) as [A [head [principal chain]]].
  depelim head.
  cbn [cstr_node_type] in principal, chain.
  destruct (annotated_typing_boundary principal) as [r sorted].
  destruct (annotated_typing_boundary typed) as [r' sortedTarget].
  exact (chain_nodes_iota_instance _ _ _ _ _ _ _ _ _ _ declared sorted sortedTarget chain).
Qed.

Definition certified_head_computation (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_step Γ t u => forall T, typing Σ Γ t T -> whred1 Σ Γ t u
  | C.nj_red Γ t u => forall T, typing Σ Γ t T -> whred Σ Γ t u
  | C.nj_whne Γ t => forall T, typing Σ Γ t T -> whne Σ Γ t
  | C.nj_whnf Γ t => forall T, typing Σ Γ t T -> whnf Σ Γ t
  | C.nj_red_type Γ A B s => deep_red_type Σ Γ A B s
  | C.nj_red_term Γ t u A s => deep_red_term Σ Γ t u A s
  | _ => unit
  end.

(** A guard translation can use a different recorded sort from the
    certified derivation; the computational case rule uses [p.(psort)]. *)
Context (type_bridge : CertifiedTypeComputation Σ).
(** The parameter forms of a neutral irrelevant case are translated the same
    way. *)
Context (args_bridge : CertifiedArgsComputation Σ).

Lemma certified_head_derivation_computation j (cert : C.certified_derivation Σ j) :
  certified_head_computation j.
Proof.
  induction cert; cbn [certified_head_computation] in *; try exact tt.
  all: try solve [intros; econstructor; eauto].
  all: try (intros resultType source).
  - eapply dn_iota; try eassumption.
    eapply certified_constructor_instance; eassumption.
  - set (data := computational_case_data _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    change (whred1 Σ Γ (tCase ci p c brs) (ic_reduct data)).
    eapply dn_iota_irrel with (nl := nl) (nr := nr) (nparams := nparams).
    + exact (type_bridge _ _ _ _ _ cert1 sorted.2.2.2.2.1).
    + exact (type_bridge _ _ _ _ _ cert2 sorted.2.2.2.2.2).
    + exact e.
    + apply args_bridge; [exact cert3|]. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local d.(C.ic_case_typing)) d.(C.ic_declared)
        (annotated_scrutinee_instance d.(C.ic_declared) d.(C.ic_scrutinee))).1).
  - destruct (annotated_mkApps_argument source e1) as [argument sorted].
    eapply dn_fix; try eassumption.
    exact (certified_argument_relevance _ _ _ _ t0 argument sorted i).
  - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e0 nth_error_app2; [lia|]. rw Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_argument source selected) as [argument sorted].
    eapply dn_fix_arg; try eassumption.
    + exact (certified_argument_relevance _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_quot_lift; try eassumption.
    exact (certified_argument_relevance _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_quot_lift_arg; try eassumption.
    + exact (certified_argument_relevance _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_quot_ind; try eassumption.
    exact (certified_argument_relevance _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_quot_ind_arg; try eassumption.
    + exact (certified_argument_relevance _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (inversion_App_parts source) as [binder [body [function argument]]].
    apply dn_step_app. exact (IHcert _ function).
  - eapply dn_step_case; [exact d|exact e|exact (IHcert _ t)].
  - destruct (annotated_projection_inversion source) as [md [id [cd [pd [hd [cu [scrutinee rest]]]]]]].
    apply dn_step_proj. exact (IHcert _ scrutinee).
  - pose proof (IHcert1 _ source) as step.
    apply (dn_red_step Σ Γ t u v step).
    exact (IHcert2 _ (computation_step_sound wfΣ hNorm hInj hHeads step source).1).
  - destruct (inversion_App_parts source) as [binder [body [function argument]]].
    apply dn_whne_app; [exact (IHcert _ function)|exact e|exact e0].
  - eapply dn_whne_case; [exact d|exact e|exact (IHcert _ t)].
  - set (data := computational_case_data _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    eapply dn_whne_case_irrel with (d := data) (nl := nl) (nr := nr) (nparams := nparams).
    + exact (type_bridge _ _ _ _ _ cert1 sorted.2.2.2.2.1).
    + exact (type_bridge _ _ _ _ _ cert2 sorted.2.2.2.2.2).
    + exact e.
    + apply args_bridge; [exact cert3|]. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local d.(C.ic_case_typing)) d.(C.ic_declared)
        (annotated_scrutinee_instance d.(C.ic_declared) d.(C.ic_scrutinee))).1).
  - destruct (annotated_projection_inversion source) as [md [id [cd [pd [hd [cu [scrutinee rest]]]]]]].
    apply dn_whne_proj. exact (IHcert _ scrutinee).
  - destruct (nth_error args narg) as [annot|] eqn:selected.
    + rw nth_error_map selected in e0. noconf e0.
      destruct (annotated_mkApps_argument source selected) as [argument sorted].
      eapply dn_whne_fix_stuck; [exact e| |exact (IHcert _ argument)].
      rw nth_error_map selected. reflexivity.
    + rw nth_error_map selected in e0. discriminate.
  - destruct (annotated_mkApps_argument source e0) as [argument sorted].
    eapply dn_whne_fix_irrel; try eassumption.
    exact (certified_argument_relevance _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_whne_quot_lift_stuck; [exact d|exact e|exact (IHcert _ argument)|exact e0].
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_whne_quot_lift_irrel; [exact d|exact e|].
    exact (certified_argument_relevance _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_whne_quot_ind_stuck; [exact d|exact e|exact (IHcert _ argument)|exact e0].
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_whne_quot_ind_irrel; [exact d|exact e|].
    exact (certified_argument_relevance _ _ _ _ t argument sorted i).
  - apply dn_whnf_ne. exact (IHcert _ source).
  - apply dn_red_type; [exact (IHcert1 _ t)|].
    exact (IHcert2 _ (computation_red_sound wfΣ hNorm hInj hHeads (IHcert1 _ t) t).1).
  - apply dn_red_term; [exact (IHcert1 _ t1)|].
    exact (IHcert2 _ (computation_red_sound wfΣ hNorm hInj hHeads (IHcert1 _ t1) t1).1).
  - destruct (PCUICConversionBoundary.inversion_tUp source) as [hA _].
    apply dn_step_up; [assumption|assumption|exact (IHcert _ hA)].
  - destruct (PCUICConversionBoundary.inversion_tUp source) as [hA _].
    apply dn_whnf_up_ne; [assumption|exact (IHcert _ hA)].
  - destruct (inversion_App_parts source) as [_ [_ [function _]]].
    destruct (inversion_tUpA_parts function) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    eapply dn_upA_beta; [eassumption|exact (IHcert _ hf)].
  - destruct (inversion_tUpA_parts source) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    apply dn_step_upA. exact (IHcert _ hf).
  - destruct (inversion_tUpA_parts source) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    apply dn_whnf_upA. exact (IHcert _ hf).
Qed.
Corollary certified_whred_computation Γ t u T
    (cert : C.whred Σ Γ t u) (typed : typing Σ Γ t T) : whred Σ Γ t u.
Proof. exact (certified_head_derivation_computation _ cert T typed). Qed.

Corollary certified_whne_computation Γ t T
    (cert : C.whne Σ Γ t) (typed : typing Σ Γ t T) : whne Σ Γ t.
Proof. exact (certified_head_derivation_computation _ cert T typed). Qed.

Corollary certified_whnf_computation Γ t T
    (cert : C.whnf Σ Γ t) (typed : typing Σ Γ t T) : whnf Σ Γ t.
Proof. exact (certified_head_derivation_computation _ cert T typed). Qed.

Corollary certified_red_type_computation Γ A B s
    (cert : C.deep_red_type Σ Γ A B s) : deep_red_type Σ Γ A B s.
Proof. exact (certified_head_derivation_computation _ cert). Qed.

Corollary certified_red_term_computation Γ t u A s
    (cert : C.deep_red_term Σ Γ t u A s) : deep_red_term Σ Γ t u A s.
Proof. exact (certified_head_derivation_computation _ cert). Qed.
End HeadComputation.
