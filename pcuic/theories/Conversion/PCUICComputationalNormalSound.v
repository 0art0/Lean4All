(* Distributed under the terms of the MIT license. *)
(** Comparison soundness for computational normalizations.
    Typing is a hypothesis of the semantic results, never a premise of
    [PCUICDeepNormal.normal_derivation]. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICNatLiteralTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICEquality PCUICAstUtils PCUICCases PCUICFixTyping
  PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICAnnotatedProjection PCUICCtxInst PCUICAnnotatedBeta PCUICRenameTyp
  PCUICConversionBoundary PCUICBranchInstantiation PCUICIrrelevantIota
  PCUICWeakeningEnvTyp PCUICSubstCongr PCUICAnnotatedSmash PCUICSubslet
  PCUICProjectionConversion PCUICSubstitution PCUICWeakeningTyp PCUICSigmaCalculus PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv
  PCUICDeepNormal PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalInjectivity PCUICQuotReductRetyping PCUICChainCollapse PCUICFieldRetyping PCUICErasedFieldRetyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalSoundness.


Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

(** Inverting typing of an annotated node should retain a typing at its
    principal type, not merely the conversion chain to the assigned type. *)
Lemma typing_principal {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ t T} (ht : typing Σ Γ t T) :
  ∑ A, head_type Σ Γ t A × typing Σ Γ t A × Chain Σ Γ A T.
Proof.
  pose proof ht as ht0. induction ht.
  all: try solve [eexists; split; [econstructor; try eassumption|];
    split; [exact ht0|constructor]].
  - destruct c0.
    eexists. split; [econstructor; eassumption|].
    split; [exact ht0|constructor].
  - destruct (IHht1 ht1) as [A0 [hhead [hprincipal ch]]].
    exists A0. split; [exact hhead|]. split; [exact hprincipal|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
  - destruct (IHht1 ht1) as [A0 [hhead [hprincipal ch]]].
    exists A0. split; [exact hhead|]. split; [exact hprincipal|].
    eapply chain_trans; [exact ch|].
    refine (chain_raise (s := s) (s' := s') _ _ _ (chain_nil _ _ _)); assumption.
  - destruct (IHht1 ht1) as [A0 [hhead [hprincipal ch]]].
    exists A0. split; [exact hhead|]. split; [exact hprincipal|].
    eapply chain_trans; [exact ch|].
    refine (chain_lower (s := s) (s' := s') _ _ _ (chain_nil _ _ _)); assumption.
Qed.

(** Two types of one term that are applied inductives convert at the first
    one's sort: the chain [typing_unique] gives collapses
    ([chain_ind_collapse]). *)
Lemma chain_ind_agree {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ i u u' l l' s s'} :
  typing Σ Γ (tInd i u l) (tSort s) -> typing Σ Γ (tInd i u' l') (tSort s') ->
  Chain Σ Γ (tInd i u l) (tInd i u' l') ->
  ind_injective_eq (Σ := Σ) Γ i u u' l l' + ind_injective_irr (Σ := Σ) Γ i u u' l l'.
Proof.
  intros hA hB ch.
  destruct (chain_ind_collapse wfΣ hNorm hInj hA ch) as [c|vn].
  - exact (type_ctor_inj_ind_injective hInj Γ i u u' l l' s s' s hA hB c).
  - right.
    destruct vn as (i0 & u0 & u0' & a & a' & md & id & v & e & e' & hd & hv & hc & hch).
    noconf e. noconf e'.
    destruct (PCUICAlphaAdmissible.inversion_tInd hA) as (md1 & id1 & _ & hd1 & cu1 & _).
    destruct (PCUICAlphaAdmissible.inversion_tInd hB) as (md2 & id2 & _ & hd2 & cu2 & _).
    assert (md1 = md /\ id1 = id) as [-> ->].
    { pose proof hd1 as hg'. pose proof hd as hg.
      unshelve eapply declared_inductive_to_gen in hg; tea.
      unshelve eapply declared_inductive_to_gen in hg'; tea.
      pose proof (declared_inductive_inj hg' hg). intuition congruence. }
    assert (md2 = md /\ id2 = id) as [-> ->].
    { pose proof hd2 as hg'. pose proof hd as hg.
      unshelve eapply declared_inductive_to_gen in hg; tea.
      unshelve eapply declared_inductive_to_gen in hg'; tea.
      pose proof (declared_inductive_inj hg' hg). intuition congruence. }
    exists md, id, v. exact (hd, (hv, (cu1, (cu2, (hc, hch))))).
Qed.

Definition atomic_whnf_origin (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf _ t n _ | nj_normal_whnf _ t n _ _ _
  | nj_neutral _ t n _ _ => forall a, normal_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_atomic_whnf_origin {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} j (h : normal_derivation Σ j) : atomic_whnf_origin j.
Proof.
  induction h; cbn [atomic_whnf_origin normal_atom] in *;
    try exact tt; try (intros atom ea; discriminate ea);
    try (intros atom ea; inversion ea; reflexivity); try assumption.
  all: try (rw read_normal_instance_encode; intros a ea; now inversion ea).
  all: intros atom ea; destruct nA; discriminate ea.
Qed.

Theorem deep_normal_whnf_atomic_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ t u A B n m nA nB s s' T a b} :
  deep_normal_whnf Σ Γ t n A nA s ->
  deep_normal_whnf Σ Γ u m B nB s' ->
  typing Σ Γ t T -> typing Σ Γ u T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros hn hm ht hu ea eb e.
  pose proof (normal_derivation_atomic_whnf_origin _ hn a ea) as ->.
  pose proof (normal_derivation_atomic_whnf_origin _ hm b eb) as ->.
  eapply normal_atoms_eqb_sound; eassumption.
Qed.

(** Proof erasure is semantically justified by the input typings and the
    proposition's sorting. It needs no typing information from normalization. *)
Theorem deep_normal_proof_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t u A n m nA nB} :
  typing Σ Γ t A -> typing Σ Γ u A -> typing Σ Γ A (tSort sSProp) ->
  deep_normal Σ Γ t n A nA sSProp ->
  deep_normal Σ Γ u m A nB sSProp ->
  normal_form_eqb Σ n m = true -> convSpec0 typing Σ Γ  t u A.
Proof.
  intros ht hu hA hn hm e. eapply conv_PI; [exact ht|exact hu|].
  exists sSProp. split; [exact hA|constructor; reflexivity].
Qed.

Lemma let_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA a A t B T} :
  typing Σ Γ (tLetIn na sA a A t B) T ->
  convSpec0 typing Σ Γ  (tLetIn na sA a A t B) (subst1 a 0 t) T.
Proof.
  intro ht. destruct (annotated_let_body ht) as [hj hb].
  pose proof (annotated_typing_boundary hb) as [sB hB].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_zeta; eassumption.
Qed.

Lemma rel_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ i body T} :
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  typing Σ Γ (tRel i) T ->
  convSpec0 typing Σ Γ  (tRel i) (lift0 (S i) body) T.
Proof.
  intros e ht. destruct (nth_error Γ i) as [decl|] eqn:ed;
    cbn in e; try discriminate.
  assert (eb : decl_body decl = Some body) by now inversion e.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_rel; [exact (typing_wf_local ht)|exact ed|exact eb].
Qed.

Lemma constant_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ c decl body u T} :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  typing Σ Γ (tConst c u) T ->
  convSpec0 typing Σ Γ  (tConst c u) body@[u] T.
Proof.
  intros hd eb ht.
  destruct (inversion_Const_parts ht) as [decl' [hd' hu]].
  assert (decl' = decl) as ->.
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_constant_to_gen in hg; tea.
    unshelve eapply declared_constant_to_gen in hg'; tea.
    exact (declared_constant_inj _ _ hg' hg). }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_delta; [exact hd|apply type_Const; eassumption || exact (typing_wf_local ht)|exact eb].
Qed.

Lemma annotated_lambda_body {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  typing Σ (Γ ,, vass na sA A) t B.
Proof. intro ht. depind ht; eauto. Qed.

Lemma annotated_lambda_principal_typing {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  typing Σ Γ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof. intro ht. depind ht; [eapply type_Lambda; eassumption|eauto..]. Qed.

Lemma annotated_lambda_parts {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ na sA sB A B t T} :
  typing Σ Γ (tLambda na sA sB A B t) T ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ×
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ×
  typing Σ (Γ ,, vass na sA A) t B.
Proof.
  intro ht. depind ht; [exact (l, (ht1, ht2))|eauto..].
Qed.

Lemma beta_subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 M (le_n 0)). apply lift0_id.
Qed.

(** Beta with COMPARED annotations, which is what a well typed redex has: the
    application and the lambda each store their own, and typing makes the two
    products related by a chain rather than identical.  [conv_beta] takes the
    lambda at the node's product, which the redex's typing supplies, and the
    body at the node's codomain in the node's context.  The latter is read off
    the lambda's own body: the two products are weakened past the node's
    binder, collapsed ([chain_product_collapse]), and the codomain chain is
    instantiated at [tRel 0]. *)
Lemma beta_step_comparison_injective {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ na sA sB A B na' sA' sB' A' B' b a T} :
  typing Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) T ->
  convSpec0 typing Σ Γ
    (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (subst1 a 0 b) T.
Proof.
  intro ht.
  destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  destruct (annotated_lambda_parts hf) as [hj' [hB' hb']].
  pose proof (annotated_lambda_principal_typing hf) as hf'.
  assert (wfΓ' : wf_local Σ (Γ ,, vass na sA A)) by exact (typing_wf_local hB).
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ' hf) as w1.
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ' hf') as w2.
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ wfΓ'
    (type_Prod Σ Γ na' A' B' sA' sB' hj' hB')) as hp.
  cbn in w1, w2, hp.
  pose proof (typing_unique wfΣ _ _ _ _ w2 w1) as ch.
  destruct (chain_product_collapse wfΣ hNorm hInj hp ch) as [chA hcod].
  pose proof (type_Rel Σ _ 0 (vass na sA A) wfΓ' eq_refl) as hRel. cbn in hRel.
  assert (hr0 : Σ ;;; Γ ,, vass na sA A |- tRel 0 : lift0 1 A').
  { exact (type_chain_with_sortings (chain_sym chA)
      (chain_target_sortings_of wfΣ _) _ hRel). }
  pose proof (hcod _ hr0) as chB.
  rw !beta_subst_rel0_lift_id in chB.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na' sA' A'])
    (Γ'' := [vass na sA A]) wfΓ' hb') as hw.
  cbn in hw.
  pose proof (substitution0 (wfΣ := wfΣ) hw hr0) as hbB.
  rw !beta_subst_rel0_lift_id in hbB.
  pose proof (type_chain_with_sortings chB (chain_target_sortings_of wfΣ _) _ hbB) as hb.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_beta; [exact hj|exact hB|exact hb|exact ha|exact hf].
Qed.

Lemma app_head_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA sB A B f f' a T} :
  typing Σ Γ (tApp na sA sB A B f a) T ->
  convSpec0 typing Σ Γ  f f' (tProd na sA sB A B) ->
  convSpec0 typing Σ Γ  (tApp na sA sB A B f a)
    (tApp na sA sB A B f' a) T.
Proof.
  intros ht hc. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_App;
    [reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact hj| | |exact hc|].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
  - exact (typing_wf_sort wfΣ hB).
  - apply conv_Refl. exact (unlift_TypUniv hj).
  - now apply conv_Refl.
  - now apply conv_Refl.
Qed.

(** A typed spine exposes the type and sort stored at each argument. *)
Lemma annotated_mkApps_argument {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ f args T n a} :
  typing Σ Γ (mkApps f args) T -> nth_error args n = Some a ->
  typing Σ Γ a.(aa_arg) a.(aa_dom) ×
  typing Σ Γ a.(aa_dom) (tSort a.(aa_sdom)).
Proof.
  induction args as [|arg args ih] in f, T, n |- *;
    intros ht hn; cbn in ht; destruct n; cbn in hn; try discriminate.
  - inversion hn; subst arg.
    destruct (annotated_mkApps_head ht) as [U hu].
    destruct (inversion_App_parts hu) as [hj [hB [hf ha]]].
    split; [exact ha|exact (unlift_TypUniv hj)].
  - eapply ih; eassumption.
Qed.

Lemma fix_step_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ mfix idx args narg fn a T} :
  typing Σ Γ (mkApps (tFix mfix idx) args) T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a -> isSortRel a.(aa_sdom) Relevant ->
  convSpec0 typing Σ Γ  (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof.
  intros ht eu ec ea er.
  destruct (annotated_mkApps_argument ht ea) as [ha hA].
  eapply conv_fix; [exact ht|exact eu|exact ec|exact ea|exact ha|].
  exists a.(aa_sdom). exact (hA, box er).
Qed.

Lemma app_argument_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na sA sB A B f a a' T} :
  typing Σ Γ (tApp na sA sB A B f a) T ->
  convSpec0 typing Σ Γ  a a' A ->
  convSpec0 typing Σ Γ  (tApp na sA sB A B f a)
    (tApp na sA sB A B f a') T.
Proof.
  intros ht hc. destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_App;
    [reflexivity|apply eq_sort_refl| |apply eq_sort_refl| |exact hj| | | |exact hc].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hj)).
  - exact (typing_wf_sort wfΣ hB).
  - apply conv_Refl. exact (unlift_TypUniv hj).
  - now apply conv_Refl.
  - now apply conv_Refl.
Qed.

Lemma mkApps_head_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ f g args :
  (forall A, typing Σ Γ f A -> convSpec0 typing Σ Γ  f g A) ->
  forall T, typing Σ Γ (mkApps f args) T ->
    convSpec0 typing Σ Γ  (mkApps f args) (mkApps g args) T.
Proof.
  intros hf. induction args using rev_ind; intros T ht.
  - exact (hf T ht).
  - rw !mkApps_app /= in ht |- *.
    apply (app_head_comparison_sound wfΣ ht).
    apply IHargs. exact (annotated_app_head ht).
Qed.

Lemma mkApps_argument_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ f pre a suffix a' T} :
  typing Σ Γ (mkApps f (pre ++ a :: suffix)) T ->
  (forall A, typing Σ Γ a.(aa_arg) A ->
    convSpec0 typing Σ Γ  a.(aa_arg) a' A) ->
  convSpec0 typing Σ Γ  (mkApps f (pre ++ a :: suffix))
    (mkApps f (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) a' :: suffix)) T.
Proof.
  intros ht ha. rw !mkApps_app /= in ht |- *.
  eapply mkApps_head_comparison_sound; [exact wfΣ| |exact ht].
  intros U hu. apply (app_argument_comparison_sound wfΣ hu).
  apply ha. exact (annotated_app_argument hu).
Qed.

Lemma projection_scrutinee_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s c c' T} :
  typing Σ Γ (tProj p u pars s c) T ->
  (forall A, typing Σ Γ c A -> convSpec0 typing Σ Γ  c c' A) ->
  convSpec0 typing Σ Γ  (tProj p u pars s c) (tProj p u pars s c') T.
Proof.
  intros ht hc.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hct [hlen [hi [hs [hcompat hr]]]]]]]]]]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_Proj;
    [exact hd|apply eq_sort_refl| |apply cmp_universe_instance_refl; intro z; reflexivity
    |exact cu|exact cu|exact hlen|exact hs| |exact (hc _ hct)|exact hcompat].
  - exact (typing_wf_sort wfΣ hs).
  - exact (conv_ctx_inst_refl hi).
Qed.

Lemma case_predicate_comparison_refl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ ci p ps md id indices} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices
    (case_predicate_context ci.(ci_ind) md id p) ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ->
  conv_predicate (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
    (eq_universe Σ ) Γ p p (List.rev (ind_telescope md id p.(puinst))) ps.
Proof.
  intros hs hp. destruct hs.
  unfold conv_predicate. repeat split.
  - rw indices_eq. exact (conv_ctx_inst_refl ind_inst).
  - apply cmp_universe_instance_refl. intro z. reflexivity.
  - reflexivity.
  - apply conv_Refl. rw -(case_predicate_context_eq conv_pctx). exact hp.
Qed.

Lemma case_branches_comparison_refl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ ci p ps md id ptm brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id ptm brs ->
  ∑ typs, conv_branches (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
    Γ p brs brs typs.
Proof.
  intros hb. destruct hb as [hw hb]. clear hw.
  induction hb as [|i cd br cds brs hb hbs ih].
  - exists []. constructor.
  - destruct ih as [typs ih]. destruct hb as [he [hctx [hbody hsort]]].
    exists ((case_branch_type ci.(ci_ind) md id p br ptm i cd).2 :: typs).
    constructor; [|exact ih]. split; [reflexivity|].
    apply conv_Refl. rw case_branch_type_fst (case_branch_context_eq he) in hbody.
    exact hbody.
Qed.

Lemma annotated_case_parts {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ ci p c brs T} : typing Σ Γ (tCase ci p c brs) T ->
  ∑ ps md id,
    declared_inductive Σ ci.(ci_ind) md id ×
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ×
    typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
      (case_predicate_context ci.(ci_ind) md id p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs.
Proof.
  intros ht. depind ht.
  - assert (eidx : p.(pindices) = indices) by (destruct c0; assumption).
    subst indices. exists ps, mdecl, idecl. exact (d, (ht1, (ht2, (c0, c1)))).
  - eauto.
  - eauto.
  - eauto.
Qed.

Lemma case_scrutinee_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c c' brs T} :
  typing Σ Γ (tCase ci p c brs) T ->
  (forall A, typing Σ Γ c A -> convSpec0 typing Σ Γ  c c' A) ->
  convSpec0 typing Σ Γ  (tCase ci p c brs) (tCase ci p c' brs) T.
Proof.
  intros ht he. destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (he _ hc) as cc.
  pose proof (conv_typing wfΣ _  _ _ _ cc).2 as hc'.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (case_type_sorting hd hp hs hc') as hsort'.
  pose proof (case_type_scrutinee_conv hd hp hs hc hc' cc) as cty.
  assert (hendpoint : typing Σ Γ (tCase ci p c' brs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)).
  { eapply type_Conv; [eapply type_Case; eassumption|exact hsort|].
    now apply conv_Sym. }
  destruct (case_branches_comparison_refl hb) as [typs hbr].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_Case;
    [exact hd|apply eq_sort_refl|exact hp|exact hs|exact hb|exact hsort
    |exact hp|exact hs|exact hb|exact (case_predicate_comparison_refl hs hp)
    |exact cc|exact hbr|exact hendpoint].
Qed.

(** The walk over a constructor's arguments, read off its typing.  The iota
    and projection comparisons need that walk at the instance the ELIMINATOR
    records, while the reduction rules only compare the two instances. *)
Lemma constructor_telescope_typing {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)).
Proof.
  intros hd ht. depind ht.
  - assert (mdecl = md /\ idecl = id /\ cdecl = cd) as [-> [-> ->]].
    { pose proof hd as hg. pose proof d as hg'.
      unshelve eapply declared_constructor_to_gen in hg; tea.
      unshelve eapply declared_constructor_to_gen in hg'; tea.
      pose proof (declared_constructor_inj hg' hg). intuition congruence. }
    assumption.
  - eauto.
  - eauto.
  - eauto.
Qed.

(** Transport the recovered constructor telescope across compared instances. *)
Lemma constructor_telescope_at_compared_instance {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ind k u v args T md id cd} :
  declared_constructor Σ (ind, k) md id cd ->
  typing Σ Γ (tConstruct ind k u args) T ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd v)).
Proof.
  intros hd ht hv he.
  pose proof (constructor_telescope_typing wfΣ hd ht) as ha.
  unfold cstr_telescope in ha |- *.
  rw -subst_instance_app_ctx in ha.
  rw -subst_instance_app_ctx.
  exact (ctx_inst_instances (conv_boundary_ind_lookup (proj1 hd))
    (constructor_instance_consistent hd ht) hv he (typing_wf_local ht)
    (conv_boundary_cstr_telescope_decl hd) ha).
Qed.

(** The principal sort of an applied inductive node is the DECLARATION's own
    sort at the instance the node records, and it does not read the node's
    arguments. *)
Lemma annotated_ind_node_sort {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ i u args mdecl idecl T} :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (tInd i u args) T ->
  typing Σ Γ (tInd i u args) (tSort idecl.(ind_sort)@[u]).
Proof.
  intros hd ht.
  destruct (typing_principal ht) as [A [hhead [hA _]]].
  rw (head_type_unique wfΣ hhead (head_Ind Σ Γ i u args mdecl idecl hd)) in hA.
  exact hA.
Qed.

(** The relevance the declaration records IS the relevance of the node's type,
    which is what [conv_iota_rel] and [conv_iota_irrel] ask for.  The arity
    spine is not needed for this direction: the node's principal sort is the
    declared sort at the node's instance, substituting an instance does not
    change a sort's relevance ([relevance_subst_eq]), and the declaration's
    relevance agrees with its sort by [ind_relevance_compat]. *)
Lemma annotated_ind_declared_relevance {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ i u args mdecl idecl T r} :
  declared_inductive Σ i mdecl idecl ->
  idecl.(ind_relevance) = r ->
  typing Σ Γ (tInd i u args) T ->
  ∑ s, typing Σ Γ (tInd i u args) (tSort s) × Box (isSortRel s r).
Proof.
  intros hd hr ht.
  exists idecl.(ind_sort)@[u]. split; [exact (annotated_ind_node_sort wfΣ hd ht)|].
  constructor. rw relevance_subst_eq -hr.
  exact (ind_relevance_compat (on_declared_inductive hd).2).
Qed.

Lemma annotated_ind_is_relevant {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ i u args mdecl idecl T} :
  declared_inductive Σ i mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  typing Σ Γ (tInd i u args) T ->
  is_relevant typing Σ Γ (tInd i u args).
Proof. exact (annotated_ind_declared_relevance wfΣ). Qed.

Lemma annotated_ind_is_irrelevant {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ i u args mdecl idecl T} :
  declared_inductive Σ i mdecl idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  typing Σ Γ (tInd i u args) T ->
  is_irrelevant typing Σ Γ (tInd i u args).
Proof. exact (annotated_ind_declared_relevance wfΣ). Qed.

(** Iota at a relevant inductive.  A branch is read at the PREDICATE's
    instance, so the walk over the constructor's arguments is transported there
    from the instance the scrutinee records, which the reduction rule only
    compares with it.  The one premise of [conv_iota_rel] left over is the
    equation saying that the constructor node's declared type IS the type the
    scrutinee is used at, which is what splits the arguments into the
    predicate's parameters and pins the motive's indices;
    [iota_step_comparison_injective] below discharges that too. *)
Lemma iota_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br mdecl idecl cdecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  cstr_node_type ci.(ci_ind) mdecl cdecl p.(puinst) args
    = tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ
    (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros hd hrel hbr hlen eu hcd enode ht.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eu) as hu.
  destruct (annotated_case_parts ht) as [ps [md [id [hdi [hp [hc [hs hb]]]]]]].
  assert (md = mdecl /\ id = idecl) as [-> ->].
  { pose proof hdi as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (hv : consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst))
    by (destruct hs; assumption).
  pose proof (constructor_telescope_at_compared_instance wfΣ
    (conj hd hcd) hc hv hu) as hargs.
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (annotated_ind_is_relevant wfΣ hd hrel hI) as hirl.
  pose proof (case_type_sorting hdi hp hs hc) as hsort.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_iota_rel; [exact hd|exact hu|exact hrel|exact hc|exact hirl
    |exact hcd|exact hargs|exact enode|exact hp|exact hs|exact hb|exact hsort
    |exact hbr|exact hlen].
Qed.

(** Iota at an irrelevant inductive.  The one premise the reduction does not
    carry is the conversion between the node's result type and the branch's
    type, of which the rule's equality of normal forms is the algorithmic form.
    Everything else is read off the redex's typing and off the declaration data
    the reduction rule already carries, the irrelevance of the scrutinee's TYPE
    included: [annotated_ind_is_irrelevant] reads it off the declared
    relevance the rule carries. *)
Lemma irrelevant_iota_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c brs T}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  constructor_fields_are_proofs d.(ic_cdecl) = true ->
  convSpec0 typing Σ (ic_context d)  (ic_left d) (ic_right d)
    (tSort p.(psort)) ->
  typing Σ Γ (tCase ci p c brs) T ->
  convSpec0 typing Σ Γ  (tCase ci p c brs) (ic_reduct d) T.
Proof.
  intros fields hguard ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = d.(ic_mdecl) /\ id = d.(ic_idecl)) as [-> ->].
  { pose proof hd as hg. pose proof (ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (hcd : nth_error d.(ic_idecl).(ind_ctors) 0 = Some d.(ic_cdecl))
    by (rw (ic_one_constructor d); reflexivity).
  assert (hbr : nth_error brs 0 = Some d.(ic_branch))
    by exact (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)).
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (annotated_ind_is_irrelevant wfΣ (ic_declared d)
    (ic_relevance d) hI) as hirl.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_iota_irrel; [exact (ic_declared d)|exact (ic_relevance d)
    |exact (ic_elimination d)|exact fields|exact hc|exact hirl|exact hp|exact hs|exact hb
    |exact hsort|exact hcd|exact hbr|exact hguard].
Qed.

(** Projection of a constructor.  As at iota, the field's type is read off the
    PROJECTION node's instance while the scrutinee's typing walks the
    constructor's arguments at its own, so the walk is transported.  The
    equation pinning the constructor node's declared type, and the typing of
    the projected argument at the node's type, are the two premises of
    [conv_proj] that remain. *)
Lemma proj_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ p u pars s args u' arg mdecl idecl cdecl pdecl T} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  convSpec0 typing Σ Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros e eu hd enode ht harg.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _)
    (normal_form_eqb_sym Σ _ _ eu)) as hu.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd' [cu [hc _]]]]]]].
  assert (md = mdecl /\ id = idecl /\ cd = cdecl /\ pd = pdecl)
    as [-> [-> [-> ->]]].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_projection_to_gen in hg; tea.
    unshelve eapply declared_projection_to_gen in hg'; tea.
    pose proof (declared_projection_inj hg' hg). intuition congruence. }
  pose proof (constructor_telescope_at_compared_instance wfΣ
    (declared_projection_constructor' hd) hc cu hu) as hargs.
  eapply conv_proj;
    [exact ht|exact harg|exact e|exact hd|exact hargs|exact enode].
Qed.

(** * Why the eliminators' equations are a normal form and not a restriction

    [conv_beta] shares the application's annotation with the lambda's, and
    [conv_iota_rel] and [conv_proj] ask for the constructor node's declared
    type to BE the type the eliminator reads.  Typing supplies all three only
    up to conversion, so each looks like a restriction on which terms reduce.
    It is not one.  In each case the general redex is reached from the aligned
    one by the NODE CONGRUENCES, whose premises are comparisons, and the reduct
    is LITERALLY unchanged by the alignment:

    - beta substitutes the argument the application carries, so aligning the
      lambda's annotation with the application's leaves [t{0 := a}] alone.
      This is proved: [beta_step_comparison_injective] above.
    - iota and a projection read only the arguments PAST the parameters, and a
      branch's context is built from the PREDICATE's parameters, never from the
      constructor's.  [iota_red_parameters_free] and
      [nth_error_parameters_free] below are that fact.

    So the equations stay in the specification, where they keep the rules'
    conversion boundary unconditional, and the general case is a THEOREM proved
    from [DeepTypeCtorInjStatement], which is where an injectivity argument belongs:
    [beta_step_comparison_injective] above,
    [proj_step_comparison_injective] and [iota_step_comparison_injective]
    below.  [conv_zeta] has nothing of the kind to decide: a [tLetIn] node
    carries one copy of each annotation. *)

(** A two-sided telescope walk, built from a one-sided one and a pointwise
    comparison of the two argument lists.  Each comparison is taken in the
    retypable form, so it can be read at the telescope's own type for that
    argument, which is the type the walk demands. *)
Definition retypable_conv {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ t t' : Type :=
  forall A, typing Σ Γ t A -> convSpec0 typing Σ Γ  t t' A.

Lemma conv_ctx_inst_of_All2 {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ args args' Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (retypable_conv Σ Γ) args args' ->
  conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A) Γ args args' Ξ.
Proof.
  intro h.
  induction h as [|na sd t i inst Ξ' hi h ih|na sd b t inst Ξ' h ih] in args' |- *;
    intro ha.
  - depelim ha. constructor.
  - depelim ha. constructor; [now auto|now auto].
  - constructor. now auto.
Qed.

(** The converse reading: comparisons recovered from a walk come at the
    telescope's type, and are read at any type the left argument has. *)
Lemma conv_ctx_inst_All2_retypable {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args args' Ξ} :
  conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A) Γ args args' Ξ ->
  All2 (retypable_conv Σ Γ) args args'.
Proof.
  intro h. eapply All2_impl; [exact (conv_ctx_inst_All2 h)|].
  intros t t' [A hc] B hB. exact (conversion_retype wfΣ hc hB).
Qed.

Lemma All2_retypable_refl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ} args :
  All2 (retypable_conv Σ Γ) args args.
Proof.
  induction args as [|a args ih]; constructor; [|exact ih].
  intros A hA. now apply conv_Refl.
Qed.

(** [iota_red] reads only the arguments past the parameters, and the branch's
    context is instantiated at the PREDICATE's parameters, so replacing a
    constructor's parameters by the predicate's leaves the reduct alone. *)
Lemma iota_red_parameters_free npar p pars args br :
  #|pars| = npar ->
  iota_red npar p (pars ++ List.skipn npar args) br = iota_red npar p args br.
Proof.
  intro e. unfold iota_red.
  now rw (skipn_all_app_eq npar pars (List.skipn npar args) (eq_sym e)).
Qed.

(** The same fact for a projection: the projected field sits past the
    parameters. *)
Lemma nth_error_parameters_free {A : Type} npars k (pars args : list A) :
  #|pars| = npars ->
  nth_error (pars ++ List.skipn npars args) (npars + k) = nth_error args (npars + k).
Proof.
  intro e.
  rw (nth_error_app_ge pars (List.skipn npars args) (npars + k) ltac:(lia)).
  rw e. replace (npars + k - npars) with k by lia.
  now rw nth_error_skipn.
Qed.

(** An argument list whose parameters are the eliminator's satisfies the
    equation the specification rules ask for, with the indices the node itself
    computes. *)
Lemma cstr_node_type_aligned ind mdecl cdecl u pars rest :
  #|pars| = context_assumptions mdecl.(ind_params) ->
  cstr_node_type ind mdecl cdecl u (pars ++ rest)
    = tInd ind u (pars ++ cstr_node_indices ind mdecl cdecl u (pars ++ rest)).
Proof.
  intro e. unfold cstr_node_type.
  now rw (firstn_app_left (context_assumptions mdecl.(ind_params)) pars rest
    (eq_sym e)).
Qed.

(** The same walk with both endpoints typed, which is the form the
    substitution machinery of [conv_ctx_inst_subslet] consumes. *)
Lemma conv_ctx_inst_typed_of_All2 {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ args args' Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (retypable_conv Σ Γ) args args' ->
  conv_ctx_inst (@typed_conv cf gc Σ) Γ args args' Ξ.
Proof.
  intro h.
  induction h as [|na sd t i inst Ξ' hi h ih|na sd b t inst Ξ' h ih] in args' |- *;
    intro ha.
  - depelim ha. constructor.
  - depelim ha. constructor; [|now auto].
    match goal with r : retypable_conv _ _ _ _ |- _ =>
      pose proof (r t hi) as hcv end.
    exact (hcv, (hi, (conv_typing wfΣ _  _ _ _ hcv).2)).
  - constructor. now auto.
Qed.

(** A projectable inductive has no indices, so a constructor of a record has
    none either and its node type is the inductive applied to the parameters
    alone. *)
Lemma record_cstr_indices_nil {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {p mdecl idecl cdecl pdecl} :
  declared_projection Σ p mdecl idecl cdecl pdecl -> cdecl.(cstr_indices) = [].
Proof.
  intro hd.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (on_projs_noidx _ _ _ _ _ _ hps) as hnoidx.
  pose proof (declared_constructor_indices_length
    (declared_projection_constructor' hd)) as hlen.
  assert (ei : idecl.(ind_indices) = [])
    by (destruct idecl.(ind_indices); [reflexivity|discriminate hnoidx]).
  rw ei /= in hlen.
  destruct cdecl.(cstr_indices); [reflexivity|discriminate hlen].
Qed.

(** The equation [conv_proj] asks for, once the constructor's parameters are
    the projection node's. *)
Lemma cstr_node_type_record_aligned {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {p mdecl idecl cdecl pdecl u pars rest} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|pars| = mdecl.(ind_npars) ->
  cstr_node_type p.(proj_ind) mdecl cdecl u (pars ++ rest)
    = tInd p.(proj_ind) u pars.
Proof.
  intros hd hlen.
  assert (hpars : #|pars| = context_assumptions mdecl.(ind_params)).
  { rw hlen.
    pose proof (on_declared_inductive
      (proj1 (declared_projection_constructor' hd))) as [oi _].
    exact (eq_sym (onNpars oi)). }
  rw (cstr_node_type_aligned p.(proj_ind) mdecl cdecl u pars rest hpars).
  rw /cstr_node_indices (record_cstr_indices_nil wfΣ hd) /= app_nil_r.
  reflexivity.
Qed.

(** ** The constructor of a redex, seen at the node its observer names

    A constructor typed at a node [tInd i u' (pars' ++ idx')] was built at a
    node of its own, [tInd i u (firstn n args ++ _)], and the two agree
    ([chain_ind_agree]).  Where they agree up to conversion the parameters
    convert and [conv_Construct] aligns the constructor; in a cumulative block
    they agree up to the chain of TO_REVIEW 128, and the alignment is
    [conv_Construct_irr] over the retyped fields ([ctor_align_parts]). *)
Lemma ctor_node_align {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ i k u args mdecl idecl cdecl u' pars' idx'} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  #|pars'| = context_assumptions mdecl.(ind_params) ->
  context_assumptions mdecl.(ind_params) <= #|args| ->
  typing Σ Γ (tConstruct i k u args) (tInd i u' (pars' ++ idx')) ->
  let n := context_assumptions mdecl.(ind_params) in
  let nidx := cstr_node_indices i mdecl cdecl u' (pars' ++ List.skipn n args) in
  convSpec0 typing Σ Γ (tConstruct i k u args)
    (tConstruct i k u' (pars' ++ List.skipn n args)) (tInd i u' (pars' ++ idx'))
  × typing Σ Γ (tConstruct i k u' (pars' ++ List.skipn n args))
      (tInd i u' (pars' ++ nidx))
  × All2 (retypable_conv Σ Γ) (pars' ++ idx') (pars' ++ nidx).
Proof.
  intros hdc hnp hnargs hc n nidx. subst nidx.
  pose proof (proj1 hdc) as hd.
  destruct (typing_principal hc) as [A [hhead [hA ch]]].
  assert (eA : A = cstr_node_type i mdecl cdecl u args)
    by exact (head_type_unique wfΣ hhead
      (head_Construct Σ Γ i k u args mdecl idecl cdecl hdc)).
  rw eA in hA. rw eA in ch. clear eA hhead.
  pose proof (annotated_typing_boundary hA) as [rA hAs].
  pose proof (annotated_typing_boundary hc) as [rI hI].
  change (cstr_node_type i mdecl cdecl u args)
    with (tInd i u (List.firstn n args ++ cstr_node_indices i mdecl cdecl u args))
    in hAs, ch.
  destruct (PCUICAlphaAdmissible.inversion_tInd hI) as (md2 & id2 & hw & hd2 & cup & hwI).
  assert (md2 = mdecl /\ id2 = idecl) as [-> ->].
  { pose proof hd2 as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  destruct (PCUICAlphaAdmissible.inversion_tInd hAs) as (md1 & id1 & _ & hd1 & cu0 & hwA).
  assert (md1 = mdecl /\ id1 = idecl) as [-> ->].
  { pose proof hd1 as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  clear hd1 hd2.
  assert (hfn : #|List.firstn n args| = n) by (rw length_firstn; lia).
  pose proof (constructor_telescope_typing wfΣ hdc hc) as htel.
  destruct (chain_ind_agree wfΣ hNorm hInj hAs hI ch) as [ag|ag].
  - destruct ag as [md1 [id1 [hd1 [cu1 [cu2 [ce cw]]]]]].
    pose proof (conv_ctx_inst_All2_retypable wfΣ cw) as ha0.
    assert (heqp : #|List.firstn n args| = #|pars'|) by lia.
    destruct (All2_app_inv _ _ _ _ _ _ _ heqp ha0) as [hapar haidx].
    pose proof (All2_app _ _ _ _ _ _ _ hapar
      (All2_retypable_refl (Σ := Σ) (Γ := Γ) (List.skipn n args))) as ha'.
    rw firstn_skipn in ha'.
    pose proof (conv_ctx_inst_of_All2 htel ha') as hcw.
    assert (hal : convSpec0 typing Σ Γ (tConstruct i k u args)
        (tConstruct i k u' (pars' ++ List.skipn n args))
        (tInd i u' (pars' ++ idx'))).
    { eapply conversion_retype; [exact wfΣ| |exact hc].
      eapply conv_Construct;
        [exact hw|exact hdc|exact cu0|exact cup|exact ce|exact hcw]. }
    pose proof (conv_typing wfΣ _ _ _ _ hal).2 as hc'.
    destruct (typing_principal hc') as [A2 [hhead2 [hA2 ch2]]].
    assert (eA2 : A2 = cstr_node_type i mdecl cdecl u' (pars' ++ List.skipn n args))
      by exact (head_type_unique wfΣ hhead2
        (head_Construct Σ Γ i k u' (pars' ++ List.skipn n args) mdecl idecl cdecl hdc)).
    rw eA2 in hA2.
    rw (cstr_node_type_aligned i mdecl cdecl u' pars' (List.skipn n args) hnp) in hA2.
    pose proof (annotated_typing_boundary hA2) as [rB hBs].
    split; [exact hal|]. split; [exact hA2|].
    apply All2_app; [apply All2_retypable_refl|].
    destruct (chain_ind_agree wfΣ hNorm hInj hI hBs
      (typing_unique wfΣ _ _ _ _ hc' hA2)) as [ag2|ag2].
    + destruct ag2 as [md3 [id3 [hd3 [_ [_ [_ cw2]]]]]].
      pose proof (conv_ctx_inst_All2_retypable wfΣ cw2) as ha2.
      exact (All2_app_inv _ _ _ _ _ _ _ eq_refl ha2).2.
    + destruct ag2 as (md3 & id3 & v & hd3 & hv & _ & _ & _ & hch).
      assert (md3 = mdecl /\ id3 = idecl) as [-> ->].
      { pose proof hd3 as hg'. pose proof hd as hg.
        unshelve eapply declared_inductive_to_gen in hg; tea.
        unshelve eapply declared_inductive_to_gen in hg'; tea.
        pose proof (declared_inductive_inj hg' hg). intuition congruence. }
      pose proof (ind_var_no_let wfΣ _ _ _ _ hv) as hnl.
      assert (hl' : #|pars'| = #|mdecl.(ind_params)|) by lia.
      exact (node_indices_conv hl' hl' hch (ind_var_other_indices wfΣ _ _ _ _ hv)).
  - destruct ag as (md1 & id1 & v & hd1 & hv & _ & _ & hcv & hch).
    assert (md1 = mdecl /\ id1 = idecl) as [-> ->].
    { pose proof hd1 as hg'. pose proof hd as hg.
      unshelve eapply declared_inductive_to_gen in hg; tea.
      unshelve eapply declared_inductive_to_gen in hg'; tea.
      pose proof (declared_inductive_inj hg' hg). intuition congruence. }
    pose proof (ind_var_no_let wfΣ _ _ _ _ hv) as hnl.
    pose proof (firstn_skipn n args) as ea.
    set (pars := List.firstn n args) in *. set (fields := List.skipn n args) in *.
    assert (hl : #|pars| = #|mdecl.(ind_params)|) by lia.
    assert (hl' : #|pars'| = #|mdecl.(ind_params)|) by lia.
    rewrite -ea in htel, hch, ch, hwA, hc |- *.
    assert (hp : ctx_inst (typing Σ) Γ pars'
        (List.rev (subst_instance u' mdecl.(ind_params)))).
    { pose proof hwI as h0.
      rewrite /ind_telescope subst_instance_app_ctx /app_context rev_app_distr in h0.
      destruct (PCUICCtxInst.ctx_inst_app_inv h0) as [dom _].
      rewrite context_assumptions_rev context_assumptions_subst_instance in dom.
      rewrite firstn_app_left in dom; [lia|]. exact dom. }
    pose proof (All_app (ctx_inst_All hwA)).2 as hty.
    destruct (ctor_align_parts wfΣ hNorm hInj hw hdc (ind_var_movable _ _ _ _ hv).1 cu0 cup hl hl' hch ch hp htel hty)
      as [hwalk [hA2 hidx]].
    assert (hall : All2 (retypable_conv Σ Γ) (pars' ++ idx')
        (pars' ++ cstr_node_indices i mdecl cdecl u' (pars' ++ fields)))
      by (apply All2_app; [apply All2_retypable_refl|exact hidx]).
    split; [|split; [exact hA2|exact hall]].
    assert (hcI : convSpec0 typing Σ Γ (tInd i u' (pars' ++ idx'))
        (tInd i u' (pars' ++ cstr_node_indices i mdecl cdecl u' (pars' ++ fields)))
        (tSort (idecl.(ind_sort)@[u']))).
    { eapply conv_Ind; [exact hw|exact hd|exact cup|exact cup|reflexivity
        |exact (conv_ctx_inst_of_All2 hwI hall)]. }
    assert (hvar : mdecl.(ind_variance) = Some v).
    { unfold ind_var in hv. destruct (ind_movable i mdecl idecl); [exact hv|discriminate]. }
    pose proof (on_declared_inductive hd) as [oi _].
    eapply conv_Construct_irr with (v := v);
      [exact hw|exact hdc|exact hvar|exact cu0|exact cup|exact hcv
      |rw -(onNpars oi); lia|rw -(onNpars oi); lia|exact hc| |].
    + eapply type_Conv; [exact hA2|exact (conv_typing wfΣ _ _ _ _ hcI).1|].
      apply conv_Sym. exact hcI.
    + exact (conv_ctx_inst_of_All2 htel (All2_retypable_refl (Σ := Σ) (Γ := Γ) _)).
Qed.

(** Projection of a constructor whose parameters are only CONVERTIBLE to the
    node's, which is all a well-typed redex gives: the general case of
    [proj_step_comparison_sound].  The constructor's parameters are aligned with
    the node's by [conv_Construct], whose premises are the comparisons
    [DeepTypeCtorInjStatement] reads off the two types the scrutinee has, and the projected
    field sits past the parameters, so the reduct is the SAME term on both
    sides.  This is why the equation in [conv_proj] is a normal form of the
    rule and not a restriction on which terms reduce. *)
Theorem proj_step_comparison_injective {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ p u pars s args u' arg T} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  typing Σ Γ arg T ->
  convSpec0 typing Σ Γ
    (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros e eu ht harg.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc [hlen [hip [hsf [hcompat hr]]]]]]]]]]].
  pose proof (declared_projection_constructor' hd) as hdc.
  pose proof (constructor_instance_consistent hdc hc) as cu'.
  set (n := context_assumptions md.(ind_params)).
  assert (enpars : #|pars| = p.(proj_npars))
    by (rw hlen; exact (proj2 (proj2 hd))).
  assert (en : n = p.(proj_npars)).
  { pose proof (on_declared_inductive (proj1 hdc)) as [oi _].
    rw /n (onNpars oi). exact (proj2 (proj2 hd)). }
  assert (hnargs : n <= #|args|).
  { pose proof (nth_error_Some_length e). lia. }
  (* align the constructor with the node the projection names *)
  assert (hc0 : typing Σ Γ (tConstruct p.(proj_ind) 0 u' args)
      (tInd p.(proj_ind) u (pars ++ []))) by (rw app_nil_r; exact hc).
  destruct (ctor_node_align wfΣ hNorm hInj hdc (eq_trans enpars (eq_sym en))
    hnargs hc0) as [hal _].
  fold n in hal. rw app_nil_r in hal.
  pose proof (projection_scrutinee_comparison_sound wfΣ ht
    (fun B hB => conversion_retype wfΣ hal hB)) as hscr.
  (* the aligned redex satisfies the equation, and reduces to the same term *)
  assert (e' : nth_error (pars ++ List.skipn n args)
      (p.(proj_npars) + p.(proj_arg)) = Some arg).
  { rw en (nth_error_parameters_free p.(proj_npars) p.(proj_arg) pars args enpars).
    exact e. }
  eapply conv_Trans;
    [exact (wf_local_closed_context (typing_wf_local ht))|exact hscr|].
  eapply (proj_step_comparison_sound wfΣ);
    [exact e'|apply normal_form_eqb_refl|exact hd
    |exact (cstr_node_type_record_aligned wfΣ hd hlen)
    |exact (conv_typing wfΣ _  _ _ _ hscr).2|exact harg].
Qed.

(** Iota at a relevant inductive whose constructor's parameters are only
    CONVERTIBLE to the predicate's, which is all a well-typed redex gives: the
    general case of [iota_step_comparison_sound].  Two alignments are needed and
    the reduct sees neither.  The constructor's parameters are aligned with the
    predicate's by [conv_Construct], and the PREDICATE's indices are aligned
    with the ones the aligned constructor node computes, by [conv_Case]:
    [conv_predicate] compares [pparams ++ pindices] along the declared
    telescope, which is the walk [DeepTypeCtorInjStatement] returns, and [iota_red] reads
    [pparams] and [puinst] but never [pindices].  Changing [pindices] alone also
    leaves the predicate context and the motive alone, so every other premise of
    the case congruence is the one the original node carries. *)
Theorem iota_step_comparison_injective {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ ci k u args p brs br mdecl idecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  convSpec0 typing Σ Γ  (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
    (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros hd hrel hbr hlen ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hdi [hp [hc [hs hb]]]]]]].
  assert (md = mdecl /\ id = idecl) as [-> ->].
  { pose proof hdi as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  destruct (inversion_tConstruct_decl hc) as (md0 & id0 & cdecl & hdc & cu0).
  assert (md0 = mdecl /\ id0 = idecl) as [-> ->].
  { pose proof (proj1 hdc) as hg'. pose proof hd as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  set (n := context_assumptions mdecl.(ind_params)).
  assert (hnp : #|p.(pparams)| = n).
  { destruct hs as [enpars wfpr _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    rw /n (onNpars oi). exact (proj1 wfpr). }
  assert (hnargs : n <= #|args|).
  { pose proof hs as hs0. destruct hs0 as [enpars _ _ _ _ _ _ _ _ _ _ _].
    pose proof (on_declared_inductive hd) as [oi _].
    rw /n (onNpars oi) enpars. lia. }
  assert (cup : consistent_instance_ext Σ mdecl.(ind_universes) p.(puinst))
    by (destruct hs; assumption).
  (* align the constructor with the predicate's node *)
  destruct (ctor_node_align wfΣ hNorm hInj hdc hnp hnargs hc) as [hal [hA2 ha2]].
  fold n in hal, hA2, ha2.
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (conv_typing wfΣ _  _ _ _ hal).2 as hc'.
  pose proof (annotated_typing_boundary hA2) as [rB hBs].
  set (nidx := cstr_node_indices ci.(ci_ind) mdecl cdecl p.(puinst)
    (p.(pparams) ++ List.skipn n args)) in *.
  pose proof (typing_wf_local hc) as hw.
  destruct (All2_app_inv _ _ _ _ _ _ _
    (eq_refl : #|p.(pparams)| = #|p.(pparams)|) ha2) as [hapar2 haidx2].
  pose proof hs as hs0.
  destruct hs0 as [enpars wfpr consp wfpctx convpctx allowelim elimrel indinst
    notcofin noeta eqindices eqsort].
  assert (encp : n = ci.(ci_npar)).
  { pose proof (on_declared_inductive hd) as [oi _].
    rw /n (onNpars oi). exact enpars. }
  pose proof (conv_ctx_inst_subslet (conv_boundary_ind_telescope hw hd cup).1
    (conv_ctx_inst_typed_of_All2 wfΣ indinst ha2)) as [indinst' _].
  clear hdi eqindices ha2 hapar2.
  (* only [pindices] changes, so the predicate context and the motive stay *)
  set (p' := mk_predicate p.(pparams) nidx p.(psort) p.(puinst) p.(pcontext)
    p.(preturn)).
  assert (epc : case_predicate_context ci.(ci_ind) mdecl idecl p'
    = case_predicate_context ci.(ci_ind) mdecl idecl p) by reflexivity.
  assert (emot : case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p'
    = case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
    by (rw epc; reflexivity).
  assert (hs' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p'
      ps mdecl idecl nidx (case_predicate_context ci.(ci_ind) mdecl idecl p')).
  { constructor; try assumption; reflexivity. }
  assert (hp' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p')
    p'.(preturn) (tSort ps)) by exact hp.
  assert (hb' : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps
      mdecl idecl
      (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p') p') brs).
  { pose proof hb as hb0. destruct hb0 as [hwbrs hbrsty].
    constructor; [exact hwbrs|exact hbrsty]. }
  assert (hc'' : typing Σ Γ (tConstruct ci.(ci_ind) k p'.(puinst)
      (p'.(pparams) ++ List.skipn n args))
    (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices))))
    by exact hA2.
  pose proof (conv_ctx_inst_of_All2 indinst (All2_app _ _ _ _ _ _ _
    (All2_retypable_refl (Σ := Σ) (Γ := Γ) p.(pparams)) haidx2)) as cpredw.
  assert (cpred : conv_predicate
      (fun Γ0 t v A => convSpec0 typing Σ Γ0  t v A)
      (eq_universe Σ ) Γ p p'
      (List.rev (ind_telescope mdecl idecl p.(puinst))) ps).
  { unfold conv_predicate. repeat split.
    - exact cpredw.
    - apply cmp_universe_instance_refl. intro z. reflexivity.
    - reflexivity.
    - apply conv_Refl. rw -(case_predicate_context_eq convpctx). exact hp. }
  pose proof (All2_app _ _ _ _ _ _ _
    (All2_retypable_refl (Σ := Σ) (Γ := Γ) p.(pparams)) haidx2) as ha2'.
  pose proof (conv_ctx_inst_typed_of_All2 wfΣ indinst ha2') as cpredwt.
  destruct (case_predicate_conv_subslet wfΣ hw hd hs hs' hc hc''
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity) cpredwt hal)
    as [sind [sind' [hcs [hcs' hsub2]]]].
  destruct (case_branches_comparison_refl hb) as [typs cbrs].
  assert (ccase : convSpec0 typing Σ Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (tCase ci p' (tConstruct ci.(ci_ind) k p.(puinst)
        (p.(pparams) ++ List.skipn n args)) brs) T).
  { eapply (conversion_retype wfΣ); [|exact ht].
    eapply (case_comparison_step (wfΣ := wfΣ)
      (Ξ := case_predicate_context ci.(ci_ind) mdecl idecl p'));
      [exact hd|exact hp|exact hs|exact hb|exact hc|exact hp'|exact hs'
      |exact hb'|exact hc''|apply eq_sort_refl|exact cpred|exact hal
      |exact cbrs|exact hcs|exact hcs'|exact hsub2|exact hp'
      |rw epc; exact (PCUICContextConversionTyp.conv_ctx_refl wfpctx)
      |rw epc; exact (PCUICContextConversionTyp.conv_ctx_refl wfpctx)
      |apply conv_Refl; exact hp|apply eq_sort_refl]. }
  assert (hlen' : #|p'.(pparams) ++ List.skipn n args|
    = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat).
  { cbn. rw length_app length_skipn hnp. lia. }
  pose proof (conv_typing wfΣ _  _ _ _ ccase).2 as ht'.
  pose proof (iota_step_comparison_sound wfΣ hd hrel hbr hlen'
    (normal_form_eqb_refl Σ (normal_instance p'.(puinst))) (proj2 hdc)
    (cstr_node_type_aligned ci.(ci_ind) mdecl cdecl p'.(puinst) p'.(pparams)
      (List.skipn n args) hnp) ht') as ciota.
  assert (eiota : iota_red ci.(ci_npar) p' (p.(pparams) ++ List.skipn n args) br
    = iota_red ci.(ci_npar) p args br).
  { rw encp (iota_red_parameters_free ci.(ci_npar) p' p.(pparams) args br
      ltac:(rw hnp; exact encp)). reflexivity. }
  eapply conv_Trans;
    [exact (wf_local_closed_context hw)|exact ccase|rw -eiota; exact ciota].
Qed.

Lemma conv_subslet_head_comparison {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ a b ss ss' Δ} :
  conv_subslet (Σ := Σ) Γ (a :: ss) (b :: ss') Δ ->
  ∑ T, convSpec0 typing Σ Γ  a b T.
Proof. intro h. depelim h; eexists; eassumption. Qed.


(** The cofix-projection development, moved here from
    [PCUICComputationalReductionTyping]: the check's [dn_cofix_proj] case is
    discharged by [cofix_projection_reduct_typing], so it needs no side
    condition at all. *)
Section CofixProjections.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ind : inductive} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {u : Instance.t}
  {pars : list term} {mfix : mfixpoint} {idx narg : nat} {fn : term}
  {args : list app_annot}.
Let c := mkApps (tCoFix mfix idx) args.
Let c' := mkApps fn args.
Context (hd : declared_constructor Σ (ind, 0) md id cd).
Context (hps : on_projections md ind.(inductive_mind) ind.(inductive_ind)
  id id.(ind_indices) cd).
Context (hu : consistent_instance_ext Σ md.(ind_universes) u).
Context (hc : typing Σ Γ c (tInd ind u pars)).
Context (hlen : #|pars| = md.(ind_npars)).
Context (hip : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params)))).
Context (eu : unfold_cofix mfix idx = Some (narg, fn)).
Let fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args)).
Let nfields := context_assumptions cd.(cstr_args).
Let rprojs x k := PCUICAnnotatedProjection.record_projections ind md.(ind_npars) u pars
  (map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs)) x k.

(** Earlier fields justify the change of scrutinee in the next field's type.
    No unfolding conversion for the bare cofixpoint is assumed. *)
Lemma cofix_projection_prefix_comparison k : k <= nfields ->
  conv_subslet (Σ := Σ) Γ (rprojs c k ++ List.rev pars)
    (rprojs c' k ++ List.rev pars)
    (subst_instance u (skipn (nfields - k) fields)).
Proof.
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  induction k as [|k ih]; intro hk.
  - cbn [rprojs PCUICAnnotatedProjection.record_projections app]. rw Nat.sub_0_r.
    unfold fields, nfields. rw projection_parameters_suffix.
    apply conv_subslet_refl. exact (projection_parameters_subslet hd hps hu hc hlen hip).
  - specialize (ih ltac:(lia)).
    assert (hplen : #|id.(ind_projs)| = nfields) by exact (on_projs_all _ _ _ _ _ _ hps).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:hpd.
    2:{ apply nth_error_None in hpd. lia. }
    destruct (projection_field_data (c := c) hd hps hlen hpd ltac:(lia))
      as [na [A [hfield hinst]]].
    change (nth_error fields (nfields - S k) = Some (vass na pd.(proj_sort) A)) in hfield.
    destruct (projection_field_data (c := c') hd hps hlen hpd ltac:(lia))
      as [na' [A' [hfield' hinst']]].
    rw hfield in hfield'. inversion hfield'; subst na' A'.
    assert (hskip : skipn (nfields - S k) fields =
      vass na pd.(proj_sort) A :: skipn (nfields - k) fields).
    { rw (annotated_skipn_nth _ _ _ hfield). f_equal. f_equal. lia. }
    pose proof (projection_prefix_subslet hd hps hu hc hlen hip (S k) hk) as hsl.
    pose proof (projection_prefix_subslet hd hps hu hc' hlen hip (S k) hk) as hsr.
    rw hskip in hsl, hsr.
    cbn [subst_instance subst_instance_context map_context_su] in hsl, hsr.
    cbn [PCUICAnnotatedProjection.record_projections] in hsl, hsr.
    rw nth_error_map hpd in hsl, hsr. cbn [option_map app] in hsl, hsr.
    pose proof (annotated_subslet_ass_head hsl) as htl.
    pose proof (annotated_subslet_ass_head hsr) as htr.
    pose proof (projection_fields_wf hd hps hu hc hlen hip) as hw.
    assert (hn : nth_error (Γ ,,, subst_instance u fields) (nfields - S k) =
      Some (vass na (subst_instance_sort u pd.(proj_sort)) A@[u])).
    { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length hfield)|].
      change (nth_error (map (subst_instance u) fields) (nfields - S k) =
        Some (vass na (subst_instance_sort u pd.(proj_sort)) A@[u])).
      now rw nth_error_map hfield. }
    pose proof (All_local_env_nth_error hw hn) as hj.
    assert (hsuffix : skipn (S (nfields - S k)) (Γ ,,, subst_instance u fields) =
      Γ ,,, subst_instance u (skipn (nfields - k) fields)).
    { unfold app_context. rw skipn_app.
      assert (hnlen : S (nfields - S k) <= #|subst_instance u fields|).
      { rw subst_instance_length. pose proof (nth_error_Some_length hfield). lia. }
      rw (proj2 (Nat.sub_0_le _ _) hnlen). cbn [skipn].
      change (skipn (S (nfields - S k)) (map (subst_instance u) fields) ++ Γ =
        map (subst_instance u) (skipn (nfields - k) fields) ++ Γ).
      rw -map_skipn. f_equal. f_equal. f_equal. lia. }
    rw hsuffix in hj.
    pose proof (typing_subst_congr_list (typing_wf_local hc) ih (unlift_TypUniv hj)) as cty.
    cbn [subst] in cty.
    assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj hd (conj hpd eq_refl)).
    assert (hsort : typing Σ Γ (subst0 (c :: List.rev pars) pd.(proj_type)@[u])
      (tSort (subst_instance_sort u pd.(proj_sort))))
      by exact (declared_projection_sorting hdp hc hlen hip).
    rw -(hinst u hu) -(hinst' u hu) in cty.
    pose proof (conversion_retype wfΣ cty hsort) as cty'.
    assert (hright : typing Σ Γ
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
    { eapply type_Conv; [exact (declared_projection_typing hdp hc' hlen hip)|exact hsort|].
      now apply conv_Sym. }
    assert (hnode : convSpec0 typing Σ Γ
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c)
      (tProj (mkProjection ind md.(ind_npars) k) u pars
        (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
    { eapply conv_cofix_proj;
        [exact (declared_projection_typing hdp hc hlen hip)|exact hright|exact eu]. }
    rw (hinst u hu) in hnode.
    rw hskip. cbn [subst_instance subst_instance_context map_context_su].
    unfold rprojs. cbn [PCUICAnnotatedProjection.record_projections]. rw nth_error_map hpd. cbn [option_map app].
    eapply conv_subslet_ass; [exact ih|exact htl|exact htr|exact hnode].
Qed.

End CofixProjections.

(** Dependent cofix projection reduction preserves the caller's assigned
    type, including converted assignments and converted sort annotations. *)
Theorem cofix_projection_reduct_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s mfix idx args narg fn T} :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  typing Σ Γ (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros ht eu.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc [hlen [hi [hs [hcompat hr]]]]]]]]]]].
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] hbound] _]].
  pose proof (cofix_projection_prefix_comparison (wfΣ := wfΣ)
    (proj1 hd) hps cu hc hlen hi eu (S p.(proj_arg)) ltac:(lia)) as hprefix.
  cbn [PCUICAnnotatedProjection.record_projections] in hprefix.
  rw nth_error_map (proj1 (proj2 hd)) in hprefix. cbn [option_map app] in hprefix.
  assert (ep : mkProjection p.(proj_ind) md.(ind_npars) p.(proj_arg) = p).
  { rw (proj2 (proj2 hd)). destruct p; reflexivity. }
  rw ep in hprefix.
  destruct (conv_subslet_head_comparison hprefix) as [U hnode].
  pose proof (declared_projection_typing hd hc hlen hi) as hl.
  pose proof (conversion_retype wfΣ hnode hl) as hnode'.
  pose proof (conv_typing wfΣ _  _ _ _ hnode').2 as hright_left.
  pose proof (declared_projection_typing hd hc' hlen hi) as hright_right.
  pose proof (declared_projection_sorting hd hc' hlen hi) as hsort_right.
  assert (hsort_right' : typing Σ Γ
    (subst0 (mkApps fn args :: List.rev pars) pd.(proj_type)@[u]) (tSort s)).
  { eapply type_Conv; [exact hsort_right| |].
    - apply type_Sort; [exact (typing_wf_local hc)|exact (typing_wf_sort wfΣ hs)].
    - apply conv_Sort; [exact (typing_wf_local hc)
      |exact (typing_wf_sort wfΣ hsort_right)|exact (typing_wf_sort wfΣ hs)|exact hcompat]. }
  pose proof (typing_unique wfΣ _ _ _ _ hright_right hright_left) as chT.
  apply hr. eapply (type_chain_with_sortings chT (chain_target_sortings_of wfΣ _)).
  eapply type_Proj; eassumption.
Qed.

Theorem cofix_projection_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p u pars s mfix idx args narg fn T} :
  typing Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args)) T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  convSpec0 typing Σ Γ
    (tProj p u pars s (mkApps (tCoFix mfix idx) args))
    (tProj p u pars s (mkApps fn args)) T.
Proof.
  intros ht eu. eapply conv_cofix_proj;
    [exact ht|exact (cofix_projection_reduct_typing wfΣ ht eu)|exact eu].
Qed.


(** * A case on a cofixpoint application is never well typed

    This is why the specification has no cofix-case rule: for a motive that
    depends on the scrutinee nothing converts a cofixpoint application with its
    unfolding, so a rule carrying the reduct's typing would really be carrying
    the statement that its redex does not exist.
    That statement needs only [DeepTypeCtorInjStatement]: [case_side_conditions] forbids a
    CoFinite scrutinee family while [wf_cofixpoint] forces a cofixpoint's
    conclusion family to be CoFinite, and the two families are identified by
    walking the application spine with product injectivity.  No normalization is
    needed, because every type the walk compares is a product or an applied
    inductive, and both are already in weak head normal form; a let in the
    declared arity is removed by zeta before the comparison, which is why the
    chain's LENGTH is the walk's induction measure. *)

(** A type read as a chain of binders ending in an applied inductive of the
    block [kn].  Substituting into the chain changes neither its length nor the
    block, which is what lets the walk carry it under each argument. *)
Inductive arity_concl (kn : kername) : nat -> term -> Type :=
| arity_ind n i u l :
    i.(inductive_mind) = kn -> arity_concl kn n (tInd i u l)
| arity_prod n na sA sB A B :
    arity_concl kn n B -> arity_concl kn (S n) (tProd na sA sB A B)
| arity_let n na sB b B t T :
    arity_concl kn n t -> arity_concl kn (S n) (tLetIn na sB b B t T)
(** [check_one_cofix] strips the lifts at the root of the type and at the
    conclusion (TO_REVIEW note 37); a lift also counts in the length. *)
| arity_up n s s' A :
    arity_concl kn n A -> arity_concl kn (S n) (tUp s s' A).
Derive Signature for arity_concl.

Lemma arity_concl_subst {kn n t} :
  arity_concl kn n t -> forall σ k, arity_concl kn n (subst σ k t).
Proof.
  induction 1; intros σ k; cbn; econstructor; eauto.
Qed.

Lemma arity_concl_of_strip_up A : forall i0 u0,
  destInd (strip_up A) = Some (i0, u0) -> ∑ n, arity_concl i0.(inductive_mind) n A.
Proof.
  induction A; intros i0 u0 h; cbn in h; try discriminate h.
  all: first
    [ injection h as -> ->; exists 0; now econstructor
    | destruct (IHA _ _ h) as [n hn]; exists (S n); now econstructor ].
Qed.

Lemma arity_concl_unstrip_up {kn} A : forall n,
  arity_concl kn n (strip_up A) -> ∑ m, arity_concl kn m A.
Proof.
  induction A; intros ? h; cbn in h; try (eexists; exact h).
  destruct (IHA _ h) as [m hm]. exists (S m). now econstructor.
Qed.

(** [check_one_cofix] reads the conclusion with [decompose_prod_assum] and
    [strip_up], whose result is the chain above. *)
Lemma arity_concl_of_decompose A : forall i0 u0,
  destInd (strip_up (decompose_prod_assum [] A).2) = Some (i0, u0) ->
  ∑ n, arity_concl i0.(inductive_mind) n A.
Proof.
  induction A; intros i0 u0 h;
    try (exact (arity_concl_of_strip_up _ _ _ h)); cbn in h.
  - (* tProd *)
    rw decompose_prod_assum_ctx in h.
    destruct (decompose_prod_assum [] A2) as [ctx' t'] eqn:e. cbn in h.
    destruct (IHA2 i0 u0 h) as [n hn].
    exists (S n). now econstructor.
  - (* tLetIn *)
    rw decompose_prod_assum_ctx in h.
    destruct (decompose_prod_assum [] A3) as [ctx' t'] eqn:e. cbn in h.
    destruct (IHA3 i0 u0 h) as [n hn].
    exists (S n). now econstructor.
Qed.

(** The same through lifts inside the telescope (TO_REVIEW note 57). *)
Lemma arity_concl_of_decompose_up A : forall i0 u0,
  destInd (strip_up (decompose_prod_assum_up [] A).2) = Some (i0, u0) ->
  ∑ n, arity_concl i0.(inductive_mind) n A.
Proof.
  induction A; intros i0 u0 h;
    try (exact (arity_concl_of_strip_up _ _ _ h)); cbn in h.
  - (* tUp *)
    destruct (IHA i0 u0 h) as [n hn].
    exists (S n). now econstructor.
  - (* tProd *)
    rw decompose_prod_assum_up_ctx in h.
    destruct (decompose_prod_assum_up [] A2) as [ctx' t'] eqn:e. cbn in h.
    destruct (IHA2 i0 u0 h) as [n hn].
    exists (S n). now econstructor.
  - (* tLetIn *)
    rw decompose_prod_assum_up_ctx in h.
    destruct (decompose_prod_assum_up [] A3) as [ctx' t'] eqn:e. cbn in h.
    destruct (IHA3 i0 u0 h) as [n hn].
    exists (S n). now econstructor.
Qed.

(** What [wf_cofixpoint] says about one definition of the block: its declared
    type concludes in a family whose block is declared CoFinite. *)
Lemma wf_cofixpoint_arity {cf : checker_flags} {Σ : global_env_ext}
    {mfix idx decl} :
  wf_cofixpoint Σ mfix -> nth_error mfix idx = Some decl ->
  ∑ kn n mib, arity_concl kn n decl.(dtype)
    × lookup_env Σ kn = Some (InductiveDecl mib)
    × mib.(ind_finite) = CoFinite.
Proof.
  unfold wf_cofixpoint, wf_cofixpoint_gen.
  destruct (map_option_out (map check_one_cofix mfix)) as [[|kn kns]|] eqn:eo;
    intro hw; try discriminate hw.
  intro hn.
  apply andb_true_iff in hw. destruct hw as [hall hrec].
  (* the definition's own check agrees with the block's *)
  assert (hone : check_one_cofix decl = Some kn).
  { assert (hmap : nth_error (map check_one_cofix mfix) idx
      = Some (check_one_cofix decl)) by (rw nth_error_map hn; reflexivity).
    destruct (All2_nth_error_Some idx _ (map_option_Some _ _ _ eo) hmap)
      as [kn' [ek hck]].
    rw hck. f_equal.
    destruct idx as [|j]; cbn in ek; [now inversion ek|].
    pose proof (forallb_nth_error _ _ j hall) as hb. rw ek in hb. cbn in hb.
    symmetry. now apply ReflectEq.eqb_eq. }
  (* the conclusion is an applied inductive of that block *)
  unfold check_one_cofix in hone. destruct decl as [na ty bo ra sd]. cbn in hone |- *.
  destruct (decompose_prod_assum_up [] ty) as [ctx cl] eqn:ed. cbn in hone.
  destruct (destInd (strip_up cl)) as [[[mind k] u0]|] eqn:ei; try discriminate hone.
  cbn in hone. inversion hone as [ekn]. subst kn.
  destruct (arity_concl_of_decompose_up ty (mkInd mind k) u0
    ltac:(rw ed; exact ei)) as [n hn'].
  (* and its block is declared CoFinite *)
  unfold check_recursivity_kind in hrec.
  destruct (lookup_env Σ mind) as [[|mib]|] eqn:el; try discriminate hrec.
  apply andb_true_iff in hrec. destruct hrec as [hfin _].
  exists mind, n, mib. cbn in hn' |- *.
  split; [exact hn'|]. split; [exact el|]. now apply ReflectEq.eqb_eq.
Qed.


(** Peel one product off an arity, through the chain collapse.  A let is
    removed by zeta first, which is why the chain's LENGTH is the measure: the
    zeta step extends the chain and drops one binder. *)
Lemma arity_concl_prod_peel {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {kn} n :
  forall Γ A' na sA sB A B r r',
  arity_concl kn n A' ->
  typing Σ Γ A' (tSort r) ->
  typing Σ Γ (tProd na sA sB A B) (tSort r') ->
  Chain Σ Γ (tProd na sA sB A B) A' ->
  ∑ m B'', arity_concl kn m B''
    × (forall a, typing Σ Γ a A -> Chain Σ Γ (B {0 := a}) (B'' {0 := a})).
Proof.
  induction n as [|n ih]; intros Γ A' na sA sB A B r r' ha hA hP ch; depelim ha.
  - exfalso. exact (chain_prod_ind_absurd wfΣ hNorm hInj hP ch).
  - exfalso. exact (chain_prod_ind_absurd wfΣ hNorm hInj hP ch).
  - (* the chain's next binder is a product: this is the product collapse *)
    destruct (chain_product_collapse wfΣ hNorm hInj hP ch) as [_ hcod].
    match goal with hd : arity_concl _ _ ?B0 |- _ => exists n, B0; split; [exact hd|] end.
    exact hcod.
  - (* a let in the chain: zeta it away and recurse at the shorter chain *)
    match goal with
    | hd : arity_concl _ _ _, hl : typing _ _ (tLetIn _ _ ?b _ _ _) _ |- _ =>
      pose proof (arity_concl_subst hd [b] 0) as hsub0
    end.
    pose proof (let_step_comparison_sound wfΣ hA) as czeta.
    eapply ih;
      [exact hsub0|exact (conv_typing wfΣ _  _ _ _ czeta).2|exact hP|].
    eapply chain_snoc; [exact ch|]. eexists. exact czeta.
  - (* a lift in the chain: lower it away and recurse *)
    destruct (inversion_tUp hA) as [hA0 [ws hl]].
    eapply ih; [eassumption|exact hA0|exact hP|].
    exact (chain_trans ch (chain_lower hA0 ws hl (chain_nil _ _ _))).
Qed.

(** The end of the walk: an arity a chain reaches from an applied inductive
    is an application of that inductive's own block. *)
Lemma arity_concl_ind_head {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {kn} n :
  forall Γ A' j u l r r',
  arity_concl kn n A' ->
  typing Σ Γ A' (tSort r) ->
  typing Σ Γ (tInd j u l) (tSort r') ->
  Chain Σ Γ (tInd j u l) A' ->
  j.(inductive_mind) = kn.
Proof.
  induction n as [|n ih]; intros Γ A' j u l r r' ha hA hI ch; depelim ha.
  - destruct (chain_ind_collapse wfΣ hNorm hInj hI ch) as [hc|vn].
    + rw (type_ctor_inj_ind_same hInj Γ j _ u _ l _ r' r r' hI hA hc). eassumption.
    + destruct vn as (i0 & u1 & u1' & a & a' & md & id & v & ev & ev' & _).
      noconf ev. noconf ev'. eassumption.
  - destruct (chain_ind_collapse wfΣ hNorm hInj hI ch) as [hc|vn].
    + rw (type_ctor_inj_ind_same hInj Γ j _ u _ l _ r' r r' hI hA hc). eassumption.
    + destruct vn as (i0 & u1 & u1' & a & a' & md & id & v & ev & ev' & _).
      noconf ev. noconf ev'. eassumption.
  - exfalso. exact (chain_ind_prod_absurd wfΣ hNorm hInj hI ch).
  - match goal with
    | hd : arity_concl _ _ _, hl : typing _ _ (tLetIn _ _ ?b _ _ _) _ |- _ =>
      pose proof (arity_concl_subst hd [b] 0) as hsub0
    end.
    pose proof (let_step_comparison_sound wfΣ hA) as czeta.
    eapply ih;
      [exact hsub0|exact (conv_typing wfΣ _  _ _ _ czeta).2|exact hI|].
    eapply chain_snoc; [exact ch|]. eexists. exact czeta.
  - destruct (inversion_tUp hA) as [hA0 [ws hl]].
    eapply ih; [eassumption|exact hA0|exact hI|].
    exact (chain_trans ch (chain_lower hA0 ws hl (chain_nil _ _ _))).
Qed.

(** The walk itself: each argument of the spine consumes one binder of the
    arity, and the arity travels under the argument by substitution. *)
Lemma mkApps_arity_concl {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {kn} args :
  forall Γ f T A' n r,
  typing Σ Γ (mkApps f args) T ->
  typing Σ Γ f A' -> typing Σ Γ A' (tSort r) -> arity_concl kn n A' ->
  ∑ m B' rB, arity_concl kn m B' × typing Σ Γ B' (tSort rB) × Chain Σ Γ T B'.
Proof.
  induction args as [|a args ih]; intros Γ f T A' n r ht hf hA ha; cbn in ht.
  - exists n, A', r. split; [exact ha|]. split; [exact hA|].
    exact (typing_unique wfΣ _ _ _ _ ht hf).
  - destruct (annotated_mkApps_head ht) as [U hU].
    destruct (inversion_App_parts hU) as [hj [hB [hf' ha']]].
    pose proof (annotated_typing_boundary hf') as [rP hP].
    pose proof (typing_unique wfΣ _ _ _ _ hf' hf) as chPA.
    destruct (arity_concl_prod_peel wfΣ hNorm hInj n Γ A' _ _ _ _ _ r rP
      ha hA hP chPA) as [m [B'' [hm hcod]]].
    assert (hnew : typing Σ Γ (mkApp a f) (a.(aa_cod){0 := a.(aa_arg)}))
      by (eapply type_App; eassumption).
    pose proof (hcod _ ha') as chB.
    pose proof (type_chain_with_sortings chB (chain_target_sortings_of wfΣ _) _ hnew)
      as hnew'.
    pose proof (annotated_typing_boundary hnew') as [rB hB'].
    exact (ih Γ (mkApp a f) T (B''{0 := a.(aa_arg)}) m rB ht hnew' hB'
      (arity_concl_subst hm [a.(aa_arg)] 0)).
Qed.

Lemma inversion_CoFix_decl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T ->
  ∑ decl, nth_error mfix idx = Some decl × wf_cofixpoint Σ mfix.
Proof.
  intro h. depind h; [|eauto..]. exists decl. split; assumption.
Qed.

(** A case on a cofixpoint application is never well typed: the eliminator
    demands a scrutinee family that is not CoFinite, the cofixpoint's declared
    arity concludes in one that is, and the walk above identifies the two. *)
Theorem cofix_case_scrutinee_absurd {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ ci p mfix idx args brs T} :
  typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T -> False.
Proof.
  intro ht.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  destruct (annotated_mkApps_head hc) as [U hU].
  destruct (inversion_CoFix_decl hU) as [decl [edecl hwf]].
  destruct (typing_principal hU) as [A0 [hhead [hA0 _]]].
  assert (eA0 : A0 = decl.(dtype))
    by exact (head_type_unique wfΣ hhead (head_CoFix Σ Γ mfix idx decl edecl)).
  rw eA0 in hA0.
  pose proof (annotated_typing_boundary hA0) as [rD hD].
  destruct (wf_cofixpoint_arity hwf edecl)
    as [kn [n [mib [harity [elook efin]]]]].
  destruct (mkApps_arity_concl wfΣ hNorm hInj args Γ (tCoFix mfix idx) _
    decl.(dtype) n rD hc hA0 hD harity) as [m [B' [rB [hm [hB' cTB]]]]].
  pose proof (annotated_typing_boundary hc) as [rI hI].
  pose proof (arity_concl_ind_head wfΣ hNorm hInj m Γ B' ci.(ci_ind) p.(puinst)
    (p.(pparams) ++ p.(pindices)) rB rI hm hB' hI cTB) as emind.
  assert (enc : isCoFinite md.(ind_finite) = false) by (destruct hs; assumption).
  pose proof (proj1 hd) as hmd.
  unshelve eapply declared_minductive_to_gen in hmd; tea.
  unfold declared_minductive_gen in hmd.
  rw emind in hmd. rw elook in hmd. injection hmd as emd. subst mib.
  rw efin in enc. discriminate enc.
Qed.

(** The check carried by the reduction cases established below.  It is empty
    on every rule whose specification counterpart the reduction itself
    determines, beta and the delta family among them: an application and the
    lambda under it each store their own annotation and typing makes the two
    products convertible, so nothing has to be checked there.  On the four
    eliminators it carries exactly the premises of the specification rule that
    neither the reduction nor the redex's typing supplies, which are listed at
    each case below.  The unrestricted computational relation is unchanged. *)
Fixpoint elementary_reduction {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : Type :=
  match h with
  (* Beta needs no side condition.  The application and the lambda each store
     their own annotation and typing makes the two products convertible, so the
     binder, the two sorts and the two TYPES are all compared rather than
     forced; [beta_step_comparison_injective] reads the comparisons off the
     redex's typing through [DeepTypeCtorInjStatement]. *)
  | dn_beta _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_zeta _ _ _ _ _ _ _ | dn_rel _ _ _ _ | dn_delta _ _ _ _ _ _ _
  | dn_fix _ _ _ _ _ _ _ _ _ _ _ => unit
  (* Iota at a relevant inductive needs nothing: the equation of
     [conv_iota_rel] is discharged by aligning the constructor's parameters
     with the predicate's and the predicate's indices with the ones the aligned
     node computes, which is [iota_step_comparison_injective], and the relevance
     of the scrutinee's TYPE is read off the declared relevance the rule carries
     by [annotated_ind_is_relevant]. *)
  | dn_iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  (* Iota at an irrelevant inductive: the conversion between the node's result
     type and the branch's type.  This is the one side condition that is NOT
     bookkeeping.  It is the SEMANTIC form of the rule's own reduction guard,
     and the rule carries the ALGORITHMIC form, namely that the two types have
     the same normal form.  Bridging the two is comparison soundness for the
     computational relation, which this file has only for atomic forms
     ([deep_type_atomic_comparison_sound]); the certificate relation has it in
     full, as [PCUICNormalSound.deep_normal_comparison_sound], but that proof
     reads the typing premises off the derivation, which is exactly what the
     computational rules dropped.  Two routes would close it, and each needs one
     named theorem, and BOTH turn out to be closed.  Refining a computational
     derivation of a well-typed input into a certificate has to re-derive a typing
     for every sub-derivation.  Forgetting a certificate into a computational
     derivation, and using the determinism [PCUICDeepNormalDeterminism] now proves
     outright, fails for the opposite reason: the computational rules are in places
     STRONGER, since [dn_neutral_app] and [dn_spine_cons] normalize a type that the
     certificate rules only constrain through a typing premise, so forgetting would
     have to normalize those types and match their forms, which is the completeness
     direction.  The two relations are connected by a map in neither direction, and
     the bridge has to be the computational relation's own comparison soundness,
     carrying the input's typing as a hypothesis the way the theorem below does.
     See [TO_REVIEW.md]. *)
  | dn_iota_irrel Γ ci p c brs d nl nr _ _ _ _ _ =>
      forall T, typing Σ Γ (tCase ci p c brs) T ->
        convSpec0 typing Σ (ic_context d)  (ic_left d) (ic_right d)
          (tSort p.(psort))
  (* Cofix under a projection needs nothing: the record's own projections
     justify the change of scrutinee field by field, which is
     [cofix_projection_reduct_typing]. *)
  | dn_cofix_proj _ _ _ _ _ _ _ _ _ _ _ => unit
  (* Projection of a constructor: the projected argument's typing at the
     node's own type, and nothing else.  The equation of [conv_proj] is
     discharged by aligning the constructor's parameters with the node's, which
     is [proj_step_comparison_injective]. *)
  | dn_proj Γ p u pars s args u' arg _ _ =>
      forall T,
        typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
        typing Σ Γ arg T
  | dn_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ ha => elementary_reduction ha
  (* The quotient reductions: the reduct's typing at the redex's type, the
     premise [conv_quot_lift] and [conv_quot_ind] carry, which from the
     redex's typing alone is the injectivity of the [Quot] spine,
     [quot_reduct_retyping]. *)
  | dn_quot_lift Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B
      _ _ _ _ _ _ _ _ =>
      forall T, typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
        typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T
  | dn_quot_lift_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => elementary_reduction hq
  | dn_quot_ind Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B
      _ _ _ _ _ _ _ _ =>
      forall T, typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
        typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T
  | dn_quot_ind_arg _ _ _ _ _ _ _ _ _ _ _ _ _ hq => elementary_reduction hq
  | dn_step_app _ _ _ _ _ _ _ _ _ hf => elementary_reduction hf
  | dn_step_proj _ _ _ _ _ _ _ hc => elementary_reduction hc
  | dn_step_case _ _ _ _ _ _ _ _ _ _ hc => elementary_reduction hc
  | dn_red_refl _ _ => unit
  | dn_red_step _ _ _ _ htu huv => elementary_reduction htu × elementary_reduction huv
  | dn_step_up _ _ _ _ _ _ _ h => elementary_reduction h
  | dn_step_upA _ _ _ _ _ h => elementary_reduction h
  (* Every rule that concludes a step or a reduction is listed above, so what
     the default covers is the judgements that reduce nothing.  Those carry no
     residual premise, which is why the check reads as the premises of the
     reductions a derivation performs, trivial when it performs none. *)
  | _ => unit
  end.

(** The residual premises of every reduction a derivation performs, ANYWHERE
    inside it.  [elementary_reduction] collects those of the reductions a step
    or a reduction judgement performs; this walks the whole derivation, which
    is what a consumer of a derivation it did not build needs, and what lets
    the guard be discharged by the same induction that proves comparison
    soundness: at an irrelevant iota node the two type derivations the guard
    speaks about are sub-derivations of that node. *)
Fixpoint comp_residuals {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : Type :=
  match h with
  | dn_beta _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_zeta _ _ _ _ _ _ _ => unit
  | dn_rel _ _ _ _ => unit
  | dn_delta _ _ _ _ _ _ _ => unit
  | dn_iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_iota_irrel Γ ci p c brs d nl nr _ hL hR _ _ =>
      (forall T, typing Σ Γ (tCase ci p c brs) T ->
        convSpec0 typing Σ (ic_context d)  (ic_left d) (ic_right d)
          (tSort p.(psort)))
      × comp_residuals hL × comp_residuals hR
  | dn_cofix_proj _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_proj Γ p u pars s args u' arg _ _ =>
      forall T,
        typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
        typing Σ Γ arg T
  | dn_fix _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_fix_arg _ _ _ _ _ _ _ _ _ _ _ _ h4 => comp_residuals h4
  | dn_quot_lift Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B
      _ _ _ _ _ _ _ _ =>
      forall T, typing Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) T ->
        typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T
  | dn_quot_lift_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq => comp_residuals hq
  | dn_quot_ind Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B
      _ _ _ _ _ _ _ _ =>
      forall T, typing Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) T ->
        typing Σ Γ (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg)) T
  | dn_quot_ind_arg _ _ _ _ _ _ _ _ _ _ _ _ _ hq => comp_residuals hq
  | dn_step_app _ _ _ _ _ _ _ _ _ h1 => comp_residuals h1
  | dn_step_case _ _ _ _ _ _ _ _ _ _ h3 => comp_residuals h3
  | dn_step_proj _ _ _ _ _ _ _ h1 => comp_residuals h1
  | dn_red_refl _ _ => unit
  | dn_red_step _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_whne_rel _ _ _ => unit
  | dn_whne_const _ _ _ _ _ _ => unit
  | dn_whne_app _ _ _ _ _ _ _ _ h1 _ _ => comp_residuals h1
  | dn_whne_case _ _ _ _ _ _ _ _ _ h3 => comp_residuals h3
  | dn_whne_case_irrel _ _ _ _ _ _ _ _ _ h1 h2 _ _ =>
      comp_residuals h1 × comp_residuals h2
  | dn_whne_case_empty _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whne_proj _ _ _ _ _ _ h1 => comp_residuals h1
  | dn_whne_fix_undef _ _ _ _ => unit
  | dn_whne_fix_short _ _ _ _ _ _ _ _ => unit
  | dn_whne_fix_stuck _ _ _ _ _ _ _ _ _ h3 => comp_residuals h3
  | dn_whne_fix_irrel _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whne_quot_lift_stuck _ _ _ _ _ _ _ _ _ _ _ _ h3 _ => comp_residuals h3
  | dn_whne_quot_lift_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whne_quot_ind_stuck _ _ _ _ _ _ _ _ _ _ _ h3 _ => comp_residuals h3
  | dn_whne_quot_ind_irrel _ _ _ _ _ _ _ _ _ _ _ _ => unit
  | dn_whnf_ne _ _ h1 => comp_residuals h1
  | dn_whnf_sort _ _ => unit
  | dn_whnf_prod _ _ _ _ _ _ => unit
  | dn_whnf_lambda _ _ _ _ _ _ _ => unit
  | dn_whnf_ind _ _ _ _ => unit
  | dn_whnf_construct _ _ _ _ _ => unit
  | dn_whnf_cofix _ _ _ => unit
  | dn_whnf_prim _ _ => unit
  | dn_whnf_cofix_app _ _ _ _ => unit
  | dn_red_type _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_red_term _ _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_type_red _ _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_type_sort _ _ _ _ _ _ => unit
  | dn_type_prod _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 =>
      comp_residuals h4 × comp_residuals h5
  | dn_type_ind _ _ _ _ _ _ _ _ _ _ _ _ _ h5 => comp_residuals h5
  | dn_type_indV _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5 => comp_residuals h5
  | dn_type_neutral _ _ _ _ _ _ _ _ hT h3 h4 _ =>
      comp_residuals hT × comp_residuals h3 × comp_residuals h4
  | dn_normal_red _ _ _ _ _ _ _ _ h1 h2 h3 _ =>
      comp_residuals h1 × comp_residuals h2 × comp_residuals h3
  | dn_normal_proof _ _ _ _ h1 => comp_residuals h1
  | dn_normal_sort _ _ _ _ _ h2 _ => comp_residuals h2
  | dn_normal_prod _ _ _ _ _ _ _ _ _ _ _ h2 _ h4 h5 =>
      comp_residuals h2 × comp_residuals h4 × comp_residuals h5
  | dn_normal_fun _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ h5 h6 h7 =>
      comp_residuals h1 × comp_residuals h5 × comp_residuals h6 × comp_residuals h7
  | dn_normal_ind _ _ _ _ _ _ _ _ _ _ _ _ h3 _ h5 =>
      comp_residuals h3 × comp_residuals h5
  | dn_normal_indV _ _ _ _ _ _ _ _ _ _ _ _ _ h3 _ h5 =>
      comp_residuals h3 × comp_residuals h5
  | dn_normal_construct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 h6 _ _ =>
      comp_residuals h4 × comp_residuals h5 × comp_residuals h6
  | dn_normal_constructV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 h6 _ =>
      comp_residuals h4 × comp_residuals h5 × comp_residuals h6
  | dn_normal_record _ _ _ _ _ _ _ _ _ _ _ _ h2 _ h4 h5 =>
      comp_residuals h2 × comp_residuals h4 × comp_residuals h5
  | dn_normal_prim_int _ _ _ _ _ _ h2 => comp_residuals h2
  | dn_normal_prim_float _ _ _ _ _ _ h2 => comp_residuals h2
  | dn_normal_prim_string _ _ _ _ _ _ h2 => comp_residuals h2
  | dn_normal_prim_array _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
      comp_residuals h1 × comp_residuals h2 × comp_residuals h3 × comp_residuals h4
  | dn_normal_cofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 h7 h8 h9 _ _ =>
      comp_residuals h6 × comp_residuals h7 × comp_residuals h8 × comp_residuals h9
  | dn_normal_neutral _ _ _ _ _ _ _ _ _ _ h2 _ _ h5 h6 _ =>
      comp_residuals h2 × comp_residuals h5 × comp_residuals h6
  | dn_neutral_rel _ _ _ _ _ _ _ h3 h4 =>
      comp_residuals h3 × comp_residuals h4
  | dn_neutral_const _ _ _ _ _ _ _ _ h3 h4 =>
      comp_residuals h3 × comp_residuals h4
  | dn_neutral_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ _ h6 h7 h8 h9 _ h11 h12 =>
      comp_residuals h1 × comp_residuals h6 × comp_residuals h7 × comp_residuals h8 × comp_residuals h9 × comp_residuals h11 × comp_residuals h12
  | dn_neutral_proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 h6 _ h8 h9 _ h11 _ _ h14 =>
      comp_residuals h4 × comp_residuals h5 × comp_residuals h6 × comp_residuals h8 × comp_residuals h9 × comp_residuals h11 × comp_residuals h14
  | dn_neutral_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 h6 h7 h8 h9 _ _ h12 h13 _ =>
      comp_residuals h4 × comp_residuals h5 × comp_residuals h6 × comp_residuals h7 × comp_residuals h8 × comp_residuals h9 × comp_residuals h12 × comp_residuals h13
  | dn_neutral_case_irrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ h5 h6 h7 h8 h9 =>
      comp_residuals h1 × comp_residuals h2 × comp_residuals h5 × comp_residuals h6 × comp_residuals h7 × comp_residuals h8 × comp_residuals h9
  | dn_neutral_case_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5 h6 h7 h8 =>
      comp_residuals h5 × comp_residuals h6 × comp_residuals h7 × comp_residuals h8
  | dn_neutral_fix _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h5 h6 h7 =>
      comp_residuals h4 × comp_residuals h5 × comp_residuals h6 × comp_residuals h7
  | dn_neutral_lower _ _ _ _ _ _ _ _ h => comp_residuals h
  | dn_neutral_red _ _ _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_spine_nil _ _ _ => unit
  | dn_spine_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 _ h4 h5 _ h7 h8 h9 h10 h11 =>
      comp_residuals h2 × comp_residuals h4 × comp_residuals h5 × comp_residuals h7 × comp_residuals h8 × comp_residuals h9 × comp_residuals h10 × comp_residuals h11
  | dn_args_nil _ => unit
  | dn_args_ass _ _ _ _ _ _ _ _ _ _ _ h2 h3 h4 =>
      comp_residuals h2 × comp_residuals h3 × comp_residuals h4
  | dn_args_def _ _ _ _ _ _ _ _ _ h => comp_residuals h
  | dn_prims_nil _ _ _ _ => unit
  | dn_prims_cons _ _ _ _ _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2
  | dn_context_nil _ => unit
  | dn_context_assum _ _ _ _ _ _ _ _ h2 h3 =>
      comp_residuals h2 × comp_residuals h3
  | dn_context_def _ _ _ _ _ _ _ _ _ _ h2 h3 h4 =>
      comp_residuals h2 × comp_residuals h3 × comp_residuals h4
  | dn_branches_nil _ _ _ _ _ _ => unit
  | dn_branches_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 h4 h5 h6 =>
      comp_residuals h3 × comp_residuals h4 × comp_residuals h5 × comp_residuals h6
  | dn_mfix_nil _ _ => unit
  | dn_mfix_cons _ _ _ _ _ _ _ _ _ h2 h3 h4 =>
      comp_residuals h2 × comp_residuals h3 × comp_residuals h4
  | dn_up_refl _ _ _ _ _ | dn_up_up _ _ _ _ _ _ | dn_up_prod _ _ _ _ _ _ _ _ _ _ => unit
  | dn_step_up _ _ _ _ _ _ _ h => comp_residuals h
  | dn_whnf_up_ne _ _ _ _ _ h => comp_residuals h
  | dn_whnf_up_ind _ _ _ _ _ _ _ | dn_whnf_up_sort _ _ _ _ _ => unit
  | dn_type_up _ _ _ _ _ _ _ _ _ _ _ h => comp_residuals h
  | dn_normal_up _ _ _ _ _ _ _ _ h1 _ _ _ hw h5 =>
    comp_residuals h1 × comp_residuals hw × comp_residuals h5
  | dn_normal_at_up _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => comp_residuals h1 × comp_residuals h2

  | dn_upA_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 => comp_residuals h1
  | dn_step_upA _ _ _ _ _ h1 => comp_residuals h1
  | dn_whnf_upA _ _ _ _ h1 => comp_residuals h1
  | dn_nat_literal _ _ _ => unit
  end.

(** What the reduction layer consumes, read off the walk. *)
Lemma comp_residuals_elementary {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) :
  comp_residuals h -> elementary_reduction h.
Proof.
  induction h; cbn [comp_residuals elementary_reduction] in *; try exact tt.
  all: try solve [intros [h1 h2]; exact (IHh1 h1, IHh2 h2)].
  all: try solve [intro hx; auto].
  all: try solve [intro hx; exact hx].
  1:{ intros [hg _]. exact hg. }
  intros [ha hb]. exact (IHh1 ha, IHh2 hb).
Qed.

Definition reduction_comparison_sound {cf : checker_flags} {gc : GuardChecker} Σ j : Type :=
  match j with
  | nj_step Γ t u | nj_red Γ t u => forall T,
      typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T
  | _ => unit
  end.

(** The lift steps of [PCUICDeepNormal] are instances of the lift rules of the
    specification, at the sort the lift node records, retyped at the
    redex's type. *)
Lemma up_refl_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ s s' A T} :
  normal_sort_eqb Σ s s' = true -> typing Σ Γ (tUp s s' A) T ->
  convSpec0 typing Σ Γ  (tUp s s' A) A T.
Proof.
  intros e ht. destruct (inversion_tUp ht) as [hA [ws hl]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_up_refl; [exact hA|exact ws|]. now apply normal_sort_eqb_spec.
Qed.

Lemma up_up_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ s s' s'' A T} :
  typing Σ Γ (tUp s' s'' (tUp s s' A)) T ->
  convSpec0 typing Σ Γ  (tUp s' s'' (tUp s s' A)) (tUp s s'' A) T.
Proof.
  intros ht. destruct (inversion_tUp ht) as [hA1 [ws'' hl']].
  destruct (inversion_tUp hA1) as [hA [ws' hl]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_up_up; eassumption.
Qed.

Lemma up_prod_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ s s' na sA sB A B T} :
  normal_sort_eqb Σ s (Sort.sort_of_product sA sB) = true ->
  typing Σ Γ (tUp s s' (tProd na sA sB A B)) T ->
  convSpec0 typing Σ Γ  (tUp s s' (tProd na sA sB A B))
    (tProd na sA s' A (tUp sB s' B)) T.
Proof.
  intros e ht. destruct (inversion_tUp ht) as [hP [ws' hl]].
  apply normal_sort_eqb_spec in e.
  pose proof (annotated_prod_decl hP) as hj.
  pose proof (inversion_Prod_codom hP) as hB.
  pose proof (type_Prod Σ Γ na A B sA sB hj hB) as hP'.
  assert (hl' : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s').
  { transitivity s; [|exact hl]. apply eq_leq_sort. symmetry. exact e. }
  assert (c1 : convSpec0 typing Σ Γ  (tUp s s' (tProd na sA sB A B))
    (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B)) (tSort s')).
  { eapply conv_Up;
      [exact (typing_wf_sort wfΣ hP)|exact ws'|exact (typing_wf_sort wfΣ hP')|exact ws'
      |exact e|reflexivity|exact hl|exact hl'|now apply conv_Refl]. }
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local hP))|exact c1|].
  eapply conv_up_Prod; eassumption.
Qed.

Lemma up_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ s s' A A' T} :
  typing Σ Γ (tUp s s' A) T ->
  (forall U, typing Σ Γ A U -> convSpec0 typing Σ Γ  A A' U) ->
  convSpec0 typing Σ Γ  (tUp s s' A) (tUp s s' A') T.
Proof.
  intros ht ih. destruct (inversion_tUp ht) as [hA [ws' hl]].
  eapply conversion_retype; [exact wfΣ| |exact ht].
  pose proof (typing_wf_sort wfΣ hA) as ws.
  eapply conv_Up; [exact ws|exact ws'|exact ws|exact ws'|reflexivity|reflexivity
    |exact hl|exact hl|exact (ih _ hA)].
Qed.

(** The arity lift (notes 87 and 88). *)
Lemma inversion_tUpA_parts {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ T s' f X} :
  typing Σ Γ (tUpA T s' f) X ->
  ∑ na sA sB A B s sT sU, (T = tProd na sA sB A B) × typing Σ Γ f T
    × typing Σ Γ T (tSort sT) × (PCUICAst.arity_concl B = Some s) × wf_sort Σ s'
    × leq_sort (global_ext_constraints Σ) s s'
    × typing Σ Γ (PCUICAst.arity_up T s') (tSort sU).
Proof.
  intro h. remember (tUpA T s' f) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e).
  injection e; intros; subst. do 8 eexists. repeat split; eassumption.
Qed.

Lemma inversion_Prod_dom {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ na sA sB A B T} :
  typing Σ Γ (tProd na sA sB A B) T -> lift_typing typing Σ Γ (j_vass_s na A sA).
Proof. intro h. depind h; eauto. Qed.

(** A lift at an arity, of either kind. *)
Lemma type_up_at {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ X s s' sX sU g} :
  typing Σ Γ g X -> typing Σ Γ X (tSort sX) -> PCUICAst.arity_concl X = Some s ->
  PCUICAst.arity_relevant X ->
  wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
  typing Σ Γ (PCUICAst.arity_up X s') (tSort sU) ->
  typing Σ Γ (up_at X s' g) (PCUICAst.arity_up X s').
Proof.
  intros hg hX hc hrel hw hl hU. destruct X; cbn in hc; try discriminate.
  - injection hc as ->. cbn. eapply type_Up; eassumption.
  - cbn [up_at]. eapply type_UpA; eassumption.
Qed.

(** A step under an arity lift is an instance of the congruence [conv_UpA]. *)
Lemma upA_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ T s' f f' X} :
  typing Σ Γ (tUpA T s' f) X ->
  (forall U, typing Σ Γ f U -> convSpec0 typing Σ Γ f f' U) ->
  convSpec0 typing Σ Γ (tUpA T s' f) (tUpA T s' f') X.
Proof.
  intros ht ih.
  destruct (inversion_tUpA_parts ht)
    as (na & sA & sB & A & B & s & sT & sU & e & hg & hT & hc & hws & hle & hU).
  subst T. pose proof (ih _ hg) as hc'.
  pose proof (conv_typing wfΣ _ _ _ _ hc').2 as hg'.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_UpA;
    [exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant ht) hws hle hU)
    |exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg' hT hc (PCUICTyping.typing_tUpA_relevant ht) hws hle hU)
    |now apply conv_Refl
    |reflexivity
    |exact hc'].
Qed.

(** The arity lift beta step is an instance of [conv_upA_beta]: the redex's
    head is typed at the lifted product, which a chain relates to the node's
    product, and the codomain chain retypes the reduct. *)
Lemma upA_beta_step_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ na sA sB A B na' sA' sB' A' B' s s' f a T} :
  PCUICAst.arity_concl B' = Some s ->
  typing Σ Γ (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a) T ->
  convSpec0 typing Σ Γ 
    (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
    (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)) T.
Proof.
  intros hc ht.
  destruct (inversion_App_parts ht) as [hj [hB [hf ha]]].
  destruct (inversion_tUpA_parts hf)
    as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc1 & hws & hle & hU).
  injection e as <- <- <- <- <-.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc1 (PCUICTyping.typing_tUpA_relevant hf) hws hle hU) as hf2.
  pose proof (typing_unique wfΣ _ _ _ _ hf hf2) as ch. cbn [PCUICAst.arity_up] in ch.
  destruct (chain_product_collapse wfΣ hNorm hInj (type_Prod _ _ _ _ _ _ _ hj hB) ch)
    as [chA hcod].
  pose proof (type_chain_with_sortings chA (chain_target_sortings_of wfΣ _) _ ha) as ha'.
  pose proof (inversion_Prod_codom hT) as hB'.
  pose proof (inversion_Prod_dom hT) as hj'.
  pose proof (inversion_Prod_codom hU) as hUB.
  pose proof (substitution0 (wfΣ := wfΣ) hB' ha') as hBa. cbn in hBa.
  assert (hUa : typing Σ Γ (PCUICAst.arity_up (B' {0 := a}) s') (tSort (arity_up_sort B' s'))).
  { unfold subst1. rw -(subst_arity_up [a] 0 B' s1 s' hc1).
    exact (substitution0 (wfΣ := wfΣ) hUB ha'). }
  pose proof (type_App _ _ _ _ _ _ _ _ _ hj' hB' hg ha') as happ.
  pose proof (PCUICTyping.typing_tUpA_relevant hf) as hrel. cbn [PCUICAst.arity_relevant] in hrel.
  move/andP: hrel=> [_ hrel].
  pose proof (type_up_at happ hBa (subst_arity_concl [a] 0 B' s1 hc1)
    (subst_arity_relevant [a] 0 B' hrel) hws hle hUa) as hr.
  pose proof (hcod a ha) as chB.
  rw -(subst_arity_up [a] 0 B' s1 s' hc1) in hr.
  pose proof (type_chain_with_sortings (chain_sym chB) (chain_target_sortings_of wfΣ _) _ hr)
    as hr'.
  eapply conversion_retype; [exact wfΣ| |exact ht].
  eapply conv_upA_beta; [exact hj|exact hB|exact ha|exact hc|exact hf|exact hr'].
Qed.

Lemma normal_derivation_elementary_reduction_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    j (h : normal_derivation Σ j) :
  elementary_reduction h -> reduction_comparison_sound Σ j.
Proof.
  induction h; cbn [elementary_reduction reduction_comparison_sound] in *;
    try solve [intros _; exact tt].
  - intros _ Ty ht. exact (beta_step_comparison_injective wfΣ hNorm hInj ht).
  - intros _ Ty ht. exact (let_step_comparison_sound wfΣ ht).
  - intros _ Ty ht. eapply rel_step_comparison_sound; eassumption.
  - intros _ Ty ht. eapply constant_step_comparison_sound; eassumption.
  - intros _ Ty ht.
    eapply (iota_step_comparison_injective wfΣ hNorm hInj); eassumption.
  - intros hguard Ty ht.
    eapply (irrelevant_iota_step_comparison_sound wfΣ);
      [eapply normal_case_guard_fields; eassumption|exact (hguard Ty ht)|exact ht].
  - intros _ Ty ht.
    match goal with eu : unfold_cofix _ _ = Some _ |- _ =>
      eapply conv_cofix_proj;
        [exact ht|exact (cofix_projection_reduct_typing wfΣ ht eu)|exact eu]
    end.
  - intros hre Ty ht. eapply (proj_step_comparison_injective wfΣ hNorm hInj);
      [eassumption|eassumption|exact ht|exact (hre Ty ht)].
  - intros _ Ty ht. eapply fix_step_comparison_sound; eassumption.
  - intros he Ty ht. apply (mkApps_argument_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros hre Ty ht.
    destruct (annotated_mkApps_argument ht (n := 5) (a := n6) eq_refl) as [ha hA].
    eapply conv_quot_lift with (fa := mk_app_annot na sA sB A B mk3.(aa_arg))
      (m3 := mk3) (args := []);
      [| | | |eassumption|reflexivity|eassumption|exact ha| |exact ht|exact (hre Ty ht)];
      [eassumption|eassumption|eassumption|eassumption|].
    exists n6.(aa_sdom). split; [assumption|now constructor].
  - intros he Ty ht.
    apply (mkApps_argument_comparison_sound wfΣ (pre := [n1; n2; n3; n4; n5])
      (suffix := []) ht).
    exact (IHh he).
  - intros hre Ty ht.
    destruct (annotated_mkApps_argument ht (n := 4) (a := n5) eq_refl) as [ha hA].
    eapply conv_quot_ind with (fa := mk_app_annot na sA sB A B mk3.(aa_arg))
      (args := []);
      [| | | |eassumption|reflexivity|exact ha| |exact ht|exact (hre Ty ht)];
      [eassumption|eassumption|eassumption|eassumption|].
    exists n5.(aa_sdom). split; [assumption|now constructor].
  - intros he Ty ht.
    apply (mkApps_argument_comparison_sound wfΣ (pre := [n1; n2; n3; n4])
      (suffix := []) ht).
    exact (IHh he).
  - intros he Ty ht. apply (app_head_comparison_sound wfΣ ht).
    exact (IHh he _ (annotated_app_head ht)).
  - intros he Ty ht. apply (case_scrutinee_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros he Ty ht. apply (projection_scrutinee_comparison_sound wfΣ ht).
    exact (IHh he).
  - intros _ Ty ht. now apply conv_Refl.
  - intros [he1 he2] Ty ht. pose proof (IHh1 he1 Ty ht) as hc.
    eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hc|].
    apply (IHh2 he2 Ty). exact (conv_typing wfΣ _  _ _ _ hc).2.
  - intros _ Ty ht. exact (up_refl_step_comparison_sound wfΣ ltac:(eassumption) ht).
  - intros _ Ty ht. exact (up_up_step_comparison_sound wfΣ ht).
  - intros _ Ty ht. exact (up_prod_step_comparison_sound wfΣ ltac:(eassumption) ht).
  - intros he Ty ht. exact (up_step_comparison_sound wfΣ ht (IHh he)).
  - intros _ Ty ht. eapply upA_beta_step_comparison_sound; eassumption.
  - intros he Ty ht. exact (upA_step_comparison_sound wfΣ ht (IHh he)).
  - intros _ Ty ht. eapply conv_nat_view;[exact ht|].
    exact (literal_native_view_typing wfΣ ht).
Qed.

Theorem elementary_whred_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ t u T}
    (hr : whred Σ Γ t u) :
  elementary_reduction hr -> typing Σ Γ t T ->
  typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  intros he ht.
  pose proof (normal_derivation_elementary_reduction_sound wfΣ hNorm hInj _ hr he T ht) as hc.
  exact ((conv_typing wfΣ _  _ _ _ hc).2, hc).
Qed.

(** The two premises [elementary_reduction] leaves open, stated once as
    properties of the environment so that no consumer restates them.  Both are
    now THEOREMS, so a consumer of this file that holds a derivation's
    residuals needs neither: the projected field's retyping is proved just
    below, and the irrelevant iota guard is proved by the comparison soundness
    of [PCUICComputationalNormalComparison], where the two derivations the
    guard speaks about are sub-derivations of the node that performs the step.
    They stay as named statements for the consumers that are below those
    proofs. *)
Definition IrrelevantIotaGuardConversion {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
    normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
    normal_form_eqb Σ nl nr = true ->
    (* The case node's own typing, which the reduction soundness has in hand
       wherever this is used.  It is what the two sides' sortings at the guard's
       sort come from, and those are what the type comparison asks for, so the
       statement is in the weakest form a discharge can use. *)
    forall T, typing Σ Γ (tCase ci p c brs) T ->
      convSpec0 typing Σ (ic_context d)  (ic_left d) (ic_right d)
        (tSort p.(psort)).

Definition ProjectedFieldRetyping {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : Type :=
  forall Γ p u pars s args u' arg,
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
    forall T,
      typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
      typing Σ Γ arg T.

(** The projected field, typed at the projection's type.

    This is the one premise of [conv_proj] that speaks of neither conversion
    nor normalization, and [PCUICProjectionConversion] proves it for a redex
    whose constructor node carries the projection's own instance and
    parameters.  A general redex is brought to that shape by the alignment
    [proj_step_comparison_injective] uses, whose premises are the comparisons
    [DeepTypeCtorInjStatement] reads off the two types the scrutinee has, and the projected
    field sits past the parameters, so the field is the SAME term on both
    sides. *)
Theorem projected_field_retyping {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) : ProjectedFieldRetyping Σ.
Proof.
  intros Γ p u pars s args u' arg e eu T ht.
  destruct (annotated_projection_inversion ht)
    as [md [id [cd [pd [hd [cu [hc [hlen [hip [hsf [hcompat hr]]]]]]]]]]].
  pose proof (declared_projection_constructor' hd) as hdc.
  pose proof (constructor_instance_consistent hdc hc) as cu'.
  set (n := context_assumptions md.(ind_params)).
  assert (en : n = md.(ind_npars)).
  { pose proof (on_declared_inductive (proj1 hdc)) as [oi _].
    rw /n (onNpars oi). reflexivity. }
  assert (ep : p.(proj_npars) = md.(ind_npars))
    by exact (eq_sym (proj2 (proj2 hd))).
  assert (hnargs : n <= #|args|).
  { pose proof (nth_error_Some_length e). lia. }
  (* align the constructor with the node the projection names *)
  assert (hc0 : typing Σ Γ (tConstruct p.(proj_ind) 0 u' args)
      (tInd p.(proj_ind) u (pars ++ []))) by (rw app_nil_r; exact hc).
  destruct (ctor_node_align wfΣ hNorm hInj hdc (eq_trans hlen (eq_sym en))
    hnargs hc0) as [hal _].
  fold n in hal. rw app_nil_r in hal.
  (* the aligned redex, at the same type as the original *)
  pose proof (projection_scrutinee_comparison_sound wfΣ ht
    (fun B hB => conversion_retype wfΣ hal hB)) as hscr.
  pose proof (htA := (conv_typing wfΣ _  _ _ _ hscr).2).
  pose proof (hcA := (conv_typing wfΣ _  _ _ _ hal).2).
  destruct (annotated_projection_inversion htA)
    as [md2 [id2 [cd2 [pd2 [hd2 [_ [_ [_ [_ [_ [_ hr2]]]]]]]]]]].
  destruct (annotated_projection_unique hd2 hd) as [-> [-> [-> ->]]].
  (* the data the field lemma wants, all of it about the aligned redex *)
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  assert (hargpars :
    List.firstn md.(ind_npars) (pars ++ List.skipn n args) = pars).
  { rw -hlen firstn_app Nat.sub_diag firstn_all /=. now rw app_nil_r. }
  assert (e' : nth_error (pars ++ List.skipn n args)
      (md.(ind_npars) + p.(proj_arg)) = Some arg).
  { rw en (nth_error_parameters_free md.(ind_npars) p.(proj_arg) pars args
      hlen) -ep. exact e. }
  pose proof (hwalk := constructor_telescope_typing wfΣ hdc hcA).
  pose proof (hnode := cstr_node_type_record_aligned wfΣ hd hlen
    (u := u) (rest := List.skipn n args)).
  exact (hr2 arg (projected_field_typing hdc hps cu hcA hlen hip hwalk hnode
    hargpars (proj1 (proj2 hd)) e').1).
Qed.

(** Once the environment has the guard and the neutral injectivity, every
    reduction a derivation performs is elementary: the projected field's
    retyping is the theorem above and the quotient retyping is
    [quot_reduct_retyping], so no consumer carries either. *)
Lemma normal_derivation_elementary {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hGuard : IrrelevantIotaGuardConversion Σ)
    (hHeads : DeclarativeNeutralInjectivity Σ)
    {j} (h : normal_derivation Σ j) : elementary_reduction h.
Proof.
  pose proof (quot_reduct_retyping wfΣ hNorm hInj hHeads) as hQuot.
  induction h; cbn [elementary_reduction]; try exact tt.
  all: try solve [intros T ht; eapply hGuard; try eassumption;
    eapply normal_case_guard_comparison; eassumption].
  all: try solve [intros T ht;
    eapply (projected_field_retyping wfΣ hNorm hInj); eassumption].
  all: try solve [intros T ht; eapply (fst hQuot); [| | | | | |exact ht];
    [| | | |eassumption|]; eassumption].
  all: try solve [intros T ht; eapply (snd hQuot); [| | | | | |exact ht];
    [| | | |eassumption|]; eassumption].
  all: try solve [split; assumption].
  all: try solve [intros T ht; eapply (snd hQuot); [| | | | | | |exact ht];
    [| | | |eassumption| |]; eassumption].
  all: assumption.
Qed.

(** Weak-head reduction is sound for conversion, with no side condition. *)
Theorem whred_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hGuard : IrrelevantIotaGuardConversion Σ)
    (hHeads : DeclarativeNeutralInjectivity Σ) {Γ t u T}
    (hr : whred Σ Γ t u) :
  typing Σ Γ t T -> typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  intro ht.
  exact (elementary_whred_sound wfΣ hNorm hInj hr
    (normal_derivation_elementary wfΣ hNorm hInj hGuard hHeads hr) ht).
Qed.

Theorem comp_residuals_whred_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ t u T} (hr : whred Σ Γ t u) :
  comp_residuals hr -> typing Σ Γ t T ->
  typing Σ Γ u T × convSpec0 typing Σ Γ  t u T.
Proof.
  intros hres ht.
  exact (elementary_whred_sound wfΣ hNorm hInj hr (comp_residuals_elementary hr hres) ht).
Qed.

Fixpoint normal_reduction_check {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {j} (h : normal_derivation Σ j) : Type :=
  match h with
  | dn_red_term _ _ _ _ _ hr _ | dn_red_type _ _ _ _ hr _ => elementary_reduction hr
  | dn_type_red _ _ _ _ _ hr _ => normal_reduction_check hr
  | dn_normal_red _ _ _ _ _ _ _ _ _ hr _ _ => normal_reduction_check hr
  | _ => unit
  end.

(** The same check, from the residuals a derivation carries rather than from
    the environment's two properties. *)
Lemma comp_residuals_reduction_check {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {j} (h : normal_derivation Σ j) :
  comp_residuals h -> normal_reduction_check h.
Proof.
  induction h; cbn [normal_reduction_check comp_residuals] in *;
    try solve [intros _; exact tt].
  all: try solve [intros [r1 r2]; exact (comp_residuals_elementary _ r1)].
  all: try solve [intros [r1 r2]; exact (IHh1 r1)].
  intros [r1 [r2 r3]]. exact (IHh2 r2).
Qed.

Lemma deep_type_atomic_trace_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ t n s T a}
    (hn : deep_type Σ Γ t n s) :
  normal_reduction_check hn -> typing Σ Γ t T -> normal_atom n = Some a ->
  convSpec0 typing Σ Γ  t a T.
Proof.
  unfold deep_type in hn. depelim hn.
  cbn [normal_reduction_check]. intros he ht ea.
  match goal with
  | hw : normal_derivation _ (nj_type_whnf _ _ _ _) |- _ =>
    pose proof (normal_derivation_atomic_whnf_origin _ hw a ea) as eorigin
  end.
  subst a.
  match goal with
  | hr : normal_derivation _ (nj_red_type _ _ _ _) |- _ => depelim hr
  end.
  match goal with
  | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
    exact (normal_derivation_elementary_reduction_sound wfΣ hNorm hInj _ hr he T ht)
  end.
Qed.

Theorem deep_type_atomic_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ A B n m s s' T a b}
    (hn : deep_type Σ Γ A n s) (hm : deep_type Σ Γ B m s') :
  normal_reduction_check hn -> normal_reduction_check hm ->
  typing Σ Γ A T -> typing Σ Γ B T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> convSpec0 typing Σ Γ  A B T.
Proof.
  intros en em ht hu ea eb e.
  pose proof (deep_type_atomic_trace_sound wfΣ hNorm hInj hn en ht ea) as hta.
  pose proof (deep_type_atomic_trace_sound wfΣ hNorm hInj hm em hu eb) as hub.
  pose proof (conv_typing wfΣ _  _ _ _ hta).2 as ha.
  pose proof (conv_typing wfΣ _  _ _ _ hub).2 as hb.
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hta|].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local ht))| |].
  - eapply normal_atoms_eqb_sound; eassumption.
  - now apply conv_Sym.
Qed.

Lemma deep_normal_atomic_trace_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) {Γ t n A nA s T a}
    (hn : deep_normal Σ Γ t n A nA s) :
  normal_reduction_check hn -> typing Σ Γ t T -> normal_atom n = Some a ->
  convSpec0 typing Σ Γ  t a T.
Proof.
  unfold deep_normal in hn. depelim hn.
  - cbn [normal_reduction_check]. intros he ht ea.
    match goal with
    | hw : normal_derivation _ (nj_normal_whnf _ _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_atomic_whnf_origin _ hw a ea) as eorigin
    end.
    subst a.
    match goal with
    | hr : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => depelim hr
    end.
    match goal with
    | hr : normal_derivation _ (nj_red _ _ _) |- _ =>
      exact (normal_derivation_elementary_reduction_sound wfΣ hNorm hInj _ hr he T ht)
    end.
  - cbn [normal_atom]. intros _ _ ea. discriminate ea.
Qed.

(** Atomic comparison, including the checked reductions to the atomic
    endpoints. Typing of the endpoints comes from declarative conversion. *)
Theorem deep_normal_atomic_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    {Γ t u A B n m nA nB s s' T a b}
    (hn : deep_normal Σ Γ t n A nA s)
    (hm : deep_normal Σ Γ u m B nB s') :
  normal_reduction_check hn -> normal_reduction_check hm ->
  typing Σ Γ t T -> typing Σ Γ u T ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros en em ht hu ea eb e.
  pose proof (deep_normal_atomic_trace_sound wfΣ hNorm hInj hn en ht ea) as hta.
  pose proof (deep_normal_atomic_trace_sound wfΣ hNorm hInj hm em hu eb) as hub.
  pose proof (conv_typing wfΣ _  _ _ _ hta).2 as ha.
  pose proof (conv_typing wfΣ _  _ _ _ hub).2 as hb.
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local ht))|exact hta|].
  eapply conv_Trans; [exact (wf_local_closed_context (typing_wf_local ht))| |].
  - eapply normal_atoms_eqb_sound; eassumption.
  - now apply conv_Sym.
Qed.


End AbstractPositivity.
End ComputationalSoundness.
