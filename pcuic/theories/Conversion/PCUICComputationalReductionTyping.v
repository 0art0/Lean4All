(* Distributed under the terms of the MIT license. *)
(** Typing of computational eliminator reducts, recovered from input typing. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICUnivSubst PCUICUnivSubstitutionConv PCUICEquality
  PCUICClosed PCUICContextSubst PCUICCaseInstantiation PCUICAnnotatedBeta
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp
  PCUICSubslet PCUICSubstitution PCUICCtxInst PCUICSubstCongr
  PCUICAnnotatedProjection PCUICAnnotatedSmash PCUICFixTyping
  PCUICBranchInstantiation PCUICIrrelevantIota PCUICAnnotatedSpine PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalSound PCUICComputationalNormalSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Module ComputationalReductionTyping.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import ComputationalSoundness.

(** [conv_subslet_head_comparison] and the cofix-projection development moved
    to [PCUICComputationalNormalSound], where the check's [dn_cofix_proj] case
    needs the reduct typing; they are in scope through
    [Import ComputationalSoundness]. *)

(** [constructor_telescope_typing] and
    [constructor_telescope_at_compared_instance] moved to
    [PCUICComputationalNormalSound], where the iota and projection comparisons
    need them; they are in scope through [Import ComputationalSoundness]. *)

(** The computational instance check permits semantically equal universes.
    The constructor conclusion must still align with the predicate's family;
    all argument typing is recovered from the source. *)
Theorem iota_reduct_typing_checked_instance {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br md id cd T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true ->
  cstr_node_type ci.(ci_ind) md cd p.(puinst) args =
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  nth_error brs k = Some br ->
  typing Σ Γ (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ht hd eu enode hbr.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eu) as hu.
  destruct (annotated_case_parts ht) as [ps [md' [id' [hdi [hp [hc [hs hb]]]]]]].
  assert (md' = md /\ id' = id) as [-> ->].
  { pose proof hdi as hg'. pose proof (proj1 hd) as hg.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg' hg). intuition congruence. }
  assert (hv : consistent_instance_ext Σ md.(ind_universes) p.(puinst)).
  { destruct hs; assumption. }
  pose proof (constructor_telescope_at_compared_instance wfΣ hd hc hv hu) as hargs.
  pose proof (case_type_sorting hdi hp hs hc) as hsort.
  pose proof (iota_rel_conv_boundary hdi hu hc (proj2 hd) hargs enode hp hs hb hsort hbr)
    as [hsource hred].
  eapply typing_along_cumul_path; [|exact hred].
  exact (typing_unique_path wfΣ _ _ _ _ hsource ht).
Qed.

Theorem iota_reduct_typing_aligned {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci k u args p brs br md id cd T} :
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  u = p.(puinst) ->
  cstr_node_type ci.(ci_ind) md cd p.(puinst) args =
    tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  nth_error brs k = Some br ->
  typing Σ Γ (iota_red ci.(ci_npar) p args br) T.
Proof.
  intros ht hd -> enode hbr.
  eapply iota_reduct_typing_checked_instance; [exact wfΣ|exact ht|exact hd| |exact enode|exact hbr].
  apply normal_instance_eqb_spec.
  apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.

Lemma subst_scrutinee_independent_return c σ R :
  subst0 (c :: σ) (lift0 1 R) = subst0 σ R.
Proof.
  change (subst0 ([c] ++ σ) (lift0 1 R) = subst0 σ R).
  rw subst_app_decomp. cbn [map].
  rw (simpl_subst_k [lift0 #|σ| c] R 0 1 eq_refl). reflexivity.
Qed.

Lemma case_result_type_independent_scrutinee {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ci p c c' ps md id R} :
  declared_inductive Σ ci.(ci_ind) md id ->
  typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort ps) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id p.(pindices)
    (case_predicate_context ci.(ci_ind) md id p) ->
  typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  p.(preturn) = lift0 1 R ->
  cumulSpec0 typing Σ Γ Conv
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c') (tSort ps).
Proof.
  intros hd hp hs hc hc' ereturn.
  destruct (case_predicate_spine_subst_split (typing_wf_local hc) hd hs hc)
    as [na [sd [ty [Δidx [sind [hctx [hidx hrest]]]]]]].
  assert (hcs : context_subst (case_predicate_context ci.(ci_ind) md id p)
    (p.(pindices) ++ [c]) (c :: sind)).
  { rw hctx. now constructor. }
  assert (hcs' : context_subst (case_predicate_context ci.(ci_ind) md id p)
    (p.(pindices) ++ [c']) (c' :: sind)).
  { rw hctx. now constructor. }
  pose proof (case_type_beta hd hp hs hc hcs) as hb.
  pose proof (case_type_beta hd hp hs hc' hcs') as hb'.
  rw ereturn subst_scrutinee_independent_return in hb.
  rw ereturn subst_scrutinee_independent_return in hb'.
  eapply cumul_Trans; [exact (wf_local_closed_context (typing_wf_local hc))|exact hb|].
  apply cumul_Sym. exact hb'.
Qed.

(** The return can mention indices and ambient variables, but does not mention
    the scrutinee binder. This is a syntactic constraint, not reduct typing. *)
Theorem cofix_case_reduct_typing_nondependent_return {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p mfix idx args narg fn brs T R} :
  typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T ->
  unfold_cofix mfix idx = Some (narg, fn) -> p.(preturn) = lift0 1 R ->
  typing Σ Γ (tCase ci p (mkApps fn args) brs) T.
Proof.
  intros ht eu ereturn.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  pose proof (unfold_cofix_apps_typing hc eu) as hc'.
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (case_type_sorting hd hp hs hc') as hsort'.
  pose proof (case_result_type_independent_scrutinee wfΣ hd hp hs hc hc' ereturn) as ctype.
  assert (hsource : typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs)
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices)
      (mkApps (tCoFix mfix idx) args))) by (eapply type_Case; eassumption).
  eapply typing_along_cumul_path;
    [exact (typing_unique_path wfΣ _ _ _ _ hsource ht)|].
  eapply type_Cumul; [eapply type_Case; eassumption|exact hsort|].
  now apply cumul_Sym.
Qed.


End AbstractPositivity.
End ComputationalReductionTyping.
