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
Theorem iota_reduct_typing_checked_instance {cf : checker_flags}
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

Theorem iota_reduct_typing_aligned {cf : checker_flags}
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

(** All typing premises of irrelevant iota are recovered from the source
    and from the conversion boundary of the guard comparison. The semantic guard is the
    obligation supplied by comparison soundness, not a reduct-typing premise. *)
Theorem irrelevant_iota_reduct_typing_from_guard {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p c brs T s}
    (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs) :
  typing Σ Γ (tCase ci p c brs) T ->
  cumulSpec0 typing Σ (PCUICDeepNormal.ic_context d) Conv
    (PCUICDeepNormal.ic_left d) (PCUICDeepNormal.ic_right d) (tSort s) ->
  typing Σ Γ (PCUICDeepNormal.ic_reduct d) T.
Proof.
  intros ht hguard.
  destruct (annotated_case_parts ht) as [ps [md [id [hd [hp [hc [hs hb]]]]]]].
  assert (md = PCUICDeepNormal.ic_mdecl d /\ id = PCUICDeepNormal.ic_idecl d) as [-> ->].
  { pose proof hd as hg. pose proof (PCUICDeepNormal.ic_declared d) as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    pose proof (declared_inductive_inj hg hg'). intuition congruence. }
  assert (eps : p.(psort) = ps) by (destruct hs; assumption). subst ps.
  assert (hcd : nth_error (PCUICDeepNormal.ic_idecl d).(ind_ctors) 0 =
    Some (PCUICDeepNormal.ic_cdecl d)).
  { rw (PCUICDeepNormal.ic_one_constructor d). reflexivity. }
  assert (hbr : nth_error brs 0 = Some (PCUICDeepNormal.ic_branch d)).
  { exact (f_equal (fun bs => nth_error bs 0) (PCUICDeepNormal.ic_one_branch d)). }
  pose proof (case_type_sorting hd hp hs hc) as hsort.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hguard).1 as hguard_sort.
  pose proof (iota_irrel_conv_boundary hd (PCUICDeepNormal.ic_relevance d)
    (PCUICDeepNormal.ic_elimination d) hc hp hs hb hsort hcd hbr
    hguard_sort hguard) as [hsource hred].
  eapply typing_along_cumul_path;
    [exact (typing_unique_path wfΣ _ _ _ _ hsource ht)|exact hred].
Qed.

Lemma subst_scrutinee_independent_return c σ R :
  subst0 (c :: σ) (lift0 1 R) = subst0 σ R.
Proof.
  change (subst0 ([c] ++ σ) (lift0 1 R) = subst0 σ R).
  rw subst_app_decomp. cbn [map].
  rw (simpl_subst_k [lift0 #|σ| c] R 0 1 eq_refl). reflexivity.
Qed.

Lemma case_result_type_independent_scrutinee {cf : checker_flags}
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
Theorem cofix_case_reduct_typing_nondependent_return {cf : checker_flags}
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

(** A closed return makes both dependent applications reduce to the same
    return term. This discharges cofix-case typing without assuming a
    conversion between the cofixpoint and its unfolding.  Both of these are now
    redundant: [ComputationalSoundness.cofix_case_scrutinee_absurd] shows that a
    case on a cofixpoint application is never well typed at all.  They are kept
    because they say something about the motive rather than about the scrutinee's
    family, and would survive a specification that allowed a case on a
    coinductive. *)
Theorem cofix_case_reduct_typing_closed_return {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ ci p mfix idx args narg fn brs T} :
  typing Σ Γ (tCase ci p (mkApps (tCoFix mfix idx) args) brs) T ->
  unfold_cofix mfix idx = Some (narg, fn) -> closedn 0 p.(preturn) = true ->
  typing Σ Γ (tCase ci p (mkApps fn args) brs) T.
Proof.
  intros ht eu hclosed.
  eapply (cofix_case_reduct_typing_nondependent_return wfΣ ht eu
    (R := p.(preturn))).
  symmetry. now apply lift_closed.
Qed.

End ComputationalReductionTyping.

Print Assumptions ComputationalReductionTyping.iota_reduct_typing_checked_instance.
Print Assumptions ComputationalReductionTyping.irrelevant_iota_reduct_typing_from_guard.
Print Assumptions ComputationalReductionTyping.cofix_case_reduct_typing_nondependent_return.
