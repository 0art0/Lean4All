(* Run 135: generated twin of NestedMvpCtorTyping at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(* Distributed under the terms of the MIT license. *)
(** * Typing of the compiled original constructors (route (b), step (b2))

    [ncc_typed] for the original constructors of [mvp_compile]: the
    parameter variables instantiate a closed assumption telescope
    ([ctx_inst_rels], [ctx_inst_params]); leading fields are transported
    from the source [on_cargs]; trailing occurrence fields and the result
    are typed by [type_Ind]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpBetaX NestedMvpShare.
From MetaRocq.SetModel Require Import NestedMvpCapSort NestedMvpLateG NestedMvpBetaMt.
From MetaRocq.SetModel Require Import NestedMvpCapT NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx .
Set Default Goal Selector "!".

Section WithOrc1.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Local Abbreviation subst_rel_lift_shift := (NestedMvpCtorTyping.subst_rel_lift_shift) (only parsing).
Local Abbreviation subst_context_rel_lift_shift := (NestedMvpCtorTyping.subst_context_rel_lift_shift) (only parsing).
Local Abbreviation assumption_context_snoc := (NestedMvpCtorTyping.assumption_context_snoc) (only parsing).

Section Rels.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).
Local Abbreviation mvp_rel_inst_check_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_sound (cf:=cf) (gc:=gc) Σ) (only parsing).
Local Abbreviation mvp_rel_inst_check_at_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_at_sound (cf:=cf) (gc:=gc) Σ) (only parsing).
Local Abbreviation mvp_rel_inst_check_loc_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_loc_sound (cf:=cf) (gc:=gc) Σ) (only parsing).
Local Abbreviation ctx_inst_rels := (NestedMvpCtorTyping.ctx_inst_rels (cf:=cf) (gc:=gc) Σ) (only parsing).
Local Abbreviation ctx_inst_params := (NestedMvpCtorTyping.ctx_inst_params (cf:=cf) (gc:=gc) Σ) (only parsing).
End Rels.
Local Abbreviation mvp_rel_inst_check_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_sound) (only parsing).
Local Abbreviation mvp_rel_inst_check_at_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_at_sound) (only parsing).
Local Abbreviation mvp_rel_inst_check_loc_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_loc_sound) (only parsing).
Local Abbreviation ctx_inst_rels := (NestedMvpCtorTyping.ctx_inst_rels) (only parsing).
Local Abbreviation ctx_inst_params := (NestedMvpCtorTyping.ctx_inst_params) (only parsing).
Local Abbreviation All2_nth_sig := (NestedMvpCtorTyping.All2_nth_sig) (only parsing).
Local Abbreviation sorts_local_ctx_nth := (NestedMvpCtorTyping.sorts_local_ctx_nth) (only parsing).
Local Abbreviation assumption_fields_none := (NestedMvpCtorTyping.assumption_fields_none) (only parsing).
Local Abbreviation nondep_fields_assumption := (NestedMvpCtorTyping.nondep_fields_assumption) (only parsing).
Local Abbreviation repeat_order_prefix := (NestedMvpCtorTyping.repeat_order_prefix) (only parsing).
Local Abbreviation mvp_occ_sorts_nth := (NestedMvpCtorTyping.mvp_occ_sorts_nth (hxf:=hxf)) (only parsing).
Local Abbreviation lift_typing_retype := (NestedMvpCtorTyping.lift_typing_retype) (only parsing).
Local Abbreviation relevance_sort_of_product := (NestedMvpCtorTyping.relevance_sort_of_product) (only parsing).
Local Abbreviation mvp_lt_le_false := (NestedMvpCtorTyping.mvp_lt_le_false) (only parsing).
Local Abbreviation mvp_snoc_ge := (NestedMvpCtorTyping.mvp_snoc_ge) (only parsing).
Local Abbreviation mvp_snoc_gt := (NestedMvpCtorTyping.mvp_snoc_gt) (only parsing).
Local Abbreviation mvp_inv_snoc := (NestedMvpCtorTyping.mvp_inv_snoc) (only parsing).
Local Abbreviation copy_nb := (NestedMvpCtorTyping.copy_nb) (only parsing).
Local Abbreviation copy_nb_snoc := (NestedMvpCtorTyping.copy_nb_snoc) (only parsing).
Local Abbreviation lift_typing_resort := (NestedMvpCtorTyping.lift_typing_resort) (only parsing).
Local Abbreviation lift_typing_retype_inst := (NestedMvpCtorTyping.lift_typing_retype_inst) (only parsing).
Local Abbreviation lift_TermTyp_map := (NestedMvpCtorTyping.lift_TermTyp_map) (only parsing).
Local Abbreviation mvp_inst_sorts_rev := (NestedMvpCtorTyping.mvp_inst_sorts_rev) (only parsing).

(** ** Monomorphic transport (for the containers of copies) *)

Section Mono.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Local Abbreviation mono_wf_ext_wk := (NestedMvpCtorTyping.mono_wf_ext_wk (cf:=cf) (gc:=gc) (pc:=pc)) (only parsing).
Local Abbreviation mono_typing_transfer := (NestedMvpCtorTyping.mono_typing_transfer (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
Local Abbreviation mono_complete_typing := (NestedMvpCtorTyping.mono_complete_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
Local Abbreviation poly_complete_typing := (NestedMvpCtorTyping.poly_complete_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
Local Abbreviation subslet_sorts := (NestedMvpCtorTyping.subslet_sorts (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation subslet_closed := (NestedMvpCtorTyping.subslet_closed (cf:=cf) (gc:=gc)) (only parsing).
End Mono.
Local Abbreviation mono_wf_ext_wk := (NestedMvpCtorTyping.mono_wf_ext_wk) (only parsing).
Local Abbreviation mono_typing_transfer := (NestedMvpCtorTyping.mono_typing_transfer) (only parsing).
Local Abbreviation mono_complete_typing := (NestedMvpCtorTyping.mono_complete_typing) (only parsing).
Local Abbreviation poly_complete_typing := (NestedMvpCtorTyping.poly_complete_typing) (only parsing).
Local Abbreviation subslet_sorts := (NestedMvpCtorTyping.subslet_sorts) (only parsing).
Local Abbreviation subslet_closed := (NestedMvpCtorTyping.subslet_closed) (only parsing).
Local Abbreviation mvp_params_at_nth := (NestedMvpCtorTyping.mvp_params_at_nth) (only parsing).
Local Abbreviation subst_params_at_lift := (NestedMvpCtorTyping.subst_params_at_lift) (only parsing).
Local Abbreviation mvp_copy_indices_context := (NestedMvpCtorTyping.mvp_copy_indices_context) (only parsing).
Local Abbreviation rev_lift_context_nth := (NestedMvpCtorTyping.rev_lift_context_nth) (only parsing).
Local Abbreviation rev_subst_context_nth := (NestedMvpCtorTyping.rev_subst_context_nth) (only parsing).
Local Abbreviation mvp_key_indices_nth := (NestedMvpCtorTyping.mvp_key_indices_nth) (only parsing).
Local Abbreviation mvp_key_indices_length := (NestedMvpCtorTyping.mvp_key_indices_length) (only parsing).
Local Abbreviation mvp_key_indices_assumptions := (NestedMvpCtorTyping.mvp_key_indices_assumptions) (only parsing).
Local Abbreviation closed_ctx_subst := (NestedMvpCtorTyping.closed_ctx_subst) (only parsing).
Local Abbreviation closedn_ctx_rev_nth := (NestedMvpCtorTyping.closedn_ctx_rev_nth) (only parsing).
Local Abbreviation closed_tele_subst := (NestedMvpCtorTyping.closed_tele_subst) (only parsing).
Local Abbreviation closed_tele_subst_k := (NestedMvpCtorTyping.closed_tele_subst_k) (only parsing).
Local Abbreviation closedn_ctx_rev_nth_k := (NestedMvpCtorTyping.closedn_ctx_rev_nth_k) (only parsing).
Local Abbreviation params_tele_lift := (NestedMvpCtorTyping.params_tele_lift) (only parsing).
Local Abbreviation ctx_inst_closed_prefix := (NestedMvpCtorTyping.ctx_inst_closed_prefix) (only parsing).
Local Abbreviation All2_map_mapi_rec := (NestedMvpCtorTyping.All2_map_mapi_rec) (only parsing).
Local Abbreviation All2_map_mapi := (NestedMvpCtorTyping.All2_map_mapi) (only parsing).
Local Abbreviation All2_map_seq := (NestedMvpCtorTyping.All2_map_seq) (only parsing).
Local Abbreviation ctx_inst_in_typed := (NestedMvpCtorTyping.ctx_inst_in_typed) (only parsing).
Local Abbreviation ctx_inst_forallb := (NestedMvpCtorTyping.ctx_inst_forallb) (only parsing).


(** ** G7e (E4): the sort of a copy with captures

    [mvp_sort_lift caps s] is the supremum of a [Type] sort with the
    capture sorts.  The inequalities that [check_ind_sorts] and the field
    typings of the compiled block need are all consequences of the
    supremum construction ([leq_universe_sup_l/_r/_mon] and the least upper
    bound property below); none is decided against the constraint graph. *)
Section SortLift.
Context {cf : checker_flags}.
Local Abbreviation mvp_univ_lift := (NestedMvpCtorTyping.mvp_univ_lift) (only parsing).
Local Abbreviation mvp_sort_lift_univ := (NestedMvpCtorTyping.mvp_sort_lift_univ) (only parsing).
Local Abbreviation mvp_sort_lift_relevance := (NestedMvpCtorTyping.mvp_sort_lift_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_relevance := (NestedMvpCtorTyping.mvp_cap_sort_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_t_relevance := (NestedMvpCtorTyping.mvp_cap_sort_t_relevance) (only parsing).
Local Abbreviation leq_universe_sup_lub := (NestedMvpCtorTyping.leq_universe_sup_lub) (only parsing).
Local Abbreviation leq_universe_sup_pi := (NestedMvpCtorTyping.leq_universe_sup_pi) (only parsing).
Local Abbreviation mvp_univ_lift_le := (NestedMvpCtorTyping.mvp_univ_lift_le) (only parsing).
Local Abbreviation mvp_univ_lift_cap := (NestedMvpCtorTyping.mvp_univ_lift_cap) (only parsing).
Local Abbreviation mvp_univ_lift_lub := (NestedMvpCtorTyping.mvp_univ_lift_lub) (only parsing).
Local Abbreviation mvp_univ_lift_mon := (NestedMvpCtorTyping.mvp_univ_lift_mon) (only parsing).
Local Abbreviation mvp_univ_lift_pi := (NestedMvpCtorTyping.mvp_univ_lift_pi) (only parsing).
Local Abbreviation mvp_sort_lift_le := (NestedMvpCtorTyping.mvp_sort_lift_le) (only parsing).
Local Abbreviation mvp_sort_lift_cap := (NestedMvpCtorTyping.mvp_sort_lift_cap) (only parsing).
Local Abbreviation mvp_sort_lift_lub := (NestedMvpCtorTyping.mvp_sort_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_mon := (NestedMvpCtorTyping.mvp_sort_lift_mon) (only parsing).
Local Abbreviation mvp_sort_lift_pi := (NestedMvpCtorTyping.mvp_sort_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_fixed := (NestedMvpCtorTyping.mvp_arg_smaller_lift_fixed) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_rec := (NestedMvpCtorTyping.mvp_arg_smaller_lift_rec) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_pi := (NestedMvpCtorTyping.mvp_arg_smaller_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_lub := (NestedMvpCtorTyping.mvp_arg_smaller_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_wf := (NestedMvpCtorTyping.mvp_sort_lift_wf (cf:=cf)) (only parsing).
End SortLift.
Local Abbreviation mvp_univ_lift := (NestedMvpCtorTyping.mvp_univ_lift) (only parsing).
Local Abbreviation mvp_sort_lift_univ := (NestedMvpCtorTyping.mvp_sort_lift_univ) (only parsing).
Local Abbreviation mvp_sort_lift_relevance := (NestedMvpCtorTyping.mvp_sort_lift_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_relevance := (NestedMvpCtorTyping.mvp_cap_sort_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_t_relevance := (NestedMvpCtorTyping.mvp_cap_sort_t_relevance) (only parsing).
Local Abbreviation leq_universe_sup_lub := (NestedMvpCtorTyping.leq_universe_sup_lub) (only parsing).
Local Abbreviation leq_universe_sup_pi := (NestedMvpCtorTyping.leq_universe_sup_pi) (only parsing).
Local Abbreviation mvp_univ_lift_le := (NestedMvpCtorTyping.mvp_univ_lift_le) (only parsing).
Local Abbreviation mvp_univ_lift_cap := (NestedMvpCtorTyping.mvp_univ_lift_cap) (only parsing).
Local Abbreviation mvp_univ_lift_lub := (NestedMvpCtorTyping.mvp_univ_lift_lub) (only parsing).
Local Abbreviation mvp_univ_lift_mon := (NestedMvpCtorTyping.mvp_univ_lift_mon) (only parsing).
Local Abbreviation mvp_univ_lift_pi := (NestedMvpCtorTyping.mvp_univ_lift_pi) (only parsing).
Local Abbreviation mvp_sort_lift_le := (NestedMvpCtorTyping.mvp_sort_lift_le) (only parsing).
Local Abbreviation mvp_sort_lift_cap := (NestedMvpCtorTyping.mvp_sort_lift_cap) (only parsing).
Local Abbreviation mvp_sort_lift_lub := (NestedMvpCtorTyping.mvp_sort_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_mon := (NestedMvpCtorTyping.mvp_sort_lift_mon) (only parsing).
Local Abbreviation mvp_sort_lift_pi := (NestedMvpCtorTyping.mvp_sort_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_fixed := (NestedMvpCtorTyping.mvp_arg_smaller_lift_fixed) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_rec := (NestedMvpCtorTyping.mvp_arg_smaller_lift_rec) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_pi := (NestedMvpCtorTyping.mvp_arg_smaller_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_lub := (NestedMvpCtorTyping.mvp_arg_smaller_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_wf := (NestedMvpCtorTyping.mvp_sort_lift_wf) (only parsing).

(** ** G7e (E3): the declared levels of a block are global levels

    [mvp_lv_block md acc] collects the non-variable levels written in the
    arities and constructor types of [md].  For a well-typed block they are
    levels of the global universe set, so the declared-levels alternative of
    [mvp_ufreeb] implies [wf_universes] ([mvp_ufreeb_wf]). *)
Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Local Abbreviation mvp_lv_block_sub := (NestedMvpCtorTyping.mvp_lv_block_sub (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
Local Abbreviation mvp_lv_block_declared := (NestedMvpCtorTyping.mvp_lv_block_declared (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
End Blocks.
Local Abbreviation mvp_lv_block_sub := (NestedMvpCtorTyping.mvp_lv_block_sub) (only parsing).
Local Abbreviation mvp_lv_block_declared := (NestedMvpCtorTyping.mvp_lv_block_declared) (only parsing).
Local Abbreviation mvp_varity := (NestedMvpCtorTyping.mvp_varity) (only parsing).
Local Abbreviation mvp_cvx_sound_copy_cv := (NestedMvpCtorTyping.mvp_cvx_sound_copy_cv (orc:=orc)) (only parsing).
#[local] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cv _)) => (eapply mvp_cvx_sound_copy_cv; eassumption) : typeclass_instances.
Local Abbreviation mvp_cvx_sound_copy_cvy := (NestedMvpCtorTyping.mvp_cvx_sound_copy_cvy (orc:=orc)) (only parsing).
Local Abbreviation mvp_cvy_le_refl := (NestedMvpCtorTyping.mvp_cvy_le_refl (orc:=orc)) (only parsing).
#[local] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cvy _)) => (eapply mvp_cvx_sound_copy_cvy; eassumption) : typeclass_instances.
#[local] Hint Extern 0 (mvp_cvy_le _ (mvp_copy_cvy _)) => (exact (mvp_cvy_le_refl _)) : typeclass_instances.
Local Abbreviation mvp_blead_cvxb := (NestedMvpCtorTyping.mvp_blead_cvxb (orc:=orc)) (only parsing).
Local Abbreviation mvp_blead_cvxb_mono := (NestedMvpCtorTyping.mvp_blead_cvxb_mono (orc:=orc)) (only parsing).
Local Abbreviation mvp_blead_cvxb_cvy := (NestedMvpCtorTyping.mvp_blead_cvxb_cvy (orc:=orc)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylr := (NestedMvpCtorTyping.mvp_beta_key_okb_wylr (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_of := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_inv := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_inv (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_lic_sound_cvic := (NestedMvpCtorTyping.mvp_lic_sound_cvic (orc:=orc)) (only parsing).
Local Abbreviation mvp_lic_le_cvic := (NestedMvpCtorTyping.mvp_lic_le_cvic (orc:=orc)) (only parsing).
Local Abbreviation mvp_lsc_sound_lsc0 := (NestedMvpCtorTyping.mvp_lsc_sound_lsc0) (only parsing).
#[local] Hint Extern 0 (mvp_lic_sound _ (mvp_lead_cvic _ _)) => (eapply mvp_lic_sound_cvic; first [eassumption|typeclasses eauto]) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lic_le _ (mvp_lead_cvic _ _)) => (apply mvp_lic_le_cvic; typeclasses eauto) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lsc_sound _ (mvp_lsc0 _)) => (exact (mvp_lsc_sound_lsc0 _)) : typeclass_instances.
#[local] Hint Extern 0 (mvp_lsc_le _ (mvp_lsc0 _)) => (exact (mvp_lsc_le_refl _)) : typeclass_instances.
Local Abbreviation mvp_blead_gb_cvx := (NestedMvpCtorTyping.mvp_blead_gb_cvx (orc:=orc)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_g_of_x := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_g_of_x (orc:=orc) (hxf:=hxf)) (only parsing).

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
(* Run 60 (decision F stage 3): the compiled block is generic in its copy
   list [cps]; [mvp_compile] is the instance [cps := mvp_copies] (by
   unfolding), [mvp_compile_born] the instance [cps := mvp_copies_born]. *)
Context (cps : list nested_body_view).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps) (only parsing).
Local Abbreviation Σs := (arities_env Σ kn md) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Local Abbreviation sw := (mvp_swap kn target) (only parsing).
Local Notation rn := (nested_map_names sw).

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 Σ0.(declarations) kn target md).
(* Run 60: the copy list keeps the arity of every old copy (it may change
   their constructors and append copies). *)
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Local Abbreviation mvp_mt_original_body := (NestedMvpCtorTyping.mvp_mt_original_body (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_mt_old_body := (NestedMvpCtorTyping.mvp_mt_old_body (ft:=ft) (hxf:=hxf) Σ0 kn target md cps hcpsa) (only parsing).
Local Abbreviation mvp_wf_source := (NestedMvpCtorTyping.mvp_wf_source (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_lambda_body_typed := (NestedMvpCtorTyping.mvp_lambda_body_typed (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation mvp_up_body_typed := (NestedMvpCtorTyping.mvp_up_body_typed (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation mvp_strip_up_typed := (NestedMvpCtorTyping.mvp_strip_up_typed (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation lookup_env_fresh := (NestedMvpCtorTyping.lookup_env_fresh Σ0) (only parsing).
Local Abbreviation mvp_swap_fixes := (NestedMvpCtorTyping.mvp_swap_fixes Σ0 kn target fkn ftg) (only parsing).
Local Abbreviation mvp_params_wf := (NestedMvpCtorTyping.mvp_params_wf (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI) (only parsing).
Local Abbreviation mvp_params_closed := (NestedMvpCtorTyping.mvp_params_closed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md wfΣ0 onI) (only parsing).
Local Abbreviation mvp_params_fixed := (NestedMvpCtorTyping.mvp_params_fixed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg onI) (only parsing).
Local Abbreviation mvp_params_assumption := (NestedMvpCtorTyping.mvp_params_assumption md hpa) (only parsing).
Local Abbreviation mvp_params_context := (NestedMvpCtorTyping.mvp_params_context md hpa) (only parsing).
Local Abbreviation mvp_block := (NestedMvpCtorTyping.mvp_block md hblk) (only parsing).
Local Abbreviation mvp_rename_fixes := (NestedMvpCtorTyping.mvp_rename_fixes Σ0 kn target fkn) (only parsing).
Local Abbreviation mvp_indices_wf := (NestedMvpCtorTyping.mvp_indices_wf (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md wfΣ0 onI) (only parsing).
Local Abbreviation mvp_app_eq_len := (NestedMvpCtorTyping.mvp_app_eq_len kn target) (only parsing).
Local Abbreviation mvp_indices_fixed_by := (NestedMvpCtorTyping.mvp_indices_fixed_by (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 onI) (only parsing).
Local Abbreviation mvp_indices_fixed := (NestedMvpCtorTyping.mvp_indices_fixed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg onI) (only parsing).

(** The compiled original carries the (renamed, hence unchanged) source
    index telescope. *)
Lemma mvp_original_body_indices i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_indices (mvp_original_body Σ0.(declarations) kn target md b) = b.(ind_indices).
Proof.
  intros hb. have ha := mvp_indexed_capb3_assumptions _ _ _ _ hidx b (nth_error_In _ _ hb).
  rewrite -(mvp_indices_fixed_by _ _ _ mvp_rename_fixes hb).
  rewrite /nested_body_indices /= /mvp_original_indices /nested_binders_context map_rev List.rev_involutive map_map.
  move: ha. clear. induction (ind_indices b) as [|[na [bd|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
  intros h. now rewrite IH.
Qed.
Local Abbreviation mvp_npars_eq := (NestedMvpCtorTyping.mvp_npars_eq (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md onI hblk) (only parsing).
Local Abbreviation mvp_source_body := (NestedMvpCtorTyping.mvp_source_body (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI) (only parsing).

Lemma mvp_rename_arities : rename_mib_agree sw (arities_decl md) (arities_decl mt).
Proof.
  destruct mvp_block as (hf & hv & hr).
  split; cbn [arities_decl ind_finite ind_npars ind_npars_rec ind_params ind_universes ind_variance ind_bodies
    mt mvp_compile nested_declaration_block].
  - now rewrite hf.
  - rewrite /mvp_params List.length_rev length_map. now rewrite mvp_npars_eq.
  - rewrite /mvp_params List.length_rev length_map. now rewrite hr.
  - rewrite mvp_params_context. exact (eq_sym mvp_params_fixed).
  - reflexivity.
  - reflexivity.
  - intros i b. rewrite nth_error_map. destruct (nth_error (ind_bodies md) i) as [b0|] eqn:hb; [|discriminate].
    intros [= <-]. rewrite nth_error_map.
    have hc := mvp_mt_original_body _ _ hb.
    cbn [mt nested_declaration_block ind_bodies] in hc. rewrite hc. cbn [option_map].
    pose proof (mvp_source_body _ _ hb) as ob. have hfx := mvp_indices_fixed _ _ hb.
    have hbi := mvp_original_body_indices _ _ hb.
    rewrite /arities_body /rename_oib. f_equal. f_equal.
    + transitivity (ind_indices b0); [exact hbi|exact (eq_sym hfx)].
    + rewrite nested_declaration_body_arity (ind_arity_eq ob) hbi.
      rewrite !rn_it_mkProd_or_LetIn mvp_params_context hfx.
      cbn. f_equal. exact (eq_sym mvp_params_fixed).
    + rewrite nested_declaration_body_sort (ind_type_sort_eq ob) hbi.
      rewrite mvp_params_context. reflexivity.
Qed.
Local Abbreviation mvp_swap_kn := (NestedMvpCtorTyping.mvp_swap_kn kn target) (only parsing).
Local Abbreviation mvp_swap_to_target := (NestedMvpCtorTyping.mvp_swap_to_target kn target) (only parsing).
Local Abbreviation mvp_lookup_target := (NestedMvpCtorTyping.mvp_lookup_target Σ0 target ftg) (only parsing).
Local Abbreviation mvp_rename_base := (NestedMvpCtorTyping.mvp_rename_base (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target wfΣ0 fkn ftg) (only parsing).

Lemma mvp_agree : rename_agree sw Σs.1 Σt.1.
Proof.
  exact (rename_agree_arities_env sw Σ Σ0 kn target md mt mvp_rename_base mvp_swap_kn mvp_lookup_target
    mvp_rename_arities).
Qed.

Lemma mvp_prefix_agree : forall k m m', lookup_env Σs.1 k = Some (InductiveDecl m) ->
  lookup_env Σt.1 (sw k) = Some (InductiveDecl m') -> uniform_prefix (sw k) m' = uniform_prefix k m.
Proof.
  apply (prefix_agree_arities_env sw Σ0 Σ0 kn target md mt).
  - apply prefix_agree_on_fixed. intros k m h. split; [|exact h].
    apply mvp_swap_fixes. now rewrite h.
  - exact mvp_swap_kn.
  - exact mvp_swap_to_target.
  - exact (rma_npars _ _ _ mvp_rename_arities).
Qed.

Lemma mvp_rec_agree : rename_rec_agree sw Σs.1 Σt.1.
Proof.
  apply (rename_rec_agree_arities sw Σ0 kn target md mt mvp_swap_fixes mvp_swap_kn mvp_swap_to_target).
  - intros hb. rewrite  /nested_declaration_block /= /mvp_originals hb (hcps0 hb).
    reflexivity.
  - exact (rma_finite _ _ _ mvp_rename_arities).
Qed.
Local Abbreviation mvp_fresh_target := (NestedMvpCtorTyping.mvp_fresh_target (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 ftg) (only parsing).

Lemma mvp_typing_swap Γ t T : Σs ;;; Γ |- t : T -> Σt ;;; nested_map_context sw Γ |- rn t : rn T.
Proof.
  exact (typing_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ t T).
Qed.

Lemma mvp_lift_typing_swap Γ j : lift_typing typing Σs Γ j ->
  lift_typing typing Σt (nested_map_context sw Γ) (judgment_map rn j).
Proof.
  intros h. apply (lt_rn sw Σs.1 univs Σt.1).
  eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, mvp_typing_swap _ _ _ ht).
Qed.

Lemma mvp_wf_local_swap Γ : wf_local Σs Γ -> wf_local Σt (nested_map_context sw Γ).
Proof.
  exact (wf_local_rename_inductives sw Σs.1 univs Σt.1 mvp_agree (mvp_swap_injective kn target)
    mvp_prefix_agree mvp_rec_agree mvp_fresh_target Γ).
Qed.
(** *** Universes: the abstract instance acts as the identity *)

Local Notation uabs := (abstract_ind_instance mt).
Local Abbreviation mvp_wf_ext_wk := (NestedMvpCtorTyping.mvp_wf_ext_wk (cf:=cf) (gc:=gc) (pc:=pc) Σ0 md wfΣ0 hud) (only parsing).
Local Abbreviation mvp_sort_id := (NestedMvpCtorTyping.mvp_sort_id (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 hud) (only parsing).
Local Abbreviation mvp_params_inst := (NestedMvpCtorTyping.mvp_params_inst (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI) (only parsing).
Local Abbreviation mvp_indices_inst := (NestedMvpCtorTyping.mvp_indices_inst (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI) (only parsing).
Local Abbreviation mvp_indices_closed := (NestedMvpCtorTyping.mvp_indices_closed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md wfΣ0 onI) (only parsing).
Local Abbreviation mvp_consistent := (NestedMvpCtorTyping.mvp_consistent (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 hud) (only parsing).
Local Abbreviation mvp_target_declared := (NestedMvpCtorTyping.mvp_target_declared (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_params_len := (NestedMvpCtorTyping.mvp_params_len md) (only parsing).
Local Abbreviation mvp_type_ind := (NestedMvpCtorTyping.mvp_type_ind (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation mvp_type_iind := (NestedMvpCtorTyping.mvp_type_iind (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation mvp_type_ind_old := (NestedMvpCtorTyping.mvp_type_ind_old (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa hcpsa) (only parsing).
Local Abbreviation mvp_type_iind_old := (NestedMvpCtorTyping.mvp_type_iind_old (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa hcpsa) (only parsing).
Local Abbreviation mvp_wf_sort_source := (NestedMvpCtorTyping.mvp_wf_sort_source (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_fixes_target_kn := (NestedMvpCtorTyping.mvp_fixes_target_kn Σ0 kn target md ftg ne) (only parsing).
Local Abbreviation mvp_field_rename := (NestedMvpCtorTyping.mvp_field_rename (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 hud fkn ftg ne onI) (only parsing).
Local Abbreviation mvp_params_app := (NestedMvpCtorTyping.mvp_params_app (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg onI) (only parsing).
Local Abbreviation mvp_body_sort_wf := (NestedMvpCtorTyping.mvp_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md wfΣ0 onI) (only parsing).

Lemma mvp_params_wf_target : wf_local Σt md.(ind_params).
Proof.
  have h := PCUICWeakeningEnvTyp.weaken_wf_local Σ Σs.1 _ wfΣ0 (nested_arities_extends Σ kn md) mvp_wf_source mvp_params_wf.
  have h' := mvp_wf_local_swap _ (h gcc). rewrite /nested_map_context mvp_params_fixed in h'. exact h'.
Qed.

Local Notation D := Σ0.(declarations).
Local Notation o := #|mvp_originals D kn target md|.
Local Abbreviation mvp_params_wf_src := (NestedMvpCtorTyping.mvp_params_wf_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_src_oki_sound := (NestedMvpCtorTyping.mvp_src_oki_sound (cf:=cf) Σ0 kn md) (only parsing).
Local Abbreviation mvp_concl_typed := (NestedMvpCtorTyping.mvp_concl_typed (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_app_eq_len_r := (NestedMvpCtorTyping.mvp_app_eq_len_r kn target) (only parsing).
Local Abbreviation mvp_cindices_rename := (NestedMvpCtorTyping.mvp_cindices_rename (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI) (only parsing).
Local Abbreviation mvp_args_rename := (NestedMvpCtorTyping.mvp_args_rename (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 hud fkn ftg ne onI hsrc) (only parsing).
Local Abbreviation mvp_leading_fields := (NestedMvpCtorTyping.mvp_leading_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_orig_sorts_lead := (NestedMvpCtorTyping.mvp_orig_sorts_lead (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_orig_sort_relevance := (NestedMvpCtorTyping.mvp_orig_sort_relevance (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_assumption_swap := (NestedMvpCtorTyping.mvp_assumption_swap kn target) (only parsing).
Local Abbreviation mvp_original_fields_swap := (NestedMvpCtorTyping.mvp_original_fields_swap (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc) (only parsing).
Local Abbreviation mvp_leading_fields_app := (NestedMvpCtorTyping.mvp_leading_fields_app (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_fields_fields_length := (NestedMvpCtorTyping.mvp_fields_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_original_fields_length := (NestedMvpCtorTyping.mvp_original_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_original_fields_prefix := (NestedMvpCtorTyping.mvp_original_fields_prefix (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc) (only parsing).
Local Abbreviation mvp_lead_wf_src := (NestedMvpCtorTyping.mvp_lead_wf_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_prefix_eq := (NestedMvpCtorTyping.mvp_prefix_eq kn target) (only parsing).
Local Abbreviation mvp_prefix_firstn := (NestedMvpCtorTyping.mvp_prefix_firstn kn target) (only parsing).
Local Abbreviation mvp_prefix_cons := (NestedMvpCtorTyping.mvp_prefix_cons kn target) (only parsing).
Local Abbreviation mvp_fix_inv := (NestedMvpCtorTyping.mvp_fix_inv (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_fix_inv_cons := (NestedMvpCtorTyping.mvp_fix_inv_cons (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_late_cv_sound0 := (NestedMvpCtorTyping.mvp_late_cv_sound0 (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_late_cv_sound := (NestedMvpCtorTyping.mvp_late_cv_sound (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_late_cvb_sound := (NestedMvpCtorTyping.mvp_late_cvb_sound (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).

Lemma mvp_fields_typed (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σs (md.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> g <= #|Ξ1| ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = None ->
     mvp_late_fieldb_d mvp_dx (mvp_late_cve mvp_ex D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) g #|Ξ1| d)
  (hkey : forall Ξ1 d Ξ2 ind k, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> In k (mvp_keys D kn target md))
  (hsort : mvp_occ_sorts_okb D kn target md g 0 A)
  (hocc : forall Ξ1 d Ξ2 ind k Ξc, A = Ξ1 ++ d :: Ξ2 ->
     mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) -> #|Ξc| = #|Ξ1| ->
     wf_local Σt (md.(ind_params) ,,, Ξc) ->
     (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))) -> mvp_fix_inv g Ξ1 Ξc ->
     Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
       tSort (mvp_orig_sort D kn target md g #|Ξ1| d))
  (hres : forall Ξ, #|Ξ| = #|A| -> wf_local Σt (md.(ind_params) ,,, Ξ) ->
     (#|A| <= g -> Ξ = nested_map_context sw (List.rev A)) ->
     (∑ Ξr, Ξ = Ξr ++ nested_map_context sw (List.rev (firstn g A))) ->
     nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξ) (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  (∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g Ξ1))) -> mvp_fix_inv g Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, Ξc)
    (mvp_fields (mvp_original_field D kn target md g) #|Ξ1| (mvp_orig_sorts D kn target md g #|Ξ1| T) res).
Proof.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv hfx;
    cbn [mvp_fields mvp_orig_sorts mvp_set_sort decl_name decl_type decl_sort].
  - rewrite app_nil_r in eA. subst A. apply hres; [exact hl|exact hw|intros hle; exact (mvp_prefix_eq _ _ _ hl hle hinv)|exact hinv].
  - have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rewrite eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rewrite eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    destruct (mvp_occurrence D kn target md g #|Ξ1| d.(decl_type)) as [[ind k]|] eqn:ho.
    + have [_ hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
      have hpre : ∑ Ξr, Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A))
        by rewrite eA mvp_prefix_firstn //.
      have hty' := hocc Ξ1 d T ind k Ξc eA ho hl hw hpre hfx.
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ (mvp_orig_sort_relevance g #|Ξ1| d) hT' hty'.
      econstructor.
      * exact hlt.
      * rewrite el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- exact (mvp_prefix_cons _ _ _ _ _ hle hinv).
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros hn. rewrite hn in ho. discriminate.
    + have ef : mvp_original_field D kn target md g #|Ξ1| d.(decl_type) =
        mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))
        by rewrite /mvp_original_field ho.
      have eft : nested_field_target target uabs o
        (mvp_view_of_term target (mvp_instance md) (nested_map_names (mvp_rename kn target) d.(decl_type))) = rn d.(decl_type).
      { change (abstract_ind_instance mt) with (mvp_instance md). rewrite mvp_view_of_term_target.
        exact (mvp_field_rename _ _ _ hty). }
      have hlt : lift_typing typing Σt (md.(ind_params) ,,, Ξc) (j_vass_s d.(decl_name) (rn d.(decl_type)) d.(decl_sort)).
      { destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; cycle 1.
        - (* leading field: transported from the source [on_cargs] *)
          have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
          have h := mvp_lift_typing_swap _ _ hT'. rewrite mvp_params_app -eΞ in h.
          cbn [judgment_map option_map j_term j_typ j_univ j_rel] in h. exact h.
        - have efA : firstn g A = firstn g Ξ1 by rewrite eA mvp_prefix_firstn.
          have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g Ξ1)).
          { have hwl := typing_wf_local hty. rewrite -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
            rewrite /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
          have huq : forall q, lift0 q (mvp_lower q d.(decl_type)) = d.(decl_type) -> wf_universes Σs (mvp_lower q d.(decl_type)).
          { intros q el'. have h := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
            rewrite -el' wf_universes_lift in h. exact (h _ _). }
          (* the field is the lift of a type typed in the parameters alone
             (left) or in the leading prefix (right), by the literal late
             check or, behind [mvp_dx], by the conversion-aware one *)
          have hcase : (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) |- mvp_lower #|Ξ1| d.(decl_type) : tSort d.(decl_sort)) +
                       (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) = d.(decl_type) ×
                         Σs ;;; md.(ind_params) ,,, List.rev (firstn g Ξ1) |- mvp_lower (#|Ξ1| - g) d.(decl_type) : tSort d.(decl_sort)).
          { move: (hlate Ξ1 d T eA hge ho). rewrite /mvp_late_fieldb_d efA.
            destruct (mvp_late_fieldb true D kn md (md.(ind_params) ,,, List.rev (firstn g Ξ1)) g #|Ξ1| d) eqn:hold.
            - intros _. move: hold. rewrite /mvp_late_fieldb.
              destruct (mvp_late_field0b true D kn md #|Ξ1| d) eqn:hlf0; cbn [orb]; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. left. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc mvp_params_wf_src (huq _ el')).
              + destruct (andb_prop _ _ hlf) as [el' hc]. apply eqb_eq in el'. right. split; [exact el'|].
                exact (mvp_check_app_sound _ _ Σs (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) (hup := hup)
                  _ _ _ hc hwΓ0 (huq _ el')).
            - destruct mvp_dx; [|discriminate].
              destruct (mvp_late_field0_cvb (mvp_late_cve mvp_ex D kn md) D kn md #|Ξ1| d) eqn:hlf0; intros hlf; [clear hlf; rename hlf0 into hlf|clear hlf0].
              + move: hlf. rewrite /mvp_late_field0_cvb. cbv zeta.
                destruct (lift0 #|Ξ1| (mvp_lower #|Ξ1| d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. left. split; [exact el'|].
                exact (mvp_late_cvb_sound _ _ _ hc mvp_params_wf_src (huq _ el')).
              + move: hlf. rewrite /mvp_late_field1_cvb. cbv zeta.
                destruct (lift0 (#|Ξ1| - g) (mvp_lower (#|Ξ1| - g) d.(decl_type)) == d.(decl_type)) eqn:el'; [|discriminate].
                apply eqb_eq in el'. intros hc. right. split; [exact el'|].
                exact (mvp_late_cvb_sound _ _ _ hc hwΓ0 (huq _ el')). }
          destruct hcase as [[el' hs]|[el' hs]].
          + (* late field: inferred in the parameters alone, then weakened *)
            set T' := mvp_lower #|Ξ1| d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rewrite /nested_map_context mvp_params_fixed in h5. cbn in h5.
            have h6 := weakening Σt md.(ind_params) Ξc _ _ wfΣt hw h5. cbn in h6.
            rewrite -el' nested_map_names_lift -hl.
            eapply lift_typing_retype; [exact hT'|]. apply h6. all: try exact _. all: try exact wfΣt.
          + (* G7a late field: inferred in the leading prefix, then weakened
               by the fields after the first genuine occurrence *)
            set T' := mvp_lower (#|Ξ1| - g) d.(decl_type) in el' hs.
            have h5 := mvp_typing_swap _ _ _ hs. rewrite mvp_params_app in h5.
            destruct hinv as [Ξr eΞ].
            have hlr : #|Ξr| = #|Ξ1| - g.
            { move: hl. rewrite eΞ length_app /nested_map_context /map_context length_map List.length_rev
                List.length_firstn. lia. }
            have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw (List.rev (firstn g Ξ1)) ,,, Ξr)
              by move: hw; rewrite eΞ /app_context app_assoc.
            have h6 := weakening Σt _ Ξr _ _ wfΣt hw1 h5.
            rewrite -el' nested_map_names_lift -hlr eΞ.
            eapply lift_typing_retype; [exact hT'|]. rewrite /app_context -app_assoc. exact (h6 _). }
      have es : mvp_orig_sort D kn target md g #|Ξ1| d = d.(decl_sort) by rewrite /mvp_orig_sort ho.
      rewrite ef es. econstructor.
      * rewrite eft. exact hlt.
      * rewrite eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rewrite length_app /=. lia.
        -- apply localenv_cons_abs; [exact hw|exact hlt].
        -- destruct (le_lt_dec g #|Ξ1|) as [hge|hgt]; [exact (mvp_prefix_cons _ _ _ _ _ hge hinv)|].
           exists []. have eΞ := mvp_prefix_eq Ξc Ξ1 g hl ltac:(lia) hinv.
           have ef1 : firstn g (Ξ1 ++ [d]) = Ξ1 ++ [d] by apply List.firstn_all2; rewrite length_app /=; lia.
           rewrite ef1 eΞ List.rev_app_distr /nested_map_context /map_context /=. f_equal.
           destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity].
        -- apply mvp_fix_inv_cons; [exact hfx|]. intros _. symmetry. exact (mvp_field_rename _ _ _ hty).
Qed.
Local Abbreviation mvp_type_ind_src := (NestedMvpCtorTyping.mvp_type_ind_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation mvp_type_iind_src := (NestedMvpCtorTyping.mvp_type_iind_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation ctx_inst_weaken_typing := (NestedMvpCtorTyping.ctx_inst_weaken_typing (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) kn target) (only parsing).
Local Abbreviation wf_local_decl_universes := (NestedMvpCtorTyping.wf_local_decl_universes (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc)) (only parsing).
Local Abbreviation rev_lift_context_mapi := (NestedMvpCtorTyping.rev_lift_context_mapi kn target) (only parsing).
Local Abbreviation mvp_key_levels := (NestedMvpCtorTyping.mvp_key_levels (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_key_hue := (NestedMvpCtorTyping.mvp_key_hue (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_reach_typed := (NestedMvpCtorTyping.mvp_reach_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn md) (only parsing).
Local Abbreviation mvp_key_consistent := (NestedMvpCtorTyping.mvp_key_consistent (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 onI hsrc) (only parsing).
Local Abbreviation mvp_xo_ctx_fixed := (NestedMvpCtorTyping.mvp_xo_ctx_fixed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation mvp_xo_sound := (NestedMvpCtorTyping.mvp_xo_sound (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps) (only parsing).
Local Abbreviation ctx_inst_weaken_ctx := (NestedMvpCtorTyping.ctx_inst_weaken_ctx (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_nct_wf := (NestedMvpCtorTyping.copy_nct_wf (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_ico := (NestedMvpCtorTyping.mvp_ico) (only parsing).
Local Abbreviation mvp_copy_field_g := (NestedMvpCtorTyping.mvp_copy_field_g (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gb := (NestedMvpCtorTyping.mvp_copy_field_gb (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_constructor_g := (NestedMvpCtorTyping.mvp_copy_constructor_g (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gt := (NestedMvpCtorTyping.mvp_copy_field_gt (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gbt := (NestedMvpCtorTyping.mvp_copy_field_gbt (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gft := (NestedMvpCtorTyping.mvp_copy_field_gft target md) (only parsing).
Local Abbreviation mvp_copy_field_gbft := (NestedMvpCtorTyping.mvp_copy_field_gbft target md) (only parsing).
Local Abbreviation mvp_copy_field_gbft_beta := (NestedMvpCtorTyping.mvp_copy_field_gbft_beta (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_constructor_gt := (NestedMvpCtorTyping.mvp_copy_constructor_gt (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gt_syn := (NestedMvpCtorTyping.mvp_copy_field_gt_syn (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_field_gbt_syn := (NestedMvpCtorTyping.mvp_copy_field_gbt_syn (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_constructor_gt_syn := (NestedMvpCtorTyping.mvp_copy_constructor_gt_syn (hxf:=hxf) target md) (only parsing).
Local Abbreviation mvp_copy_sorts_sh_length := (NestedMvpCtorTyping.mvp_copy_sorts_sh_length (hxf:=hxf) target) (only parsing).
Local Abbreviation mvp_copy_field_g_old := (NestedMvpCtorTyping.mvp_copy_field_g_old (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_copy_constructor_g_old := (NestedMvpCtorTyping.mvp_copy_constructor_g_old (hxf:=hxf) Σ0 kn target md) (only parsing).

Section Copy.
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (hargs : mvp_args_capb_mt ue D target md mt0 kc k cmd = true)
  (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices))).
(** Run 119 (D118-2, first half): the β alternatives of the key are read in
    a reference block [mtb] whose bodies agree with [mt] in sort and
    indices ([hmtb]), as [mt0] for the key arguments: [mvp_compile] for
    the present statements ([mvp_mt_old_body]; [mvp_beta_alt_mt] is then
    [mvp_beta_alt] by conversion, [mvp_beta_alt_mt_eq]). *)
(** Run 65 (decision F, option (i)): the key arguments are read in a block
    [mt0] whose bodies agree with [mt] in sort and indices ([hmt0]):
    [mvp_compile] for the old keys ([mvp_mt_old_body]; [hargs] is then
    [mvp_args_capb] by conversion, [mvp_args_capb_mt_eq]), the born block
    for the born ones. *)
Let C := k.1.1.
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation Σc := (arities_env (Σ0, cmd.(ind_universes)) C cmd) (only parsing).

(** G6b (S1), layer (c): the capture telescope of the key.  The copies of a
    capturing key live in [params ,,, Γc]: the key arguments are typed there
    ([copy_arg_src]) and the copy fields follow.  For a capture-free key
    [Γc = []]. *)
Local Notation caps := kc (only parsing).
Local Abbreviation Γc := (nested_binders_context caps) (only parsing).
Local Abbreviation copy_caps_ok := (NestedMvpCtorTyping.copy_caps_ok (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd kc mt0 hargs) (only parsing).

(** Run 127 (D126-1 (c)): from here to [End CopyA] the chain no longer reads
    the argument check [hargs]; it uses only the two facts it was used for,
    as section hypotheses: the capture telescope [hcapsA] and (declared
    below [copy_subslet_tgt_args]) the parameter substitution [hsubA].  The
    lemmas that depend on them carry the suffix [_ag]; after [End CopyA] the
    old names are restated as the instances at [hargs] ([copy_caps_ok],
    [copy_subslet_tgt_args]), with the same statements and implicit
    arguments (checked by a diff of [About] on every name of the module). *)
Section CopyA.
Context (hcapsA : mvp_cap_tel_wb ue D mvp_wx caps = true).
Local Abbreviation copy_caps_ok_ag := (NestedMvpCtorTyping.copy_caps_ok_ag (orc:=orc) (hxf:=hxf) Σ0 ue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_len := (NestedMvpCtorTyping.copy_caps_len kc) (only parsing).
Local Abbreviation copy_cap_typed_ag := (NestedMvpCtorTyping.copy_cap_typed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_wf_gen_ag := (NestedMvpCtorTyping.copy_caps_wf_gen_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_fixed_ag := (NestedMvpCtorTyping.copy_caps_fixed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_declared := (NestedMvpCtorTyping.copy_declared Σ0 k cmd hcm) (only parsing).
Local Abbreviation copy_icontainer_g := (NestedMvpCtorTyping.copy_icontainer_g k cmd hico) (only parsing).
Local Abbreviation copy_onI := (NestedMvpCtorTyping.copy_onI (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_params_closed := (NestedMvpCtorTyping.copy_params_closed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_inst_typing := (NestedMvpCtorTyping.copy_inst_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_swap_target := (NestedMvpCtorTyping.copy_swap_target kn target) (only parsing).
Local Abbreviation copy_params_src := (NestedMvpCtorTyping.copy_params_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_closed_src := (NestedMvpCtorTyping.copy_closed_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_caps_wf_src_ag := (NestedMvpCtorTyping.copy_caps_wf_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_src_ag := (NestedMvpCtorTyping.copy_caps_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_params_caps_wf0_ag := (NestedMvpCtorTyping.copy_params_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_closed_0 := (NestedMvpCtorTyping.copy_closed_0 (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_iind_src := (NestedMvpCtorTyping.copy_iind_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hpa ue hue) (only parsing).
Local Abbreviation copy_iind_src_w := (NestedMvpCtorTyping.copy_iind_src_w (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue) (only parsing).
Local Abbreviation copy_clam_src_ag := (NestedMvpCtorTyping.copy_clam_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue k kc hcapsA) (only parsing).
Local Abbreviation mvp_lam_tele := (NestedMvpCtorTyping.mvp_lam_tele) (only parsing).
Local Abbreviation copy_map_context_app := (NestedMvpCtorTyping.copy_map_context_app kn target) (only parsing).
Local Abbreviation copy_tele_eqb_sort := (NestedMvpCtorTyping.copy_tele_eqb_sort) (only parsing).
Local Abbreviation copy_tele_eq := (NestedMvpCtorTyping.copy_tele_eq (cf:=cf) Σ0 kn md) (only parsing).
Local Abbreviation copy_tele_ok := (NestedMvpCtorTyping.copy_tele_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn ftg onI ue hue) (only parsing).
Local Abbreviation copy_dom_ok := (NestedMvpCtorTyping.copy_dom_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue) (only parsing).
Local Abbreviation copy_clamn_sort_inv := (NestedMvpCtorTyping.copy_clamn_sort_inv (orc:=orc) Σ0 target md ue kc) (only parsing).
Local Abbreviation copy_clamn_src := (NestedMvpCtorTyping.copy_clamn_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_lam_body_nolam_inj := (NestedMvpCtorTyping.mvp_lam_body_nolam_inj) (only parsing).
Local Abbreviation mvp_strip_ind_nolam := (NestedMvpCtorTyping.mvp_strip_ind_nolam) (only parsing).
Local Abbreviation mvp_strip_up_lift := (NestedMvpCtorTyping.mvp_strip_up_lift) (only parsing).
Local Abbreviation copy_closed_tele_lift := (NestedMvpCtorTyping.copy_closed_tele_lift (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_beta_args_all := (NestedMvpCtorTyping.copy_beta_args_all (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_existsb_sig := (NestedMvpCtorTyping.copy_existsb_sig) (only parsing).
Local Abbreviation copy_dom_rel := (NestedMvpCtorTyping.copy_dom_rel (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_dom_rel_cons := (NestedMvpCtorTyping.copy_dom_rel_cons (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_strip_typed := (NestedMvpCtorTyping.up_strip_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_raise_typed := (NestedMvpCtorTyping.up_raise_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_fdoms_inv := (NestedMvpCtorTyping.copy_beta_fdoms_inv (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa ue hue kc mtb hmtb) (only parsing).
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp Σ0 ue) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp (orc:=orc) Σ0 ue) (only parsing).
Local Abbreviation mvp_type_ind_mt0 := (NestedMvpCtorTyping.mvp_type_ind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa mt0 hmt0) (only parsing).
Local Abbreviation mvp_type_iind_mt0 := (NestedMvpCtorTyping.mvp_type_iind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa mt0 hmt0) (only parsing).
Local Abbreviation copy_args_all := (NestedMvpCtorTyping.copy_args_all (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd hico kc mt0) (only parsing).
Local Abbreviation copy_params_inst_wf := (NestedMvpCtorTyping.copy_params_inst_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_params_inst_fixed := (NestedMvpCtorTyping.copy_params_inst_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_map_context_fixed_in := (NestedMvpCtorTyping.copy_map_context_fixed_in) (only parsing).
Local Abbreviation copy_param_in := (NestedMvpCtorTyping.copy_param_in k cmd) (only parsing).
Local Abbreviation copy_param_fixed := (NestedMvpCtorTyping.copy_param_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_wf_local_sort := (NestedMvpCtorTyping.copy_wf_local_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_wf_local_prod_sort := (NestedMvpCtorTyping.copy_wf_local_prod_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_param_sort_wf := (NestedMvpCtorTyping.copy_param_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ptype_ok := (NestedMvpCtorTyping.copy_ptype_ok (cf:=cf) Σ0 kn target md) (only parsing).
Local Abbreviation copy_ptype_ok_in := (NestedMvpCtorTyping.copy_ptype_ok_in (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps (hup:=hup) ue hue) (only parsing).
Local Abbreviation copy_dtype_ok_of_typing := (NestedMvpCtorTyping.copy_dtype_ok_of_typing (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_dtype_ok := (NestedMvpCtorTyping.copy_dtype_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue) (only parsing).

(** The second fact, declared after [copy_subslet_tgt_args]: some earlier
    proofs revert every section hypothesis depending on a destructed
    variable, so an earlier declaration would be captured by them. *)
Context (hsubA : mvp_agbox (wf Σt.1 -> subslet Σt (md.(ind_params) ,,, Γc) (List.rev k.2) cmd.(ind_params)@[ui])).
Local Abbreviation copy_subslet_tgt_ag := (NestedMvpCtorTyping.copy_subslet_tgt_ag (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps k cmd kc hsubA) (only parsing).

Section CopyT.
Context {cso : sort -> nested_binder -> bool} {csl : nat -> context -> context}
  {hcsl0 : forall q, csl q [] = []}
  {hcslS : forall q d T, csl q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_t cso target C cmd k kc q d) d :: csl (S q) T}.
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length (hxf:=hxf) target k cmd kc (cso:=cso) (csl:=csl) (hcsl0:=hcsl0) (hcslS:=hcslS)) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd kc hcapsA (cso:=cso)) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue kc hcapsA) (only parsing).

(** G1 x G2: a container typing in the container's own universe context
    ([Σu]), read at the key instance. Late container fields are checked
    there by [mvp_check] (their raw types may mention the container's
    abstract universe variables) and then instantiated. *)
Let Σu : global_env_ext := (Σ0, cmd.(ind_universes)).

(** Run 117 (T3 / D116-3): the conversion oracle of the index test
    [mvp_copy_ix_wb] is a variable of the rest of this section, with its
    soundness in every extension of [Σ0] ([mvp_cvx_sound]).  Both are
    implicit: a caller that passes the test with [mvp_copy_cv D] gets the
    former statement, the instance being found by the hint
    [mvp_cvx_sound_copy_cv]. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.

(** Run 118 (D117-2), run 119 (D118-4): the instance check of the lead
    check ([mvp_copy_lead_gb], [mvp_lead_instb_g], [mvp_lead_fieldb_g]) is
    a variable [lic] of the rest of this section as well: sound in every
    extension of [Σ0] ([hlic]) and at least as strong as the check
    [mvp_lead_cvic (mvp_copy_cvy D) D] of the gate ([hlic_of]; the β-lead
    tests of the key are stated with that one).  All three are implicit: a
    caller that passes the lead check with [mvp_lead_cvic cvl D] for a
    sound oracle [cvl] above [mvp_copy_cvy D] gets the statement of run
    118, the instances being found by the hints ([mvp_lic_sound_cvic],
    [mvp_lic_le_cvic]). *)
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
(** Run 119 (D118-6): so is the late-field check, a sort check [lsc]
    ([hlsc], [hlsc_of]); the strict check of the gate is [mvp_lsc0 D]. *)
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons kc hcapsA (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev kc) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI ue hue k cmd hcm hcons kc mt0 hcapsA (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc hcapsA) (only parsing).


(** G5 stage 2: the universes of the declaration types of a well-formed context. *)

(** G5 stage 2: index arguments of an original occurrence checked by
    [mvp_orig_instb] (in the source arities environment, in
    [params ,,, Γ0] after lowering the [Ξr] later fields) instantiate the
    container's index telescope under [ui] in the target, after
    [Ξr ++ Γ0] renamed. *)
Lemma orig_index_inst (wfΣt : wf Σt.1) (Γ0 Ξr : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  forallb (mvp_lower_okb #|Ξr|) idx ->
  mvp_inst_check_cvi (mvp_ext_lookup D kn md) mvp_poly_inst (mvp_late_cv3 D kn md) (md.(ind_params) ,,, Γ0)
    (map (mvp_lower #|Ξr|) idx) (List.rev (mvp_key_indices k bc)) ->
  wf_local Σs (md.(ind_params) ,,, Γ0) ->
  forallb (wf_universes Σs) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) (map rn idx) (List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hlow hck hwl hu hw.
  destruct (copy_ix_facts _ _ hb hc) as (ha0 & hcl' & _ & hwi & _).
  have ha : forall d, In d (List.rev (mvp_key_indices k bc)) -> d.(decl_body) = None
    by exact (mvp_key_indices_assumptions k bc ha0).
  have hlow' : forall t, In t idx -> lift0 #|Ξr| (mvp_lower #|Ξr| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σs) (map (mvp_lower #|Ξr|) idx).
  { rewrite forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rewrite -{1}(hlow' t ht) wf_universes_lift //. }
  have hwis : wf_local Σs (mvp_key_indices k bc)
    by exact (weakening_env_wf_local Σ _ hwi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)).
  have huΔ : forallb (fun d => wf_universes Σs d.(decl_type)) (List.rev (mvp_key_indices k bc))
    by rewrite forallb_rev; exact (wf_local_decl_universes Σs mvp_wf_source _ hwis).
  pose proof (mvp_inst_check_cvi_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    (mvp_cv_or_sound _ _ _ mvp_late_cv_sound (mvp_cv_d11_sound (mvp_ext_lookup D kn md) mvp_poly_inst _ mvp_wf_source (fun k0 => mvp_ext_lookup_spec Σ kn md k0) (mvp_poly_inst_sound _) (hup := hup) D))
    _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ (nested_map_context sw (md.(ind_params) ,,, Γ0)) _ _
      (fun t T h => mvp_lift_typing_swap _ _ h) ci.
  have hfix : map_context rn (mvp_key_indices k bc) = mvp_key_indices k bc
    by exact (env_prop_wf_local fixed_env_prop Σ wfΣ0 _ hwi sw mvp_swap_fixes).
  rewrite mvp_params_app in ci1.
  change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)) in ci1.
  rewrite map_rev in ci1. change (map (map_decl rn) (mvp_key_indices k bc)) with (map_context rn (mvp_key_indices k bc)) in ci1. rewrite hfix in ci1.
  have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw Γ0 ,,, Ξr)
    by move: hw; rewrite /app_context app_assoc.
  have ci2 := ctx_inst_weaken_ctx _ Ξr _ _ wfΣt hw1 ha ci1.
  rewrite {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξr|) (map rn (map (mvp_lower #|Ξr|) idx)) = map rn idx.
  { rewrite !map_map. apply map_ext_in. intros t ht. rewrite -nested_map_names_lift (hlow' t ht). reflexivity. }
  rewrite e in ci2.
  rewrite -[map rn idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  split; [rewrite !mapi_length //|].
  intros i d d' hd hd'. rewrite nth_error_mapi hd' in hd. cbn in hd. injection hd as <-.
  have hb0 := ha d' (nth_error_In _ _ hd').
  have hce := closedn_ctx_rev_nth _ _ _ hcl' hd'. rewrite /test_decl hb0 /= in hce.
  destruct d' as [na bd T s']; cbn in hb0 |- *. subst bd. split; [reflexivity|split; [reflexivity|]].
  rewrite lift_closed //.
Qed.

(** Run 61: the copies of the key sit at [base] in the generic block, at
    the sort and indices of the copy body (captures [caps]); their fixed
    fields are viewed through [vc], which keeps the target. *)
Context (base : nat) (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v)
  (hcpb : forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc ->
     ∑ bt, (nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (base + b0)) = Some bt) ×
       (bt.(ind_sort) = mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]) ×
       (bt.(ind_indices) = nested_binders_context (caps ++ mvp_copy_indices k bc))).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0 hcapsA (cso:=cso) (cvx:=cvx) (hcvx:=hcvx) base hcpb) (only parsing).

(** G5 stage 2: the target field of a genuine original occurrence of [k] is
    typed at its source sort. *)
(** Run 124 (L2e): [orig_occ_typed_g_t_ag] without the syntactic sort equation;
    the occurrence is typed at the lifted sort of the copy body.  *)
Lemma orig_occ_typed_g_tb_ag (eb : base = mvp_base D kn target md k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> wf_sort Σ bc.(ind_sort)@[ui] ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cv3 D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]).
Proof.
  intros hfx hcap hceq eA hty ho hbc hwb hc hinst hl eΞ hw.
  have [hio hle] := mvp_occurrence_some _ _ _ _ _ _ _ ho.
  destruct (hcpb _ _ hbc) as [bt [hbt [ebs ebi]]].
  set (j := #|ind_bodies md| + (base + inductive_ind ind)) in hbt.
  have hlr : #|Ξr| = #|Ξ1| - g.
  { move: hl. rewrite eΞ length_app /nested_map_context /map_context length_map List.length_rev List.length_firstn eA length_app /=. lia. }
  have ef : firstn g A = firstn g Ξ1 by rewrite eA mvp_prefix_firstn.
  have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g A)).
  { have hwl := typing_wf_local hty. rewrite ef. rewrite -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
    rewrite /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
  destruct d as [na bd ty sd]; cbn in hty, ho, hinst, hcap, hceq |- *.
  pose proof ho as ho0.
  destruct ty as [| | | | | | | | | | ind' u args| | | | | | |];
    try (exfalso; destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho) as (args' & e & _); discriminate).
  have [ei [eu em]] : ind' = ind /\ u = k.1.2 /\ ind.(inductive_mind) = k.1.1.
  { destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho) as (args' & e & em & _). injection e as e1 e2 e3. now subst. }
  subst ind' u.
  have hlk : lookup_global D (inductive_mind ind) = Some (InductiveDecl cmd).
  { move: hcm. rewrite /mvp_container -em. destruct (lookup_global D (inductive_mind ind)) as [[c0|cc]|] => //. now intros [= ->]. }
  have enp : mvp_ind_npars D ind args = cmd.(ind_npars) by rewrite /mvp_ind_npars hlk.
  move: hinst. rewrite /mvp_orig_inst_cvb hlk hbc (copy_occ_index_tele _ _ hbc hc) => /andP [hlow hck].
  set cs := mvp_occ_captures D #|Ξ1| (tInd ind k.1.2 args) in hcap, hceq.
  have hu : forallb (wf_universes Σs) (skipn cmd.(ind_npars) args).
  { have := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
    rewrite -{1}(firstn_skipn cmd.(ind_npars) args) /wf_universes /= forallb_app => h0.
    specialize (h0 _ _). move: (proj2 (andb_prop _ _ h0)) => h1. exact (proj2 (andb_prop _ _ h1)). }
  have e2 : map (nested_map_names (mvp_rename kn target)) args = map rn args.
  { have e := mvp_field_rename _ _ _ hty. cbn in e. injection e; auto. }
  have eft : nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| (tInd ind k.1.2 args)) =
    tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++
      (map tRel (List.rev cs) ++ map rn (skipn cmd.(ind_npars) args))).
  { rewrite /mvp_original_field ho0 /mvp_occ_indices enp map_skipn e2 -map_skipn.
    cbn. rewrite hl /j eb /mvp_originals length_map. reflexivity. }
  rewrite eft -ebs. apply (mvp_type_iind Ξc j _ _ hbt); [rewrite ebs; apply copy_key_sort_wf_g_t_ag; exact hwb|exact hw|].
  rewrite ebi.
  match goal with |- ctx_inst _ _ _ ?D =>
    replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)) end;
    [|rewrite (copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξc| hbc hc); reflexivity].
  apply ctx_inst_closed_prefix.
  - exact copy_caps_closedb_ag.
  - intros s0 k0. apply closed_tele_subst_k. exact (fst (copy_indices_facts _ _ hbc hc)).
  - (* the captured variables, at the types of the capture telescope *)
    refine (mvp_binders_types_All2 _ _ _ _ (fun a nb nb' e h => _) hceq _); [cbv beta in h |- *; rewrite -e; exact h|].
    rewrite /mvp_cap_binders. apply All2_map_mapi. intros p i hp. cbv beta.
    have hin : In i cs. { apply in_rev. exact (nth_error_In _ _ hp). }
    have hlt : i < #|Ξ1| := proj1 (hcap i hin).
    destruct (nth_error Ξ1 (#|Ξ1| - S i)) as [e|] eqn:he; cycle 1.
    { exfalso. destruct (hcap i hin) as (_ & e & he' & _). rewrite he in he'. discriminate. }
    have [hoe hcl] : mvp_occurrence D kn target md g (#|Ξ1| - S i) e.(decl_type) = None /\ closedn 0 e.(decl_type).
    { destruct (hcap i hin) as (_ & e' & he' & hoe & hcl). rewrite he in he'. injection he' as <-. now split. }
    have hA : nth_error A (#|Ξ1| - 1 - i) = Some e.
    { rewrite eA nth_error_app1; [lia|]. have -> : #|Ξ1| - 1 - i = #|Ξ1| - S i by lia. exact he. }
    rewrite hA. cbn [nb_type].
    have hf := hfx _ _ he hoe. have ei : #|Ξ1| - S (#|Ξ1| - S i) = i by lia. rewrite ei in hf.
    destruct (nth_error Ξc i) as [dd|] eqn:hdd; [|discriminate]. cbn in hf. injection hf as hf.
    have hr : nth_error (md.(ind_params) ,,, Ξc) i = Some dd by rewrite /app_context nth_error_app1 //; lia.
    have ht := type_Rel Σt _ i dd hw hr. rewrite hf in ht.
    have e1 : forall n, lift0 n (nested_map_names (mvp_rename kn target) e.(decl_type)) =
      nested_map_names (mvp_rename kn target) e.(decl_type).
    { intros n. rewrite -nested_map_names_lift lift_closed //. }
    rewrite e1 in ht. rewrite /mvp_lower subst_closedn; [exact hcl|]. rewrite e1. exact ht.
  - rewrite -hlr in hlow hck. rewrite eΞ in hw |- *.
    refine (ctx_inst_impl _ _ _ _ _ (orig_index_inst wfΣt _ Ξr _ _ bc hbc hc hlow hck hwΓ0 hu hw) (fun t T h => unlift_TermTyp h)).
Qed.

Lemma orig_occ_typed_g_t_ag (eb : base = mvp_base D kn target md k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence D kn target md g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence D kn target md g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cv3 D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field D kn target md g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd d.(decl_sort)).
Proof.
  intros hfx hcap hceq eA hty ho hbc hs hc hinst hl eΞ hw. rewrite -hs.
  refine (orig_occ_typed_g_tb_ag eb wfΣt A g Ξ1 d Ξ2 ind bc Ξc Ξr hfx hcap hceq eA hty ho hbc _ hc hinst hl eΞ hw).
  rewrite hs. exact (mvp_wf_sort_source _ _ _ hty).
Qed.
Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed k cmd) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape k cmd) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g k cmd hico) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf) target k) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta target k) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).

(** ** Run 125 (D124-1, L2b): the fields over an abstract fixed arm
    Section CopyF abstracts the target [fxt] and the sort [fxs] of a fixed
    field (not born, without occurrence of the container): the field list is
    [mvp_copy_field_gbft cso fxt], the sorts [csf] follow
    [mvp_copy_sort_sh_ft cso fxs], and the typing of a fixed field is the
    hypothesis [copy_fix_ok] (typed at its sort, relevance, the leading
    fields unchanged, and the new variable at the recorded domain).  The
    old lemmas [copy_fields_typed_gbl_t_ag] and [copy_ncc_typed_genlx_t_ag] are the
    instances [fxt := mvp_beta_or_b target mvp_ssw],
    [fxs := mvp_fix_sort_beta target], with [copy_fix_ok_beta_ag] (the old
    fixed-arm proof) discharging [copy_fix_ok]. *)
Section CopyF.
Context {fxt : term -> term} {fxs : term -> sort -> sort} {csf : nat -> context -> context}
  {hcf0 : forall q, csf q [] = []}
  {hcfS : forall q d T, csf q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc q d) d :: csf (S q) T}.
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f k (fxt:=fxt)) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc (cso:=cso) (fxt:=fxt) (fxs:=fxs)) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps k cmd kc (cso:=cso) base vc (fxt:=fxt) (fxs:=fxs)) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps kc (fxt:=fxt) (fxs:=fxs)) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc (fxt:=fxt) (fxs:=fxs)) (only parsing).

End CopyF.
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f k) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps k cmd kc (cso:=cso) base vc) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps kc) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0 (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0 base) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl target k) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) (csl:=csl) (hcsl0:=hcsl0) (hcslS:=hcslS) base vc hvc) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass k) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) (csl:=csl) (hcsl0:=hcsl0) (hcslS:=hcslS) base vc) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd (orc:=orc) (hxf:=hxf) Σ0 target k cmd (lic:=lic) (hlic_of:=hlic_of)) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd kc mtb (lic:=lic) (hlic_of:=hlic_of) (lsc:=lsc)) (only parsing).


(** Run 125 (L2d): the index obligation [copy_ncc_indices_gen_t_ag] for a
    parametric fixed arm ([fxt], [fxs], the sort list [csf] of
    [mvp_copy_sort_sh_ft]); the lead fields are those where the fixed arm
    is the identity ([hfx]). *)
Section CopyIdxF.
Context {fxt : term -> term} {fxs : term -> sort -> sort} {csf : nat -> context -> context}
  {hcf0 : forall q, csf q [] = []}
  {hcfS : forall q d T, csf q (d :: T) = mvp_set_sort (mvp_copy_sort_sh_ft cso fxs C cmd k kc q d) d :: csf (S q) T}.
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length k cmd kc (cso:=cso) (fxs:=fxs) (csf:=csf) (hcf0:=hcf0) (hcfS:=hcfS)) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) base vc (fxt:=fxt) (fxs:=fxs) (csf:=csf) (hcf0:=hcf0) (hcfS:=hcfS)) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) base vc hvc (fxt:=fxt) (fxs:=fxs) (csf:=csf) (hcf0:=hcf0) (hcfS:=hcfS)) (only parsing).
End CopyIdxF.
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) base vc) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 (cso:=cso) base vc hvc) (only parsing).

End CopyT.
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length (hxf:=hxf) target k cmd kc) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd kc hcapsA) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t k cmd kc) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons kc hcapsA) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev kc) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI ue hue k cmd hcm hcons kc mt0 hcapsA) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0 hcapsA) (only parsing).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed k cmd) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape k cmd) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g k cmd hico) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf) target k) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta target k) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f k) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps kc) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0 (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl target k) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass k) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd (orc:=orc) (hxf:=hxf) Σ0 target k cmd) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd kc mtb) (only parsing).
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length k cmd kc) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).

(** Run 124 (L2a): the lemmas of Section CopyT at the syntactic sort test
    [mvp_cap_sort_okb] and the syntactic field sorts [mvp_copy_sorts_sh];
    statements unchanged. *)
Let Σu : global_env_ext := (Σ0, cmd.(ind_universes)).
Local Notation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Context (base : nat) (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v)
  (hcpb : forall b0 bc, nth_error cmd.(ind_bodies) b0 = Some bc ->
     ∑ bt, (nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (base + b0)) = Some bt) ×
       (bt.(ind_sort) = mvp_cap_sort caps ui cmd bc.(ind_sort)@[ui]) ×
       (bt.(ind_indices) = nested_binders_context (caps ++ mvp_copy_indices k bc))).
Local Abbreviation copy_key_sort_wf_g_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd kc hcapsA) (only parsing).
Local Abbreviation copy_key_sort_rel := (NestedMvpCtorTyping.copy_key_sort_rel k cmd kc) (only parsing).
Local Abbreviation copy_ref_typed_g_ag := (NestedMvpCtorTyping.copy_ref_typed_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0 hcapsA (cvx:=cvx) (hcvx:=hcvx) base hcpb) (only parsing).
Local Abbreviation copy_born_ok := (NestedMvpCtorTyping.copy_born_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_fields_lead := (NestedMvpCtorTyping.copy_fields_lead (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 base vc hvc) (only parsing).
Local Abbreviation copy_fields_firstn_gb := (NestedMvpCtorTyping.copy_fields_firstn_gb (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0 base vc) (only parsing).



End CopyA.
Local Abbreviation copy_caps_ok_ag := (NestedMvpCtorTyping.copy_caps_ok_ag (orc:=orc) (hxf:=hxf) Σ0 ue kc) (only parsing).
Local Abbreviation copy_caps_len := (NestedMvpCtorTyping.copy_caps_len kc) (only parsing).
Local Abbreviation copy_cap_typed_ag := (NestedMvpCtorTyping.copy_cap_typed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc) (only parsing).
Local Abbreviation copy_caps_wf_gen_ag := (NestedMvpCtorTyping.copy_caps_wf_gen_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc) (only parsing).
Local Abbreviation copy_caps_fixed_ag := (NestedMvpCtorTyping.copy_caps_fixed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue kc) (only parsing).
Local Abbreviation copy_declared := (NestedMvpCtorTyping.copy_declared Σ0 k cmd hcm) (only parsing).
Local Abbreviation copy_icontainer_g := (NestedMvpCtorTyping.copy_icontainer_g k cmd hico) (only parsing).
Local Abbreviation copy_onI := (NestedMvpCtorTyping.copy_onI (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_params_closed := (NestedMvpCtorTyping.copy_params_closed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_inst_typing := (NestedMvpCtorTyping.copy_inst_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_swap_target := (NestedMvpCtorTyping.copy_swap_target kn target) (only parsing).
Local Abbreviation copy_params_src := (NestedMvpCtorTyping.copy_params_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_closed_src := (NestedMvpCtorTyping.copy_closed_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_caps_wf_src_ag := (NestedMvpCtorTyping.copy_caps_wf_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI ue hue kc) (only parsing).
Local Abbreviation copy_caps_src_ag := (NestedMvpCtorTyping.copy_caps_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI ue hue kc) (only parsing).
Local Abbreviation copy_params_caps_wf0_ag := (NestedMvpCtorTyping.copy_params_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI ue hue kc) (only parsing).
Local Abbreviation copy_closed_0 := (NestedMvpCtorTyping.copy_closed_0 (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_iind_src := (NestedMvpCtorTyping.copy_iind_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hpa ue hue) (only parsing).
Local Abbreviation copy_iind_src_w := (NestedMvpCtorTyping.copy_iind_src_w (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue) (only parsing).
Local Abbreviation copy_clam_src_ag := (NestedMvpCtorTyping.copy_clam_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue k kc) (only parsing).
Local Abbreviation mvp_lam_tele := (NestedMvpCtorTyping.mvp_lam_tele) (only parsing).
Local Abbreviation copy_map_context_app := (NestedMvpCtorTyping.copy_map_context_app kn target) (only parsing).
Local Abbreviation copy_tele_eqb_sort := (NestedMvpCtorTyping.copy_tele_eqb_sort) (only parsing).
Local Abbreviation copy_tele_eq := (NestedMvpCtorTyping.copy_tele_eq (cf:=cf) Σ0 kn md) (only parsing).
Local Abbreviation copy_tele_ok := (NestedMvpCtorTyping.copy_tele_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn ftg onI ue hue) (only parsing).
Local Abbreviation copy_dom_ok := (NestedMvpCtorTyping.copy_dom_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue) (only parsing).
Local Abbreviation copy_clamn_sort_inv := (NestedMvpCtorTyping.copy_clamn_sort_inv (orc:=orc) Σ0 target md ue kc) (only parsing).
Local Abbreviation copy_clamn_src := (NestedMvpCtorTyping.copy_clamn_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_lam_body_nolam_inj := (NestedMvpCtorTyping.mvp_lam_body_nolam_inj) (only parsing).
Local Abbreviation mvp_strip_ind_nolam := (NestedMvpCtorTyping.mvp_strip_ind_nolam) (only parsing).
Local Abbreviation mvp_strip_up_lift := (NestedMvpCtorTyping.mvp_strip_up_lift) (only parsing).
Local Abbreviation copy_closed_tele_lift := (NestedMvpCtorTyping.copy_closed_tele_lift (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_beta_args_all := (NestedMvpCtorTyping.copy_beta_args_all (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_existsb_sig := (NestedMvpCtorTyping.copy_existsb_sig) (only parsing).
Local Abbreviation copy_dom_rel := (NestedMvpCtorTyping.copy_dom_rel (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_dom_rel_cons := (NestedMvpCtorTyping.copy_dom_rel_cons (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_strip_typed := (NestedMvpCtorTyping.up_strip_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_raise_typed := (NestedMvpCtorTyping.up_raise_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_fdoms_inv := (NestedMvpCtorTyping.copy_beta_fdoms_inv (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa ue hue kc mtb hmtb) (only parsing).
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp Σ0 ue) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp (orc:=orc) Σ0 ue) (only parsing).
Local Abbreviation mvp_type_ind_mt0 := (NestedMvpCtorTyping.mvp_type_ind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa mt0 hmt0) (only parsing).
Local Abbreviation mvp_type_iind_mt0 := (NestedMvpCtorTyping.mvp_type_iind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa mt0 hmt0) (only parsing).
Local Abbreviation copy_args_all := (NestedMvpCtorTyping.copy_args_all (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd hico kc mt0) (only parsing).
Local Abbreviation copy_params_inst_wf := (NestedMvpCtorTyping.copy_params_inst_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_params_inst_fixed := (NestedMvpCtorTyping.copy_params_inst_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_map_context_fixed_in := (NestedMvpCtorTyping.copy_map_context_fixed_in) (only parsing).
Local Abbreviation copy_param_in := (NestedMvpCtorTyping.copy_param_in k cmd) (only parsing).
Local Abbreviation copy_param_fixed := (NestedMvpCtorTyping.copy_param_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_wf_local_sort := (NestedMvpCtorTyping.copy_wf_local_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_wf_local_prod_sort := (NestedMvpCtorTyping.copy_wf_local_prod_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_param_sort_wf := (NestedMvpCtorTyping.copy_param_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ptype_ok := (NestedMvpCtorTyping.copy_ptype_ok (cf:=cf) Σ0 kn target md) (only parsing).
Local Abbreviation copy_ptype_ok_in := (NestedMvpCtorTyping.copy_ptype_ok_in (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg k cmd hcm hcons) (only parsing).
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps (hup:=hup) ue hue) (only parsing).
Local Abbreviation copy_dtype_ok_of_typing := (NestedMvpCtorTyping.copy_dtype_ok_of_typing (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_dtype_ok := (NestedMvpCtorTyping.copy_dtype_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue) (only parsing).
Local Abbreviation copy_subslet_tgt_ag := (NestedMvpCtorTyping.copy_subslet_tgt_ag (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length (hxf:=hxf) target k cmd kc) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd kc) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t k cmd kc) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue kc) (only parsing).
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons kc) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev kc) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI ue hue k cmd hcm hcons kc mt0) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc) (only parsing).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0) (only parsing).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed k cmd) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape k cmd) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g k cmd hico) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf) target k) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta target k) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f k) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps kc) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb target k) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0 (orc:=orc) (hxf:=hxf) Σ0 kn target md ue k cmd kc mt0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl target k) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass k) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd (orc:=orc) (hxf:=hxf) Σ0 target k cmd) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd kc mtb) (only parsing).
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length k cmd kc) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_key_sort_wf_g_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd kc) (only parsing).
Local Abbreviation copy_key_sort_rel := (NestedMvpCtorTyping.copy_key_sort_rel k cmd kc) (only parsing).
Local Abbreviation copy_ref_typed_g_ag := (NestedMvpCtorTyping.copy_ref_typed_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0) (only parsing).
Local Abbreviation copy_born_ok := (NestedMvpCtorTyping.copy_born_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc) (only parsing).
Local Abbreviation copy_fields_lead := (NestedMvpCtorTyping.copy_fields_lead (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).
Local Abbreviation copy_fields_firstn_gb := (NestedMvpCtorTyping.copy_fields_firstn_gb (orc:=orc) (hxf:=hxf) Σ0 kn target md cps ue k cmd kc mt0) (only parsing).

(** Run 127 (D126-1 (c)): the old names, at the argument check [hargs]. *)
Local Ltac mvp_ag_ty t := first
  [ let T := type of (t copy_caps_ok (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) in exact T
  | let T := type of (t copy_caps_ok) in exact T
  | let T := type of (t (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) in exact T ].
Local Ltac mvp_ag_tm t := first
  [ exact (t copy_caps_ok (mvp_agbx (copy_subslet_tgt_args copy_caps_ok)))
  | exact (t copy_caps_ok)
  | exact (t (mvp_agbx (copy_subslet_tgt_args copy_caps_ok))) ].
Local Abbreviation copy_arity_wf_g := (NestedMvpCtorTyping.copy_arity_wf_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons kc mt0 hargs) (only parsing).
Local Abbreviation copy_cap_typed := (NestedMvpCtorTyping.copy_cap_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup) ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_app := (NestedMvpCtorTyping.copy_caps_app (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_closed := (NestedMvpCtorTyping.copy_caps_closed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0 ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_closedb := (NestedMvpCtorTyping.copy_caps_closedb (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup) ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_fixed := (NestedMvpCtorTyping.copy_caps_fixed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_src := (NestedMvpCtorTyping.copy_caps_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_wf0 := (NestedMvpCtorTyping.copy_caps_wf0 (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0 ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_wf_gen := (NestedMvpCtorTyping.copy_caps_wf_gen (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup) ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_caps_wf_src := (NestedMvpCtorTyping.copy_caps_wf_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_clam_src := (NestedMvpCtorTyping.copy_clam_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_key_sort_wf_g := (NestedMvpCtorTyping.copy_key_sort_wf_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0 ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t := (NestedMvpCtorTyping.copy_key_sort_wf_g_t (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0 ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_params_caps_wf0 := (NestedMvpCtorTyping.copy_params_caps_wf0 (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI ue hue k cmd kc mt0 hargs) (only parsing).
Local Abbreviation copy_ref_typed_g := (NestedMvpCtorTyping.copy_ref_typed_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0 hargs) (only parsing).
Local Abbreviation copy_ref_typed_g_t := (NestedMvpCtorTyping.copy_ref_typed_g_t (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa ue hue k cmd hcm hcons kc mt0 hargs) (only parsing).
Local Abbreviation copy_target_tele := (NestedMvpCtorTyping.copy_target_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI ue hue k cmd hcm hcons kc mt0 hargs) (only parsing).
End Copy.
Local Abbreviation copy_caps_ok := (NestedMvpCtorTyping.copy_caps_ok (orc:=orc) (hxf:=hxf) Σ0 target md) (only parsing).
Local Abbreviation copy_caps_ok_ag := (NestedMvpCtorTyping.copy_caps_ok_ag (orc:=orc) (hxf:=hxf) Σ0) (only parsing).
Local Abbreviation copy_caps_len := (NestedMvpCtorTyping.copy_caps_len) (only parsing).
Local Abbreviation copy_cap_typed_ag := (NestedMvpCtorTyping.copy_cap_typed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup)) (only parsing).
Local Abbreviation copy_caps_wf_gen_ag := (NestedMvpCtorTyping.copy_caps_wf_gen_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup)) (only parsing).
Local Abbreviation copy_caps_fixed_ag := (NestedMvpCtorTyping.copy_caps_fixed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_declared := (NestedMvpCtorTyping.copy_declared Σ0) (only parsing).
Local Abbreviation copy_icontainer_g := (NestedMvpCtorTyping.copy_icontainer_g) (only parsing).
Local Abbreviation copy_onI := (NestedMvpCtorTyping.copy_onI (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0) (only parsing).
Local Abbreviation copy_params_closed := (NestedMvpCtorTyping.copy_params_closed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0) (only parsing).
Local Abbreviation copy_inst_typing := (NestedMvpCtorTyping.copy_inst_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_swap_target := (NestedMvpCtorTyping.copy_swap_target kn target) (only parsing).
Local Abbreviation copy_params_src := (NestedMvpCtorTyping.copy_params_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_closed_src := (NestedMvpCtorTyping.copy_closed_src (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_caps_wf_src_ag := (NestedMvpCtorTyping.copy_caps_wf_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_caps_src_ag := (NestedMvpCtorTyping.copy_caps_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_params_caps_wf0_ag := (NestedMvpCtorTyping.copy_params_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI) (only parsing).
Local Abbreviation copy_closed_0 := (NestedMvpCtorTyping.copy_closed_0 (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_iind_src := (NestedMvpCtorTyping.copy_iind_src (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hpa) (only parsing).
Local Abbreviation copy_iind_src_w := (NestedMvpCtorTyping.copy_iind_src_w (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa) (only parsing).
Local Abbreviation copy_clam_src_ag := (NestedMvpCtorTyping.copy_clam_src_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa) (only parsing).
Local Abbreviation mvp_lam_tele := (NestedMvpCtorTyping.mvp_lam_tele) (only parsing).
Local Abbreviation copy_map_context_app := (NestedMvpCtorTyping.copy_map_context_app kn target) (only parsing).
Local Abbreviation copy_tele_eqb_sort := (NestedMvpCtorTyping.copy_tele_eqb_sort) (only parsing).
Local Abbreviation copy_tele_eq := (NestedMvpCtorTyping.copy_tele_eq (cf:=cf) Σ0 kn md) (only parsing).
Local Abbreviation copy_tele_ok := (NestedMvpCtorTyping.copy_tele_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn ftg onI) (only parsing).
Local Abbreviation copy_dom_ok := (NestedMvpCtorTyping.copy_dom_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_clamn_sort_inv := (NestedMvpCtorTyping.copy_clamn_sort_inv (orc:=orc) Σ0 target md) (only parsing).
Local Abbreviation copy_clamn_src := (NestedMvpCtorTyping.copy_clamn_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa) (only parsing).
Local Abbreviation mvp_lam_body_nolam_inj := (NestedMvpCtorTyping.mvp_lam_body_nolam_inj) (only parsing).
Local Abbreviation mvp_strip_ind_nolam := (NestedMvpCtorTyping.mvp_strip_ind_nolam) (only parsing).
Local Abbreviation mvp_strip_up_lift := (NestedMvpCtorTyping.mvp_strip_up_lift) (only parsing).
Local Abbreviation copy_closed_tele_lift := (NestedMvpCtorTyping.copy_closed_tele_lift (orc:=orc) (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation copy_beta_args_all := (NestedMvpCtorTyping.copy_beta_args_all (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_existsb_sig := (NestedMvpCtorTyping.copy_existsb_sig) (only parsing).
Local Abbreviation copy_dom_rel := (NestedMvpCtorTyping.copy_dom_rel (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_dom_rel_cons := (NestedMvpCtorTyping.copy_dom_rel_cons (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_strip_typed := (NestedMvpCtorTyping.up_strip_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation up_raise_typed := (NestedMvpCtorTyping.up_raise_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_fdoms_inv := (NestedMvpCtorTyping.copy_beta_fdoms_inv (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp Σ0) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp (orc:=orc) Σ0) (only parsing).
Local Abbreviation mvp_type_ind_mt0 := (NestedMvpCtorTyping.mvp_type_ind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation mvp_type_iind_mt0 := (NestedMvpCtorTyping.mvp_type_iind_mt0 (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation copy_args_all := (NestedMvpCtorTyping.copy_args_all (orc:=orc) (hxf:=hxf) Σ0 target md) (only parsing).
Local Abbreviation copy_params_inst_wf := (NestedMvpCtorTyping.copy_params_inst_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_params_inst_fixed := (NestedMvpCtorTyping.copy_params_inst_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_map_context_fixed_in := (NestedMvpCtorTyping.copy_map_context_fixed_in) (only parsing).
Local Abbreviation copy_param_in := (NestedMvpCtorTyping.copy_param_in) (only parsing).
Local Abbreviation copy_param_fixed := (NestedMvpCtorTyping.copy_param_fixed (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_wf_local_sort := (NestedMvpCtorTyping.copy_wf_local_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_wf_local_prod_sort := (NestedMvpCtorTyping.copy_wf_local_prod_sort (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_param_sort_wf := (NestedMvpCtorTyping.copy_param_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_ptype_ok := (NestedMvpCtorTyping.copy_ptype_ok (cf:=cf) Σ0 kn target md) (only parsing).
Local Abbreviation copy_ptype_ok_in := (NestedMvpCtorTyping.copy_ptype_ok_in (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps (hup:=hup)) (only parsing).
Local Abbreviation copy_dtype_ok_of_typing := (NestedMvpCtorTyping.copy_dtype_ok_of_typing (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_dtype_ok := (NestedMvpCtorTyping.copy_dtype_ok (orc:=orc) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_subslet_tgt_ag := (NestedMvpCtorTyping.copy_subslet_tgt_ag (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps) (only parsing).
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length (hxf:=hxf) target) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI hpa) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup)) (only parsing).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel (cf:=cf) (gc:=gc)) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf) target) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta target) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b target) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b target) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc target) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length (orc:=orc) (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb target) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0 (orc:=orc) (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl target) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd (orc:=orc) (hxf:=hxf) Σ0 target) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb (orc:=orc) (hxf:=hxf) Σ0 target md) (only parsing).
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_key_sort_wf_g_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_key_sort_rel := (NestedMvpCtorTyping.copy_key_sort_rel) (only parsing).
Local Abbreviation copy_ref_typed_g_ag := (NestedMvpCtorTyping.copy_ref_typed_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation copy_born_ok := (NestedMvpCtorTyping.copy_born_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_lead := (NestedMvpCtorTyping.copy_fields_lead (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_fields_firstn_gb := (NestedMvpCtorTyping.copy_fields_firstn_gb (orc:=orc) (hxf:=hxf) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_arity_wf_g := (NestedMvpCtorTyping.copy_arity_wf_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI hpa) (only parsing).
Local Abbreviation copy_cap_typed := (NestedMvpCtorTyping.copy_cap_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup)) (only parsing).
Local Abbreviation copy_caps_app := (NestedMvpCtorTyping.copy_caps_app (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_caps_closed := (NestedMvpCtorTyping.copy_caps_closed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_caps_closedb := (NestedMvpCtorTyping.copy_caps_closedb (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup)) (only parsing).
Local Abbreviation copy_caps_fixed := (NestedMvpCtorTyping.copy_caps_fixed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md (hup:=hup) wfΣ0 fkn ftg) (only parsing).
Local Abbreviation copy_caps_src := (NestedMvpCtorTyping.copy_caps_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_caps_wf0 := (NestedMvpCtorTyping.copy_caps_wf0 (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_caps_wf_gen := (NestedMvpCtorTyping.copy_caps_wf_gen (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 target md (hup:=hup)) (only parsing).
Local Abbreviation copy_caps_wf_src := (NestedMvpCtorTyping.copy_caps_wf_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation copy_clam_src := (NestedMvpCtorTyping.copy_clam_src (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hpa) (only parsing).
Local Abbreviation copy_key_sort_wf_g := (NestedMvpCtorTyping.copy_key_sort_wf_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t := (NestedMvpCtorTyping.copy_key_sort_wf_g_t (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 target md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_params_caps_wf0 := (NestedMvpCtorTyping.copy_params_caps_wf0 (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI) (only parsing).
Local Abbreviation copy_ref_typed_g := (NestedMvpCtorTyping.copy_ref_typed_g (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation copy_ref_typed_g_t := (NestedMvpCtorTyping.copy_ref_typed_g_t (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI hpa) (only parsing).
Local Abbreviation copy_target_tele := (NestedMvpCtorTyping.copy_target_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI) (only parsing).

(** Run 61: [Section Copy] is generic in the capture list [kc], the base
    offset [base] and the fixed-field view [vc] (decision F, stage 3).  The
    old statements (key [k] in [mvp_keys], captures [mvp_key_caps k], base
    [mvp_base k], view [mvp_view_c]) are restated here as instances,
    byte-identically. *)
Section CopyOld.
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hk : In k (mvp_keys D kn target md)) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb ue D target md kn (mvp_key_caps D kn target md k) k cmd = true).
Local Abbreviation C := (k.1.1) (only parsing).
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation caps := (mvp_key_caps D kn target md k) (only parsing).
Local Abbreviation copy_icontainer := (NestedMvpCtorTyping.copy_icontainer (hxf:=hxf) Σ0 kn target md hsrc k cmd hk hcm) (only parsing).
Local Abbreviation copy_cpb_old := (NestedMvpCtorTyping.copy_cpb_old (ft:=ft) (hxf:=hxf) Σ0 kn target md cps hcpsa k cmd hk hcm) (only parsing).
Local Abbreviation copy_key_sort_wf := (NestedMvpCtorTyping.copy_key_sort_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 ue hue k cmd hargs) (only parsing).
Local Abbreviation copy_arity_wf := (NestedMvpCtorTyping.copy_arity_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons hargs) (only parsing).
Local Abbreviation copy_body_ishape := (NestedMvpCtorTyping.copy_body_ishape (hxf:=hxf) Σ0 kn target md hsrc k cmd hk hcm) (only parsing).
Local Abbreviation copy_field_conv := (NestedMvpCtorTyping.copy_field_conv (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps k cmd) (only parsing).
Local Abbreviation copy_constructor_rel := (NestedMvpCtorTyping.copy_constructor_rel (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps k cmd) (only parsing).

End CopyOld.
Local Abbreviation copy_icontainer := (NestedMvpCtorTyping.copy_icontainer (hxf:=hxf) Σ0 kn target md hsrc) (only parsing).
Local Abbreviation copy_cpb_old := (NestedMvpCtorTyping.copy_cpb_old (ft:=ft) (hxf:=hxf) Σ0 kn target md cps hcpsa) (only parsing).
Local Abbreviation copy_key_sort_wf := (NestedMvpCtorTyping.copy_key_sort_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0) (only parsing).
Local Abbreviation copy_arity_wf := (NestedMvpCtorTyping.copy_arity_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 onI hpa) (only parsing).
Local Abbreviation copy_body_ishape := (NestedMvpCtorTyping.copy_body_ishape (hxf:=hxf) Σ0 kn target md hsrc) (only parsing).
Local Abbreviation copy_field_conv := (NestedMvpCtorTyping.copy_field_conv (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_constructor_rel := (NestedMvpCtorTyping.copy_constructor_rel (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps) (only parsing).

(** G7a: the result indices of an original constructor of an indexed body
    with a genuine occurrence, checked by [mvp_res_instb] (in the source
    arities environment, in [params ,,, Γ0] after lowering the [Ξr] later
    fields), instantiate the body's index telescope in the target, after
    [Ξr ++ Γ0] renamed. *)
Lemma orig_res_inst (wfΣt : wf Σt.1) (Γ0 Ξr : context) g n idx i b :
  nth_error md.(ind_bodies) i = Some b -> #|Γ0| = g -> #|Ξr| = n ->
  forallb (mvp_lower_okb n) idx ->
  mvp_inst_check_cvi (mvp_ext_lookup D kn md) mvp_poly_inst (mvp_late_cv3 D kn md)
    (md.(ind_params) ,,, Γ0)
    (map (mvp_lower n) idx) (List.rev (lift_context g 0 b.(ind_indices))) ->
  wf_local Σs (md.(ind_params) ,,, Γ0) ->
  forallb (wf_universes Σs) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξr ++ nested_map_context sw Γ0)) (map rn idx)
    (List.rev (lift_context (n + g) 0 b.(ind_indices))).
Proof.
  intros hb <- <- hlow hck hwl hu hw.
  have hass : forall d, In d b.(ind_indices) -> d.(decl_body) = None.
  { intros d hd. have := proj1 (forallb_forall _ _) (mvp_indexed_capb3_assumptions _ _ _ _ hidx b (nth_error_In _ _ hb)) d hd.
    rewrite /is_assumption. now destruct (decl_body d). }
  have ha : forall d, In d (List.rev (lift_context #|Γ0| 0 b.(ind_indices))) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. rewrite lift_context_alt in hd. apply In_nth_error in hd as [m hm].
    rewrite nth_error_mapi in hm. destruct (nth_error (ind_indices b) m) as [e|] eqn:he; [|discriminate].
    injection hm as <-. cbn. now rewrite (hass e (nth_error_In _ _ he)). }
  have hlow' : forall t, In t idx -> lift0 #|Ξr| (mvp_lower #|Ξr| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σs) (map (mvp_lower #|Ξr|) idx).
  { rewrite forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rewrite -{1}(hlow' t ht) wf_universes_lift //. }
  have hwis : wf_local Σs (md.(ind_params) ,,, b.(ind_indices))
    by exact (weakening_env_wf_local Σ _ (mvp_indices_wf _ _ hb) Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)).
  have hwl2 : wf_local Σs (md.(ind_params) ,,, Γ0 ,,, lift_context #|Γ0| 0 b.(ind_indices))
    := weakening_wf_local (wfΣ := mvp_wf_source) hwis hwl.
  have huΔ : forallb (fun d => wf_universes Σs d.(decl_type)) (List.rev (lift_context #|Γ0| 0 b.(ind_indices))).
  { rewrite forallb_rev. have h := wf_local_decl_universes Σs mvp_wf_source _ (hwl2 _).
    rewrite /app_context forallb_app in h. exact (proj1 (andb_prop _ _ (h _))). }
  pose proof (mvp_inst_check_cvi_sound _ _ Σs mvp_wf_source (fun k => mvp_ext_lookup_spec Σ kn md k) (mvp_poly_inst_sound Σs) _
    (mvp_cv_or_sound _ _ _ mvp_late_cv_sound (mvp_cv_d11_sound (mvp_ext_lookup D kn md) mvp_poly_inst _ mvp_wf_source (fun k0 => mvp_ext_lookup_spec Σ kn md k0) (mvp_poly_inst_sound _) (hup := hup) D))
    _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ (nested_map_context sw (md.(ind_params) ,,, Γ0)) _ _
      (fun t T h => mvp_lift_typing_swap _ _ h) ci.
  rewrite mvp_params_app in ci1.
  change (nested_map_context sw (List.rev ?Γ)) with (map (map_decl rn) (List.rev Γ)) in ci1.
  rewrite map_rev in ci1.
  change (map (map_decl rn) (lift_context #|Γ0| 0 b.(ind_indices))) with (map_context rn (lift_context #|Γ0| 0 b.(ind_indices))) in ci1.
  rewrite rn_lift_context (mvp_indices_fixed _ _ hb) in ci1.
  have hw1 : wf_local Σt (md.(ind_params) ,,, nested_map_context sw Γ0 ,,, Ξr)
    by move: hw; rewrite /app_context app_assoc.
  have ci2 := ctx_inst_weaken_ctx _ Ξr _ _ wfΣt hw1 ha ci1.
  rewrite {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξr|) (map rn (map (mvp_lower #|Ξr|) idx)) = map rn idx.
  { rewrite !map_map. apply map_ext_in. intros t ht. rewrite -nested_map_names_lift (hlow' t ht). reflexivity. }
  rewrite e in ci2.
  have eΔ : mapi (fun i => map_decl (lift #|Ξr| i)) (List.rev (lift_context #|Γ0| 0 b.(ind_indices))) =
    List.rev (lift_context (#|Ξr| + #|Γ0|) 0 b.(ind_indices)).
  { apply nth_error_ext. intros m. rewrite !lift_context_alt !rev_mapi !nth_error_mapi.
    destruct (nth_error (List.rev (ind_indices b)) m) as [x|] eqn:ex; [|reflexivity]. cbn. f_equal.
    have hm : m < #|ind_indices b| by rewrite -List.length_rev; apply nth_error_Some_length in ex.
    have -> : Nat.pred #|ind_indices b| - (Nat.pred #|ind_indices b| - m) + 0 = m by Lia.lia.
    destruct x as [na [bd|] T s']; rewrite /lift_decl /map_decl /= !simpl_lift; try lia; reflexivity. }
  rewrite eΔ in ci2. exact ci2.
Qed.
Local Abbreviation mvp_copy_capb_kx := (NestedMvpCtorTyping.mvp_copy_capb_kx (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md wfΣ0 hud fkn onI) (only parsing).
Local Abbreviation mvp_beta_key_okb_wyl_true_of := (NestedMvpCtorTyping.mvp_beta_key_okb_wyl_true_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_hyps := (NestedMvpCtorTyping.mvp_copy_hyps (orc:=orc) (ft:=ft) (hxf:=hxf) Σ0 kn target md hsrc) (only parsing).
Local Abbreviation mvp_copy_arity_wf_caps := (NestedMvpCtorTyping.mvp_copy_arity_wf_caps (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI hsrc hpa) (only parsing).
Local Abbreviation mvp_copy_sort_wf := (NestedMvpCtorTyping.mvp_copy_sort_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md (hup:=hup) wfΣ0 hud fkn onI hsrc) (only parsing).
End Env.
Local Abbreviation mvp_mt_original_body := (NestedMvpCtorTyping.mvp_mt_original_body (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_mt_old_body := (NestedMvpCtorTyping.mvp_mt_old_body (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_wf_source := (NestedMvpCtorTyping.mvp_wf_source) (only parsing).
Local Abbreviation mvp_lambda_body_typed := (NestedMvpCtorTyping.mvp_lambda_body_typed) (only parsing).
Local Abbreviation mvp_up_body_typed := (NestedMvpCtorTyping.mvp_up_body_typed) (only parsing).
Local Abbreviation mvp_strip_up_typed := (NestedMvpCtorTyping.mvp_strip_up_typed) (only parsing).
Local Abbreviation lookup_env_fresh := (NestedMvpCtorTyping.lookup_env_fresh) (only parsing).
Local Abbreviation mvp_swap_fixes := (NestedMvpCtorTyping.mvp_swap_fixes) (only parsing).
Local Abbreviation mvp_params_wf := (NestedMvpCtorTyping.mvp_params_wf) (only parsing).
Local Abbreviation mvp_params_closed := (NestedMvpCtorTyping.mvp_params_closed) (only parsing).
Local Abbreviation mvp_params_fixed := (NestedMvpCtorTyping.mvp_params_fixed) (only parsing).
Local Abbreviation mvp_params_assumption := (NestedMvpCtorTyping.mvp_params_assumption) (only parsing).
Local Abbreviation mvp_params_context := (NestedMvpCtorTyping.mvp_params_context) (only parsing).
Local Abbreviation mvp_block := (NestedMvpCtorTyping.mvp_block) (only parsing).
Local Abbreviation mvp_rename_fixes := (NestedMvpCtorTyping.mvp_rename_fixes) (only parsing).
Local Abbreviation mvp_indices_wf := (NestedMvpCtorTyping.mvp_indices_wf) (only parsing).
Local Abbreviation mvp_app_eq_len := (NestedMvpCtorTyping.mvp_app_eq_len) (only parsing).
Local Abbreviation mvp_indices_fixed_by := (NestedMvpCtorTyping.mvp_indices_fixed_by) (only parsing).
Local Abbreviation mvp_indices_fixed := (NestedMvpCtorTyping.mvp_indices_fixed) (only parsing).
Local Abbreviation mvp_npars_eq := (NestedMvpCtorTyping.mvp_npars_eq) (only parsing).
Local Abbreviation mvp_source_body := (NestedMvpCtorTyping.mvp_source_body) (only parsing).
Local Abbreviation mvp_swap_kn := (NestedMvpCtorTyping.mvp_swap_kn) (only parsing).
Local Abbreviation mvp_swap_to_target := (NestedMvpCtorTyping.mvp_swap_to_target) (only parsing).
Local Abbreviation mvp_lookup_target := (NestedMvpCtorTyping.mvp_lookup_target) (only parsing).
Local Abbreviation mvp_rename_base := (NestedMvpCtorTyping.mvp_rename_base) (only parsing).
Local Abbreviation mvp_fresh_target := (NestedMvpCtorTyping.mvp_fresh_target (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_wf_ext_wk := (NestedMvpCtorTyping.mvp_wf_ext_wk) (only parsing).
Local Abbreviation mvp_sort_id := (NestedMvpCtorTyping.mvp_sort_id (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_params_inst := (NestedMvpCtorTyping.mvp_params_inst (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_indices_inst := (NestedMvpCtorTyping.mvp_indices_inst (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_indices_closed := (NestedMvpCtorTyping.mvp_indices_closed) (only parsing).
Local Abbreviation mvp_consistent := (NestedMvpCtorTyping.mvp_consistent (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_target_declared := (NestedMvpCtorTyping.mvp_target_declared (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_params_len := (NestedMvpCtorTyping.mvp_params_len) (only parsing).
Local Abbreviation mvp_type_ind := (NestedMvpCtorTyping.mvp_type_ind (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_iind := (NestedMvpCtorTyping.mvp_type_iind (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_ind_old := (NestedMvpCtorTyping.mvp_type_ind_old (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_iind_old := (NestedMvpCtorTyping.mvp_type_iind_old (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_wf_sort_source := (NestedMvpCtorTyping.mvp_wf_sort_source) (only parsing).
Local Abbreviation mvp_fixes_target_kn := (NestedMvpCtorTyping.mvp_fixes_target_kn) (only parsing).
Local Abbreviation mvp_field_rename := (NestedMvpCtorTyping.mvp_field_rename) (only parsing).
Local Abbreviation mvp_params_app := (NestedMvpCtorTyping.mvp_params_app) (only parsing).
Local Abbreviation mvp_body_sort_wf := (NestedMvpCtorTyping.mvp_body_sort_wf) (only parsing).
Local Abbreviation mvp_params_wf_src := (NestedMvpCtorTyping.mvp_params_wf_src) (only parsing).
Local Abbreviation mvp_src_oki_sound := (NestedMvpCtorTyping.mvp_src_oki_sound) (only parsing).
Local Abbreviation mvp_concl_typed := (NestedMvpCtorTyping.mvp_concl_typed (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_app_eq_len_r := (NestedMvpCtorTyping.mvp_app_eq_len_r) (only parsing).
Local Abbreviation mvp_cindices_rename := (NestedMvpCtorTyping.mvp_cindices_rename (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_rename := (NestedMvpCtorTyping.mvp_args_rename) (only parsing).
Local Abbreviation mvp_leading_fields := (NestedMvpCtorTyping.mvp_leading_fields (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_orig_sorts_lead := (NestedMvpCtorTyping.mvp_orig_sorts_lead (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_orig_sort_relevance := (NestedMvpCtorTyping.mvp_orig_sort_relevance (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_assumption_swap := (NestedMvpCtorTyping.mvp_assumption_swap) (only parsing).
Local Abbreviation mvp_original_fields_swap := (NestedMvpCtorTyping.mvp_original_fields_swap (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_leading_fields_app := (NestedMvpCtorTyping.mvp_leading_fields_app (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_fields_fields_length := (NestedMvpCtorTyping.mvp_fields_fields_length (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_original_fields_length := (NestedMvpCtorTyping.mvp_original_fields_length (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_original_fields_prefix := (NestedMvpCtorTyping.mvp_original_fields_prefix (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_lead_wf_src := (NestedMvpCtorTyping.mvp_lead_wf_src (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_prefix_eq := (NestedMvpCtorTyping.mvp_prefix_eq) (only parsing).
Local Abbreviation mvp_prefix_firstn := (NestedMvpCtorTyping.mvp_prefix_firstn) (only parsing).
Local Abbreviation mvp_prefix_cons := (NestedMvpCtorTyping.mvp_prefix_cons) (only parsing).
Local Abbreviation mvp_fix_inv := (NestedMvpCtorTyping.mvp_fix_inv (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_fix_inv_cons := (NestedMvpCtorTyping.mvp_fix_inv_cons (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_late_cv_sound0 := (NestedMvpCtorTyping.mvp_late_cv_sound0 (orc:=orc)) (only parsing).
Local Abbreviation mvp_late_cv_sound := (NestedMvpCtorTyping.mvp_late_cv_sound (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_late_cvb_sound := (NestedMvpCtorTyping.mvp_late_cvb_sound (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_ind_src := (NestedMvpCtorTyping.mvp_type_ind_src (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_iind_src := (NestedMvpCtorTyping.mvp_type_iind_src (hxf:=hxf)) (only parsing).
Local Abbreviation ctx_inst_weaken_typing := (NestedMvpCtorTyping.ctx_inst_weaken_typing) (only parsing).
Local Abbreviation wf_local_decl_universes := (NestedMvpCtorTyping.wf_local_decl_universes) (only parsing).
Local Abbreviation rev_lift_context_mapi := (NestedMvpCtorTyping.rev_lift_context_mapi) (only parsing).
Local Abbreviation mvp_key_levels := (NestedMvpCtorTyping.mvp_key_levels) (only parsing).
Local Abbreviation mvp_key_hue := (NestedMvpCtorTyping.mvp_key_hue (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_reach_typed := (NestedMvpCtorTyping.mvp_reach_typed (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_key_consistent := (NestedMvpCtorTyping.mvp_key_consistent (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_xo_ctx_fixed := (NestedMvpCtorTyping.mvp_xo_ctx_fixed) (only parsing).
Local Abbreviation mvp_xo_sound := (NestedMvpCtorTyping.mvp_xo_sound (hxf:=hxf)) (only parsing).
Local Abbreviation ctx_inst_weaken_ctx := (NestedMvpCtorTyping.ctx_inst_weaken_ctx (hxf:=hxf)) (only parsing).
Local Abbreviation copy_nct_wf := (NestedMvpCtorTyping.copy_nct_wf (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_ico := (NestedMvpCtorTyping.mvp_ico) (only parsing).
Local Abbreviation mvp_copy_field_g := (NestedMvpCtorTyping.mvp_copy_field_g (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gb := (NestedMvpCtorTyping.mvp_copy_field_gb (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_constructor_g := (NestedMvpCtorTyping.mvp_copy_constructor_g (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gt := (NestedMvpCtorTyping.mvp_copy_field_gt (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gbt := (NestedMvpCtorTyping.mvp_copy_field_gbt (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gft := (NestedMvpCtorTyping.mvp_copy_field_gft) (only parsing).
Local Abbreviation mvp_copy_field_gbft := (NestedMvpCtorTyping.mvp_copy_field_gbft) (only parsing).
Local Abbreviation mvp_copy_field_gbft_beta := (NestedMvpCtorTyping.mvp_copy_field_gbft_beta (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_constructor_gt := (NestedMvpCtorTyping.mvp_copy_constructor_gt (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gt_syn := (NestedMvpCtorTyping.mvp_copy_field_gt_syn (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_gbt_syn := (NestedMvpCtorTyping.mvp_copy_field_gbt_syn (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_constructor_gt_syn := (NestedMvpCtorTyping.mvp_copy_constructor_gt_syn (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_sorts_sh_length := (NestedMvpCtorTyping.mvp_copy_sorts_sh_length (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_field_g_old := (NestedMvpCtorTyping.mvp_copy_field_g_old (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_constructor_g_old := (NestedMvpCtorTyping.mvp_copy_constructor_g_old (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_ok := (NestedMvpCtorTyping.copy_caps_ok (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_ok_ag := (NestedMvpCtorTyping.copy_caps_ok_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_len := (NestedMvpCtorTyping.copy_caps_len) (only parsing).
Local Abbreviation copy_cap_typed_ag := (NestedMvpCtorTyping.copy_cap_typed_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_wf_gen_ag := (NestedMvpCtorTyping.copy_caps_wf_gen_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_fixed_ag := (NestedMvpCtorTyping.copy_caps_fixed_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_declared := (NestedMvpCtorTyping.copy_declared) (only parsing).
Local Abbreviation copy_icontainer_g := (NestedMvpCtorTyping.copy_icontainer_g) (only parsing).
Local Abbreviation copy_onI := (NestedMvpCtorTyping.copy_onI) (only parsing).
Local Abbreviation copy_params_closed := (NestedMvpCtorTyping.copy_params_closed) (only parsing).
Local Abbreviation copy_inst_typing := (NestedMvpCtorTyping.copy_inst_typing) (only parsing).
Local Abbreviation copy_swap_target := (NestedMvpCtorTyping.copy_swap_target) (only parsing).
Local Abbreviation copy_params_src := (NestedMvpCtorTyping.copy_params_src) (only parsing).
Local Abbreviation copy_closed_src := (NestedMvpCtorTyping.copy_closed_src) (only parsing).
Local Abbreviation copy_caps_wf_src_ag := (NestedMvpCtorTyping.copy_caps_wf_src_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_src_ag := (NestedMvpCtorTyping.copy_caps_src_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_params_caps_wf0_ag := (NestedMvpCtorTyping.copy_params_caps_wf0_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_closed_0 := (NestedMvpCtorTyping.copy_closed_0) (only parsing).
Local Abbreviation copy_iind_src := (NestedMvpCtorTyping.copy_iind_src (hxf:=hxf)) (only parsing).
Local Abbreviation copy_iind_src_w := (NestedMvpCtorTyping.copy_iind_src_w (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_clam_src_ag := (NestedMvpCtorTyping.copy_clam_src_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_lam_tele := (NestedMvpCtorTyping.mvp_lam_tele) (only parsing).
Local Abbreviation copy_map_context_app := (NestedMvpCtorTyping.copy_map_context_app) (only parsing).
Local Abbreviation copy_tele_eqb_sort := (NestedMvpCtorTyping.copy_tele_eqb_sort) (only parsing).
Local Abbreviation copy_tele_eq := (NestedMvpCtorTyping.copy_tele_eq) (only parsing).
Local Abbreviation copy_tele_ok := (NestedMvpCtorTyping.copy_tele_ok (orc:=orc)) (only parsing).
Local Abbreviation copy_dom_ok := (NestedMvpCtorTyping.copy_dom_ok (orc:=orc)) (only parsing).
Local Abbreviation copy_clamn_sort_inv := (NestedMvpCtorTyping.copy_clamn_sort_inv (orc:=orc)) (only parsing).
Local Abbreviation copy_clamn_src := (NestedMvpCtorTyping.copy_clamn_src (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_lam_body_nolam_inj := (NestedMvpCtorTyping.mvp_lam_body_nolam_inj) (only parsing).
Local Abbreviation mvp_strip_ind_nolam := (NestedMvpCtorTyping.mvp_strip_ind_nolam) (only parsing).
Local Abbreviation mvp_strip_up_lift := (NestedMvpCtorTyping.mvp_strip_up_lift) (only parsing).
Local Abbreviation copy_closed_tele_lift := (NestedMvpCtorTyping.copy_closed_tele_lift (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_beta_args_all := (NestedMvpCtorTyping.copy_beta_args_all (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_existsb_sig := (NestedMvpCtorTyping.copy_existsb_sig) (only parsing).
Local Abbreviation copy_dom_rel := (NestedMvpCtorTyping.copy_dom_rel (hxf:=hxf)) (only parsing).
Local Abbreviation copy_dom_rel_cons := (NestedMvpCtorTyping.copy_dom_rel_cons (hxf:=hxf)) (only parsing).
Local Abbreviation up_strip_typed := (NestedMvpCtorTyping.up_strip_typed (hxf:=hxf)) (only parsing).
Local Abbreviation up_raise_typed := (NestedMvpCtorTyping.up_raise_typed (hxf:=hxf)) (only parsing).
Local Abbreviation copy_beta_fdoms_inv := (NestedMvpCtorTyping.copy_beta_fdoms_inv (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed (hxf:=hxf)) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp (orc:=orc)) (only parsing).
Local Abbreviation mvp_type_ind_mt0 := (NestedMvpCtorTyping.mvp_type_ind_mt0 (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_type_iind_mt0 := (NestedMvpCtorTyping.mvp_type_iind_mt0 (hxf:=hxf)) (only parsing).
Local Abbreviation copy_args_all := (NestedMvpCtorTyping.copy_args_all (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_params_inst_wf := (NestedMvpCtorTyping.copy_params_inst_wf) (only parsing).
Local Abbreviation copy_params_inst_fixed := (NestedMvpCtorTyping.copy_params_inst_fixed) (only parsing).
Local Abbreviation copy_map_context_fixed_in := (NestedMvpCtorTyping.copy_map_context_fixed_in) (only parsing).
Local Abbreviation copy_param_in := (NestedMvpCtorTyping.copy_param_in) (only parsing).
Local Abbreviation copy_param_fixed := (NestedMvpCtorTyping.copy_param_fixed) (only parsing).
Local Abbreviation copy_wf_local_sort := (NestedMvpCtorTyping.copy_wf_local_sort) (only parsing).
Local Abbreviation copy_wf_local_prod_sort := (NestedMvpCtorTyping.copy_wf_local_prod_sort) (only parsing).
Local Abbreviation copy_param_sort_wf := (NestedMvpCtorTyping.copy_param_sort_wf) (only parsing).
Local Abbreviation copy_ptype_ok := (NestedMvpCtorTyping.copy_ptype_ok) (only parsing).
Local Abbreviation copy_ptype_ok_in := (NestedMvpCtorTyping.copy_ptype_ok_in) (only parsing).
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_dtype_ok_of_typing := (NestedMvpCtorTyping.copy_dtype_ok_of_typing) (only parsing).
Local Abbreviation copy_dtype_ok := (NestedMvpCtorTyping.copy_dtype_ok (orc:=orc)) (only parsing).
Local Abbreviation copy_subslet_tgt_ag := (NestedMvpCtorTyping.copy_subslet_tgt_ag (hxf:=hxf)) (only parsing).
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf)) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf)) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf)) (only parsing).
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf)) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_wf_g_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_rel := (NestedMvpCtorTyping.copy_key_sort_rel) (only parsing).
Local Abbreviation copy_ref_typed_g_ag := (NestedMvpCtorTyping.copy_ref_typed_g_ag (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_born_ok := (NestedMvpCtorTyping.copy_born_ok (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fields_lead := (NestedMvpCtorTyping.copy_fields_lead (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_fields_firstn_gb := (NestedMvpCtorTyping.copy_fields_firstn_gb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_arity_wf_g := (NestedMvpCtorTyping.copy_arity_wf_g (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_cap_typed := (NestedMvpCtorTyping.copy_cap_typed (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_app := (NestedMvpCtorTyping.copy_caps_app (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_closed := (NestedMvpCtorTyping.copy_caps_closed (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_closedb := (NestedMvpCtorTyping.copy_caps_closedb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_fixed := (NestedMvpCtorTyping.copy_caps_fixed (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_src := (NestedMvpCtorTyping.copy_caps_src (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_wf0 := (NestedMvpCtorTyping.copy_caps_wf0 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_wf_gen := (NestedMvpCtorTyping.copy_caps_wf_gen (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_caps_wf_src := (NestedMvpCtorTyping.copy_caps_wf_src (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_clam_src := (NestedMvpCtorTyping.copy_clam_src (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_wf_g := (NestedMvpCtorTyping.copy_key_sort_wf_g (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t := (NestedMvpCtorTyping.copy_key_sort_wf_g_t (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_params_caps_wf0 := (NestedMvpCtorTyping.copy_params_caps_wf0 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_ref_typed_g := (NestedMvpCtorTyping.copy_ref_typed_g (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_ref_typed_g_t := (NestedMvpCtorTyping.copy_ref_typed_g_t (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_target_tele := (NestedMvpCtorTyping.copy_target_tele (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_icontainer := (NestedMvpCtorTyping.copy_icontainer (hxf:=hxf)) (only parsing).
Local Abbreviation copy_cpb_old := (NestedMvpCtorTyping.copy_cpb_old (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_key_sort_wf := (NestedMvpCtorTyping.copy_key_sort_wf (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_arity_wf := (NestedMvpCtorTyping.copy_arity_wf (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_body_ishape := (NestedMvpCtorTyping.copy_body_ishape (hxf:=hxf)) (only parsing).
Local Abbreviation copy_field_conv := (NestedMvpCtorTyping.copy_field_conv (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation copy_constructor_rel := (NestedMvpCtorTyping.copy_constructor_rel (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_capb_kx := (NestedMvpCtorTyping.mvp_copy_capb_kx (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_beta_key_okb_wyl_true_of := (NestedMvpCtorTyping.mvp_beta_key_okb_wyl_true_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_hyps := (NestedMvpCtorTyping.mvp_copy_hyps (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_arity_wf_caps := (NestedMvpCtorTyping.mvp_copy_arity_wf_caps (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_sort_wf := (NestedMvpCtorTyping.mvp_copy_sort_wf (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).

(** Run 60: the instance [cps := mvp_copies] of the generic section, under
    the statements of [mvp_compile] (consumers unchanged). *)
Section EnvOld.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Local Abbreviation mt := (mvp_compile Σ0.(declarations) kn target md) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 Σ0.(declarations) kn target md).
Local Notation uabs := (abstract_ind_instance mt).
Local Notation D := Σ0.(declarations).
Local Notation o := #|mvp_originals D kn target md|.
Local Abbreviation mvp_copies_nil0 := (NestedMvpCtorTyping.mvp_copies_nil0 (ft:=ft) (hxf:=hxf) Σ0 kn target md) (only parsing).
Local Abbreviation mvp_copies_arity0 := (NestedMvpCtorTyping.mvp_copies_arity0 (ft:=ft) (hxf:=hxf) Σ0 kn target md) (only parsing).

End EnvOld.
Local Abbreviation mvp_copies_nil0 := (NestedMvpCtorTyping.mvp_copies_nil0 (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copies_arity0 := (NestedMvpCtorTyping.mvp_copies_arity0 (ft:=ft) (hxf:=hxf)) (only parsing).

End WithOrc1.
Local Abbreviation subst_rel_lift_shift := (NestedMvpCtorTyping.subst_rel_lift_shift) (only parsing).
Local Abbreviation subst_context_rel_lift_shift := (NestedMvpCtorTyping.subst_context_rel_lift_shift) (only parsing).
Local Abbreviation assumption_context_snoc := (NestedMvpCtorTyping.assumption_context_snoc) (only parsing).
Local Abbreviation mvp_rel_inst_check_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_sound) (only parsing).
Local Abbreviation mvp_rel_inst_check_at_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_at_sound) (only parsing).
Local Abbreviation mvp_rel_inst_check_loc_sound := (NestedMvpCtorTyping.mvp_rel_inst_check_loc_sound) (only parsing).
Local Abbreviation ctx_inst_rels := (NestedMvpCtorTyping.ctx_inst_rels) (only parsing).
Local Abbreviation ctx_inst_params := (NestedMvpCtorTyping.ctx_inst_params) (only parsing).
Local Abbreviation All2_nth_sig := (NestedMvpCtorTyping.All2_nth_sig) (only parsing).
Local Abbreviation sorts_local_ctx_nth := (NestedMvpCtorTyping.sorts_local_ctx_nth) (only parsing).
Local Abbreviation assumption_fields_none := (NestedMvpCtorTyping.assumption_fields_none) (only parsing).
Local Abbreviation nondep_fields_assumption := (NestedMvpCtorTyping.nondep_fields_assumption) (only parsing).
Local Abbreviation repeat_order_prefix := (NestedMvpCtorTyping.repeat_order_prefix) (only parsing).
Local Abbreviation mvp_occ_sorts_nth := (NestedMvpCtorTyping.mvp_occ_sorts_nth) (only parsing).
Local Abbreviation lift_typing_retype := (NestedMvpCtorTyping.lift_typing_retype) (only parsing).
Local Abbreviation relevance_sort_of_product := (NestedMvpCtorTyping.relevance_sort_of_product) (only parsing).
Local Abbreviation mvp_lt_le_false := (NestedMvpCtorTyping.mvp_lt_le_false) (only parsing).
Local Abbreviation mvp_snoc_ge := (NestedMvpCtorTyping.mvp_snoc_ge) (only parsing).
Local Abbreviation mvp_snoc_gt := (NestedMvpCtorTyping.mvp_snoc_gt) (only parsing).
Local Abbreviation mvp_inv_snoc := (NestedMvpCtorTyping.mvp_inv_snoc) (only parsing).
Local Abbreviation copy_nb := (NestedMvpCtorTyping.copy_nb) (only parsing).
Local Abbreviation copy_nb_snoc := (NestedMvpCtorTyping.copy_nb_snoc) (only parsing).
Local Abbreviation lift_typing_resort := (NestedMvpCtorTyping.lift_typing_resort) (only parsing).
Local Abbreviation lift_typing_retype_inst := (NestedMvpCtorTyping.lift_typing_retype_inst) (only parsing).
Local Abbreviation lift_TermTyp_map := (NestedMvpCtorTyping.lift_TermTyp_map) (only parsing).
Local Abbreviation mvp_inst_sorts_rev := (NestedMvpCtorTyping.mvp_inst_sorts_rev) (only parsing).
Local Abbreviation mono_wf_ext_wk := (NestedMvpCtorTyping.mono_wf_ext_wk) (only parsing).
Local Abbreviation mono_typing_transfer := (NestedMvpCtorTyping.mono_typing_transfer) (only parsing).
Local Abbreviation mono_complete_typing := (NestedMvpCtorTyping.mono_complete_typing) (only parsing).
Local Abbreviation poly_complete_typing := (NestedMvpCtorTyping.poly_complete_typing) (only parsing).
Local Abbreviation subslet_sorts := (NestedMvpCtorTyping.subslet_sorts) (only parsing).
Local Abbreviation subslet_closed := (NestedMvpCtorTyping.subslet_closed) (only parsing).
Local Abbreviation mvp_params_at_nth := (NestedMvpCtorTyping.mvp_params_at_nth) (only parsing).
Local Abbreviation subst_params_at_lift := (NestedMvpCtorTyping.subst_params_at_lift) (only parsing).
Local Abbreviation mvp_copy_indices_context := (NestedMvpCtorTyping.mvp_copy_indices_context) (only parsing).
Local Abbreviation rev_lift_context_nth := (NestedMvpCtorTyping.rev_lift_context_nth) (only parsing).
Local Abbreviation rev_subst_context_nth := (NestedMvpCtorTyping.rev_subst_context_nth) (only parsing).
Local Abbreviation mvp_key_indices_nth := (NestedMvpCtorTyping.mvp_key_indices_nth) (only parsing).
Local Abbreviation mvp_key_indices_length := (NestedMvpCtorTyping.mvp_key_indices_length) (only parsing).
Local Abbreviation mvp_key_indices_assumptions := (NestedMvpCtorTyping.mvp_key_indices_assumptions) (only parsing).
Local Abbreviation closed_ctx_subst := (NestedMvpCtorTyping.closed_ctx_subst) (only parsing).
Local Abbreviation closedn_ctx_rev_nth := (NestedMvpCtorTyping.closedn_ctx_rev_nth) (only parsing).
Local Abbreviation closed_tele_subst := (NestedMvpCtorTyping.closed_tele_subst) (only parsing).
Local Abbreviation closed_tele_subst_k := (NestedMvpCtorTyping.closed_tele_subst_k) (only parsing).
Local Abbreviation closedn_ctx_rev_nth_k := (NestedMvpCtorTyping.closedn_ctx_rev_nth_k) (only parsing).
Local Abbreviation params_tele_lift := (NestedMvpCtorTyping.params_tele_lift) (only parsing).
Local Abbreviation ctx_inst_closed_prefix := (NestedMvpCtorTyping.ctx_inst_closed_prefix) (only parsing).
Local Abbreviation All2_map_mapi_rec := (NestedMvpCtorTyping.All2_map_mapi_rec) (only parsing).
Local Abbreviation All2_map_mapi := (NestedMvpCtorTyping.All2_map_mapi) (only parsing).
Local Abbreviation All2_map_seq := (NestedMvpCtorTyping.All2_map_seq) (only parsing).
Local Abbreviation ctx_inst_in_typed := (NestedMvpCtorTyping.ctx_inst_in_typed) (only parsing).
Local Abbreviation ctx_inst_forallb := (NestedMvpCtorTyping.ctx_inst_forallb) (only parsing).
Local Abbreviation mvp_univ_lift := (NestedMvpCtorTyping.mvp_univ_lift) (only parsing).
Local Abbreviation mvp_sort_lift_univ := (NestedMvpCtorTyping.mvp_sort_lift_univ) (only parsing).
Local Abbreviation mvp_sort_lift_relevance := (NestedMvpCtorTyping.mvp_sort_lift_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_relevance := (NestedMvpCtorTyping.mvp_cap_sort_relevance) (only parsing).
Local Abbreviation mvp_cap_sort_t_relevance := (NestedMvpCtorTyping.mvp_cap_sort_t_relevance) (only parsing).
Local Abbreviation leq_universe_sup_lub := (NestedMvpCtorTyping.leq_universe_sup_lub) (only parsing).
Local Abbreviation leq_universe_sup_pi := (NestedMvpCtorTyping.leq_universe_sup_pi) (only parsing).
Local Abbreviation mvp_univ_lift_le := (NestedMvpCtorTyping.mvp_univ_lift_le) (only parsing).
Local Abbreviation mvp_univ_lift_cap := (NestedMvpCtorTyping.mvp_univ_lift_cap) (only parsing).
Local Abbreviation mvp_univ_lift_lub := (NestedMvpCtorTyping.mvp_univ_lift_lub) (only parsing).
Local Abbreviation mvp_univ_lift_mon := (NestedMvpCtorTyping.mvp_univ_lift_mon) (only parsing).
Local Abbreviation mvp_univ_lift_pi := (NestedMvpCtorTyping.mvp_univ_lift_pi) (only parsing).
Local Abbreviation mvp_sort_lift_le := (NestedMvpCtorTyping.mvp_sort_lift_le) (only parsing).
Local Abbreviation mvp_sort_lift_cap := (NestedMvpCtorTyping.mvp_sort_lift_cap) (only parsing).
Local Abbreviation mvp_sort_lift_lub := (NestedMvpCtorTyping.mvp_sort_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_mon := (NestedMvpCtorTyping.mvp_sort_lift_mon) (only parsing).
Local Abbreviation mvp_sort_lift_pi := (NestedMvpCtorTyping.mvp_sort_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_fixed := (NestedMvpCtorTyping.mvp_arg_smaller_lift_fixed) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_rec := (NestedMvpCtorTyping.mvp_arg_smaller_lift_rec) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_pi := (NestedMvpCtorTyping.mvp_arg_smaller_lift_pi) (only parsing).
Local Abbreviation mvp_arg_smaller_lift_lub := (NestedMvpCtorTyping.mvp_arg_smaller_lift_lub) (only parsing).
Local Abbreviation mvp_sort_lift_wf := (NestedMvpCtorTyping.mvp_sort_lift_wf) (only parsing).
Local Abbreviation mvp_lv_block_sub := (NestedMvpCtorTyping.mvp_lv_block_sub) (only parsing).
Local Abbreviation mvp_lv_block_declared := (NestedMvpCtorTyping.mvp_lv_block_declared) (only parsing).
Local Abbreviation mvp_varity := (NestedMvpCtorTyping.mvp_varity) (only parsing).
Local Abbreviation mvp_cvx_sound_copy_cv := (NestedMvpCtorTyping.mvp_cvx_sound_copy_cv) (only parsing).
Local Abbreviation mvp_cvx_sound_copy_cvy := (NestedMvpCtorTyping.mvp_cvx_sound_copy_cvy) (only parsing).
Local Abbreviation mvp_cvy_le_refl := (NestedMvpCtorTyping.mvp_cvy_le_refl) (only parsing).
Local Abbreviation mvp_blead_cvxb := (NestedMvpCtorTyping.mvp_blead_cvxb) (only parsing).
Local Abbreviation mvp_blead_cvxb_mono := (NestedMvpCtorTyping.mvp_blead_cvxb_mono) (only parsing).
Local Abbreviation mvp_blead_cvxb_cvy := (NestedMvpCtorTyping.mvp_blead_cvxb_cvy) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylr := (NestedMvpCtorTyping.mvp_beta_key_okb_wylr) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_of := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_of) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_inv := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_inv) (only parsing).
Local Abbreviation mvp_lic_sound_cvic := (NestedMvpCtorTyping.mvp_lic_sound_cvic) (only parsing).
Local Abbreviation mvp_lic_le_cvic := (NestedMvpCtorTyping.mvp_lic_le_cvic) (only parsing).
Local Abbreviation mvp_lsc_sound_lsc0 := (NestedMvpCtorTyping.mvp_lsc_sound_lsc0) (only parsing).
Local Abbreviation mvp_blead_gb_cvx := (NestedMvpCtorTyping.mvp_blead_gb_cvx) (only parsing).
Local Abbreviation mvp_beta_key_okb_wylx_g_of_x := (NestedMvpCtorTyping.mvp_beta_key_okb_wylx_g_of_x) (only parsing).
Local Abbreviation mvp_mt_original_body := (NestedMvpCtorTyping.mvp_mt_original_body) (only parsing).
Local Abbreviation mvp_mt_old_body := (NestedMvpCtorTyping.mvp_mt_old_body) (only parsing).
Local Abbreviation mvp_wf_source := (NestedMvpCtorTyping.mvp_wf_source) (only parsing).
Local Abbreviation mvp_lambda_body_typed := (NestedMvpCtorTyping.mvp_lambda_body_typed) (only parsing).
Local Abbreviation mvp_up_body_typed := (NestedMvpCtorTyping.mvp_up_body_typed) (only parsing).
Local Abbreviation mvp_strip_up_typed := (NestedMvpCtorTyping.mvp_strip_up_typed) (only parsing).
Local Abbreviation lookup_env_fresh := (NestedMvpCtorTyping.lookup_env_fresh) (only parsing).
Local Abbreviation mvp_swap_fixes := (NestedMvpCtorTyping.mvp_swap_fixes) (only parsing).
Local Abbreviation mvp_params_wf := (NestedMvpCtorTyping.mvp_params_wf) (only parsing).
Local Abbreviation mvp_params_closed := (NestedMvpCtorTyping.mvp_params_closed) (only parsing).
Local Abbreviation mvp_params_fixed := (NestedMvpCtorTyping.mvp_params_fixed) (only parsing).
Local Abbreviation mvp_params_assumption := (NestedMvpCtorTyping.mvp_params_assumption) (only parsing).
Local Abbreviation mvp_params_context := (NestedMvpCtorTyping.mvp_params_context) (only parsing).
Local Abbreviation mvp_block := (NestedMvpCtorTyping.mvp_block) (only parsing).
Local Abbreviation mvp_rename_fixes := (NestedMvpCtorTyping.mvp_rename_fixes) (only parsing).
Local Abbreviation mvp_indices_wf := (NestedMvpCtorTyping.mvp_indices_wf) (only parsing).
Local Abbreviation mvp_app_eq_len := (NestedMvpCtorTyping.mvp_app_eq_len) (only parsing).
Local Abbreviation mvp_indices_fixed_by := (NestedMvpCtorTyping.mvp_indices_fixed_by) (only parsing).
Local Abbreviation mvp_indices_fixed := (NestedMvpCtorTyping.mvp_indices_fixed) (only parsing).
Local Abbreviation mvp_npars_eq := (NestedMvpCtorTyping.mvp_npars_eq) (only parsing).
Local Abbreviation mvp_source_body := (NestedMvpCtorTyping.mvp_source_body) (only parsing).
Local Abbreviation mvp_swap_kn := (NestedMvpCtorTyping.mvp_swap_kn) (only parsing).
Local Abbreviation mvp_swap_to_target := (NestedMvpCtorTyping.mvp_swap_to_target) (only parsing).
Local Abbreviation mvp_lookup_target := (NestedMvpCtorTyping.mvp_lookup_target) (only parsing).
Local Abbreviation mvp_rename_base := (NestedMvpCtorTyping.mvp_rename_base) (only parsing).
Local Abbreviation mvp_fresh_target := (NestedMvpCtorTyping.mvp_fresh_target) (only parsing).
Local Abbreviation mvp_wf_ext_wk := (NestedMvpCtorTyping.mvp_wf_ext_wk) (only parsing).
Local Abbreviation mvp_sort_id := (NestedMvpCtorTyping.mvp_sort_id) (only parsing).
Local Abbreviation mvp_params_inst := (NestedMvpCtorTyping.mvp_params_inst) (only parsing).
Local Abbreviation mvp_indices_inst := (NestedMvpCtorTyping.mvp_indices_inst) (only parsing).
Local Abbreviation mvp_indices_closed := (NestedMvpCtorTyping.mvp_indices_closed) (only parsing).
Local Abbreviation mvp_consistent := (NestedMvpCtorTyping.mvp_consistent) (only parsing).
Local Abbreviation mvp_target_declared := (NestedMvpCtorTyping.mvp_target_declared) (only parsing).
Local Abbreviation mvp_params_len := (NestedMvpCtorTyping.mvp_params_len) (only parsing).
Local Abbreviation mvp_type_ind := (NestedMvpCtorTyping.mvp_type_ind) (only parsing).
Local Abbreviation mvp_type_iind := (NestedMvpCtorTyping.mvp_type_iind) (only parsing).
Local Abbreviation mvp_type_ind_old := (NestedMvpCtorTyping.mvp_type_ind_old) (only parsing).
Local Abbreviation mvp_type_iind_old := (NestedMvpCtorTyping.mvp_type_iind_old) (only parsing).
Local Abbreviation mvp_wf_sort_source := (NestedMvpCtorTyping.mvp_wf_sort_source) (only parsing).
Local Abbreviation mvp_fixes_target_kn := (NestedMvpCtorTyping.mvp_fixes_target_kn) (only parsing).
Local Abbreviation mvp_field_rename := (NestedMvpCtorTyping.mvp_field_rename) (only parsing).
Local Abbreviation mvp_params_app := (NestedMvpCtorTyping.mvp_params_app) (only parsing).
Local Abbreviation mvp_body_sort_wf := (NestedMvpCtorTyping.mvp_body_sort_wf) (only parsing).
Local Abbreviation mvp_params_wf_src := (NestedMvpCtorTyping.mvp_params_wf_src) (only parsing).
Local Abbreviation mvp_src_oki_sound := (NestedMvpCtorTyping.mvp_src_oki_sound) (only parsing).
Local Abbreviation mvp_concl_typed := (NestedMvpCtorTyping.mvp_concl_typed) (only parsing).
Local Abbreviation mvp_app_eq_len_r := (NestedMvpCtorTyping.mvp_app_eq_len_r) (only parsing).
Local Abbreviation mvp_cindices_rename := (NestedMvpCtorTyping.mvp_cindices_rename) (only parsing).
Local Abbreviation mvp_args_rename := (NestedMvpCtorTyping.mvp_args_rename) (only parsing).
Local Abbreviation mvp_leading_fields := (NestedMvpCtorTyping.mvp_leading_fields) (only parsing).
Local Abbreviation mvp_orig_sorts_lead := (NestedMvpCtorTyping.mvp_orig_sorts_lead) (only parsing).
Local Abbreviation mvp_orig_sort_relevance := (NestedMvpCtorTyping.mvp_orig_sort_relevance) (only parsing).
Local Abbreviation mvp_assumption_swap := (NestedMvpCtorTyping.mvp_assumption_swap) (only parsing).
Local Abbreviation mvp_original_fields_swap := (NestedMvpCtorTyping.mvp_original_fields_swap) (only parsing).
Local Abbreviation mvp_leading_fields_app := (NestedMvpCtorTyping.mvp_leading_fields_app) (only parsing).
Local Abbreviation mvp_fields_fields_length := (NestedMvpCtorTyping.mvp_fields_fields_length) (only parsing).
Local Abbreviation mvp_original_fields_length := (NestedMvpCtorTyping.mvp_original_fields_length) (only parsing).
Local Abbreviation mvp_original_fields_prefix := (NestedMvpCtorTyping.mvp_original_fields_prefix) (only parsing).
Local Abbreviation mvp_lead_wf_src := (NestedMvpCtorTyping.mvp_lead_wf_src) (only parsing).
Local Abbreviation mvp_prefix_eq := (NestedMvpCtorTyping.mvp_prefix_eq) (only parsing).
Local Abbreviation mvp_prefix_firstn := (NestedMvpCtorTyping.mvp_prefix_firstn) (only parsing).
Local Abbreviation mvp_prefix_cons := (NestedMvpCtorTyping.mvp_prefix_cons) (only parsing).
Local Abbreviation mvp_fix_inv := (NestedMvpCtorTyping.mvp_fix_inv) (only parsing).
Local Abbreviation mvp_fix_inv_cons := (NestedMvpCtorTyping.mvp_fix_inv_cons) (only parsing).
Local Abbreviation mvp_late_cv_sound0 := (NestedMvpCtorTyping.mvp_late_cv_sound0) (only parsing).
Local Abbreviation mvp_late_cv_sound := (NestedMvpCtorTyping.mvp_late_cv_sound) (only parsing).
Local Abbreviation mvp_late_cvb_sound := (NestedMvpCtorTyping.mvp_late_cvb_sound) (only parsing).
Local Abbreviation mvp_type_ind_src := (NestedMvpCtorTyping.mvp_type_ind_src) (only parsing).
Local Abbreviation mvp_type_iind_src := (NestedMvpCtorTyping.mvp_type_iind_src) (only parsing).
Local Abbreviation ctx_inst_weaken_typing := (NestedMvpCtorTyping.ctx_inst_weaken_typing) (only parsing).
Local Abbreviation wf_local_decl_universes := (NestedMvpCtorTyping.wf_local_decl_universes) (only parsing).
Local Abbreviation rev_lift_context_mapi := (NestedMvpCtorTyping.rev_lift_context_mapi) (only parsing).
Local Abbreviation mvp_key_levels := (NestedMvpCtorTyping.mvp_key_levels) (only parsing).
Local Abbreviation mvp_key_hue := (NestedMvpCtorTyping.mvp_key_hue) (only parsing).
Local Abbreviation mvp_reach_typed := (NestedMvpCtorTyping.mvp_reach_typed) (only parsing).
Local Abbreviation mvp_key_consistent := (NestedMvpCtorTyping.mvp_key_consistent) (only parsing).
Local Abbreviation mvp_xo_ctx_fixed := (NestedMvpCtorTyping.mvp_xo_ctx_fixed) (only parsing).
Local Abbreviation mvp_xo_sound := (NestedMvpCtorTyping.mvp_xo_sound) (only parsing).
Local Abbreviation ctx_inst_weaken_ctx := (NestedMvpCtorTyping.ctx_inst_weaken_ctx) (only parsing).
Local Abbreviation copy_nct_wf := (NestedMvpCtorTyping.copy_nct_wf) (only parsing).
Local Abbreviation mvp_ico := (NestedMvpCtorTyping.mvp_ico) (only parsing).
Local Abbreviation mvp_copy_field_g := (NestedMvpCtorTyping.mvp_copy_field_g) (only parsing).
Local Abbreviation mvp_copy_field_gb := (NestedMvpCtorTyping.mvp_copy_field_gb) (only parsing).
Local Abbreviation mvp_copy_constructor_g := (NestedMvpCtorTyping.mvp_copy_constructor_g) (only parsing).
Local Abbreviation mvp_copy_field_gt := (NestedMvpCtorTyping.mvp_copy_field_gt) (only parsing).
Local Abbreviation mvp_copy_field_gbt := (NestedMvpCtorTyping.mvp_copy_field_gbt) (only parsing).
Local Abbreviation mvp_copy_field_gft := (NestedMvpCtorTyping.mvp_copy_field_gft) (only parsing).
Local Abbreviation mvp_copy_field_gbft := (NestedMvpCtorTyping.mvp_copy_field_gbft) (only parsing).
Local Abbreviation mvp_copy_field_gbft_beta := (NestedMvpCtorTyping.mvp_copy_field_gbft_beta) (only parsing).
Local Abbreviation mvp_copy_constructor_gt := (NestedMvpCtorTyping.mvp_copy_constructor_gt) (only parsing).
Local Abbreviation mvp_copy_field_gt_syn := (NestedMvpCtorTyping.mvp_copy_field_gt_syn) (only parsing).
Local Abbreviation mvp_copy_field_gbt_syn := (NestedMvpCtorTyping.mvp_copy_field_gbt_syn) (only parsing).
Local Abbreviation mvp_copy_constructor_gt_syn := (NestedMvpCtorTyping.mvp_copy_constructor_gt_syn) (only parsing).
Local Abbreviation mvp_copy_sorts_sh_length := (NestedMvpCtorTyping.mvp_copy_sorts_sh_length) (only parsing).
Local Abbreviation mvp_copy_field_g_old := (NestedMvpCtorTyping.mvp_copy_field_g_old) (only parsing).
Local Abbreviation mvp_copy_constructor_g_old := (NestedMvpCtorTyping.mvp_copy_constructor_g_old) (only parsing).
Local Abbreviation copy_caps_ok := (NestedMvpCtorTyping.copy_caps_ok) (only parsing).
Local Abbreviation copy_caps_ok_ag := (NestedMvpCtorTyping.copy_caps_ok_ag) (only parsing).
Local Abbreviation copy_caps_len := (NestedMvpCtorTyping.copy_caps_len) (only parsing).
Local Abbreviation copy_cap_typed_ag := (NestedMvpCtorTyping.copy_cap_typed_ag) (only parsing).
Local Abbreviation copy_caps_wf_gen_ag := (NestedMvpCtorTyping.copy_caps_wf_gen_ag) (only parsing).
Local Abbreviation copy_caps_fixed_ag := (NestedMvpCtorTyping.copy_caps_fixed_ag) (only parsing).
Local Abbreviation copy_declared := (NestedMvpCtorTyping.copy_declared) (only parsing).
Local Abbreviation copy_icontainer_g := (NestedMvpCtorTyping.copy_icontainer_g) (only parsing).
Local Abbreviation copy_onI := (NestedMvpCtorTyping.copy_onI) (only parsing).
Local Abbreviation copy_params_closed := (NestedMvpCtorTyping.copy_params_closed) (only parsing).
Local Abbreviation copy_inst_typing := (NestedMvpCtorTyping.copy_inst_typing) (only parsing).
Local Abbreviation copy_swap_target := (NestedMvpCtorTyping.copy_swap_target) (only parsing).
Local Abbreviation copy_params_src := (NestedMvpCtorTyping.copy_params_src) (only parsing).
Local Abbreviation copy_closed_src := (NestedMvpCtorTyping.copy_closed_src) (only parsing).
Local Abbreviation copy_caps_wf_src_ag := (NestedMvpCtorTyping.copy_caps_wf_src_ag) (only parsing).
Local Abbreviation copy_caps_src_ag := (NestedMvpCtorTyping.copy_caps_src_ag) (only parsing).
Local Abbreviation copy_params_caps_wf0_ag := (NestedMvpCtorTyping.copy_params_caps_wf0_ag) (only parsing).
Local Abbreviation copy_closed_0 := (NestedMvpCtorTyping.copy_closed_0) (only parsing).
Local Abbreviation copy_iind_src := (NestedMvpCtorTyping.copy_iind_src) (only parsing).
Local Abbreviation copy_iind_src_w := (NestedMvpCtorTyping.copy_iind_src_w) (only parsing).
Local Abbreviation copy_clam_src_ag := (NestedMvpCtorTyping.copy_clam_src_ag) (only parsing).
Local Abbreviation mvp_lam_tele := (NestedMvpCtorTyping.mvp_lam_tele) (only parsing).
Local Abbreviation copy_map_context_app := (NestedMvpCtorTyping.copy_map_context_app) (only parsing).
Local Abbreviation copy_tele_eqb_sort := (NestedMvpCtorTyping.copy_tele_eqb_sort) (only parsing).
Local Abbreviation copy_tele_eq := (NestedMvpCtorTyping.copy_tele_eq) (only parsing).
Local Abbreviation copy_tele_ok := (NestedMvpCtorTyping.copy_tele_ok) (only parsing).
Local Abbreviation copy_dom_ok := (NestedMvpCtorTyping.copy_dom_ok) (only parsing).
Local Abbreviation copy_clamn_sort_inv := (NestedMvpCtorTyping.copy_clamn_sort_inv) (only parsing).
Local Abbreviation copy_clamn_src := (NestedMvpCtorTyping.copy_clamn_src) (only parsing).
Local Abbreviation mvp_lam_body_nolam_inj := (NestedMvpCtorTyping.mvp_lam_body_nolam_inj) (only parsing).
Local Abbreviation mvp_strip_ind_nolam := (NestedMvpCtorTyping.mvp_strip_ind_nolam) (only parsing).
Local Abbreviation mvp_strip_up_lift := (NestedMvpCtorTyping.mvp_strip_up_lift) (only parsing).
Local Abbreviation copy_closed_tele_lift := (NestedMvpCtorTyping.copy_closed_tele_lift) (only parsing).
Local Abbreviation copy_beta_args_all := (NestedMvpCtorTyping.copy_beta_args_all) (only parsing).
Local Abbreviation copy_existsb_sig := (NestedMvpCtorTyping.copy_existsb_sig) (only parsing).
Local Abbreviation copy_dom_rel := (NestedMvpCtorTyping.copy_dom_rel) (only parsing).
Local Abbreviation copy_dom_rel_cons := (NestedMvpCtorTyping.copy_dom_rel_cons) (only parsing).
Local Abbreviation up_strip_typed := (NestedMvpCtorTyping.up_strip_typed) (only parsing).
Local Abbreviation up_raise_typed := (NestedMvpCtorTyping.up_raise_typed) (only parsing).
Local Abbreviation copy_beta_fdoms_inv := (NestedMvpCtorTyping.copy_beta_fdoms_inv) (only parsing).
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed) (only parsing).
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp) (only parsing).
Local Abbreviation mvp_type_ind_mt0 := (NestedMvpCtorTyping.mvp_type_ind_mt0) (only parsing).
Local Abbreviation mvp_type_iind_mt0 := (NestedMvpCtorTyping.mvp_type_iind_mt0) (only parsing).
Local Abbreviation copy_args_all := (NestedMvpCtorTyping.copy_args_all) (only parsing).
Local Abbreviation copy_params_inst_wf := (NestedMvpCtorTyping.copy_params_inst_wf) (only parsing).
Local Abbreviation copy_params_inst_fixed := (NestedMvpCtorTyping.copy_params_inst_fixed) (only parsing).
Local Abbreviation copy_map_context_fixed_in := (NestedMvpCtorTyping.copy_map_context_fixed_in) (only parsing).
Local Abbreviation copy_param_in := (NestedMvpCtorTyping.copy_param_in) (only parsing).
Local Abbreviation copy_param_fixed := (NestedMvpCtorTyping.copy_param_fixed) (only parsing).
Local Abbreviation copy_wf_local_sort := (NestedMvpCtorTyping.copy_wf_local_sort) (only parsing).
Local Abbreviation copy_wf_local_prod_sort := (NestedMvpCtorTyping.copy_wf_local_prod_sort) (only parsing).
Local Abbreviation copy_param_sort_wf := (NestedMvpCtorTyping.copy_param_sort_wf) (only parsing).
Local Abbreviation copy_ptype_ok := (NestedMvpCtorTyping.copy_ptype_ok) (only parsing).
Local Abbreviation copy_ptype_ok_in := (NestedMvpCtorTyping.copy_ptype_ok_in) (only parsing).
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed) (only parsing).
Local Abbreviation copy_dtype_ok_of_typing := (NestedMvpCtorTyping.copy_dtype_ok_of_typing) (only parsing).
Local Abbreviation copy_dtype_ok := (NestedMvpCtorTyping.copy_dtype_ok) (only parsing).
Local Abbreviation copy_subslet_tgt_ag := (NestedMvpCtorTyping.copy_subslet_tgt_ag) (only parsing).
Local Abbreviation csl_length := (NestedMvpCtorTyping.csl_length) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_t_ag) (only parsing).
Local Abbreviation copy_key_sort_rel_t := (NestedMvpCtorTyping.copy_key_sort_rel_t) (only parsing).
Local Abbreviation copy_caps_app_ag := (NestedMvpCtorTyping.copy_caps_app_ag) (only parsing).
Local Abbreviation copy_univ_typing := (NestedMvpCtorTyping.copy_univ_typing) (only parsing).
Local Abbreviation copy_univ_inst := (NestedMvpCtorTyping.copy_univ_inst) (only parsing).
Local Abbreviation copy_ix_facts_x := (NestedMvpCtorTyping.copy_ix_facts_x) (only parsing).
Local Abbreviation copy_ix_facts := (NestedMvpCtorTyping.copy_ix_facts) (only parsing).
Local Abbreviation copy_indices_wf := (NestedMvpCtorTyping.copy_indices_wf) (only parsing).
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag) (only parsing).
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag) (only parsing).
Local Abbreviation copy_ref_typed_g_t_ag := (NestedMvpCtorTyping.copy_ref_typed_g_t_ag) (only parsing).
Local Abbreviation copy_classify_fixed := (NestedMvpCtorTyping.copy_classify_fixed) (only parsing).
Local Abbreviation prod_dom_rel := (NestedMvpCtorTyping.prod_dom_rel) (only parsing).
Local Abbreviation copy_classify_pi_shape := (NestedMvpCtorTyping.copy_classify_pi_shape) (only parsing).
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf) (only parsing).
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields) (only parsing).
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok) (only parsing).
Local Abbreviation mvp_beta_fdom_b := (NestedMvpCtorTyping.mvp_beta_fdom_b) (only parsing).
Local Abbreviation mvp_beta_fdl_b := (NestedMvpCtorTyping.mvp_beta_fdl_b) (only parsing).
Local Abbreviation mvp_beta_fdl_b_snoc := (NestedMvpCtorTyping.mvp_beta_fdl_b_snoc) (only parsing).
Local Abbreviation mvp_beta_fdl_b_length := (NestedMvpCtorTyping.mvp_beta_fdl_b_length) (only parsing).
Local Abbreviation mvp_beta_fdl_b_nb := (NestedMvpCtorTyping.mvp_beta_fdl_b_nb) (only parsing).
Local Abbreviation mvp_beta_fdl_b_len0 := (NestedMvpCtorTyping.mvp_beta_fdl_b_len0) (only parsing).
Local Abbreviation mvp_beta_fdl_b_gl := (NestedMvpCtorTyping.mvp_beta_fdl_b_gl) (only parsing).
Local Abbreviation copy_fields_length := (NestedMvpCtorTyping.copy_fields_length) (only parsing).
Local Abbreviation copy_fields_lead_t := (NestedMvpCtorTyping.copy_fields_lead_t) (only parsing).
Local Abbreviation copy_rev_mapi_vass := (NestedMvpCtorTyping.copy_rev_mapi_vass) (only parsing).
Local Abbreviation copy_fields_firstn_gb_t := (NestedMvpCtorTyping.copy_fields_firstn_gb_t) (only parsing).
Local Abbreviation copy_slead_instd := (NestedMvpCtorTyping.copy_slead_instd) (only parsing).
Local Abbreviation copy_slead_instb := (NestedMvpCtorTyping.copy_slead_instb) (only parsing).
Local Abbreviation csf_length := (NestedMvpCtorTyping.csf_length) (only parsing).
Local Abbreviation copy_fields_firstn_gbf := (NestedMvpCtorTyping.copy_fields_firstn_gbf) (only parsing).
Local Abbreviation copy_fields_lead_f := (NestedMvpCtorTyping.copy_fields_lead_f) (only parsing).
Local Abbreviation copy_key_sort_wf_g_ag := (NestedMvpCtorTyping.copy_key_sort_wf_g_ag) (only parsing).
Local Abbreviation copy_key_sort_rel := (NestedMvpCtorTyping.copy_key_sort_rel) (only parsing).
Local Abbreviation copy_ref_typed_g_ag := (NestedMvpCtorTyping.copy_ref_typed_g_ag) (only parsing).
Local Abbreviation copy_born_ok := (NestedMvpCtorTyping.copy_born_ok) (only parsing).
Local Abbreviation copy_fields_lead := (NestedMvpCtorTyping.copy_fields_lead) (only parsing).
Local Abbreviation copy_fields_firstn_gb := (NestedMvpCtorTyping.copy_fields_firstn_gb) (only parsing).
Local Abbreviation copy_arity_wf_g := (NestedMvpCtorTyping.copy_arity_wf_g) (only parsing).
Local Abbreviation copy_cap_typed := (NestedMvpCtorTyping.copy_cap_typed) (only parsing).
Local Abbreviation copy_caps_app := (NestedMvpCtorTyping.copy_caps_app) (only parsing).
Local Abbreviation copy_caps_closed := (NestedMvpCtorTyping.copy_caps_closed) (only parsing).
Local Abbreviation copy_caps_closedb := (NestedMvpCtorTyping.copy_caps_closedb) (only parsing).
Local Abbreviation copy_caps_fixed := (NestedMvpCtorTyping.copy_caps_fixed) (only parsing).
Local Abbreviation copy_caps_src := (NestedMvpCtorTyping.copy_caps_src) (only parsing).
Local Abbreviation copy_caps_wf0 := (NestedMvpCtorTyping.copy_caps_wf0) (only parsing).
Local Abbreviation copy_caps_wf_gen := (NestedMvpCtorTyping.copy_caps_wf_gen) (only parsing).
Local Abbreviation copy_caps_wf_src := (NestedMvpCtorTyping.copy_caps_wf_src) (only parsing).
Local Abbreviation copy_clam_src := (NestedMvpCtorTyping.copy_clam_src) (only parsing).
Local Abbreviation copy_key_sort_wf_g := (NestedMvpCtorTyping.copy_key_sort_wf_g) (only parsing).
Local Abbreviation copy_key_sort_wf_g_t := (NestedMvpCtorTyping.copy_key_sort_wf_g_t) (only parsing).
Local Abbreviation copy_params_caps_wf0 := (NestedMvpCtorTyping.copy_params_caps_wf0) (only parsing).
Local Abbreviation copy_ref_typed_g := (NestedMvpCtorTyping.copy_ref_typed_g) (only parsing).
Local Abbreviation copy_ref_typed_g_t := (NestedMvpCtorTyping.copy_ref_typed_g_t) (only parsing).
Local Abbreviation copy_target_tele := (NestedMvpCtorTyping.copy_target_tele) (only parsing).
Local Abbreviation copy_icontainer := (NestedMvpCtorTyping.copy_icontainer) (only parsing).
Local Abbreviation copy_cpb_old := (NestedMvpCtorTyping.copy_cpb_old) (only parsing).
Local Abbreviation copy_key_sort_wf := (NestedMvpCtorTyping.copy_key_sort_wf) (only parsing).
Local Abbreviation copy_arity_wf := (NestedMvpCtorTyping.copy_arity_wf) (only parsing).
Local Abbreviation copy_body_ishape := (NestedMvpCtorTyping.copy_body_ishape) (only parsing).
Local Abbreviation copy_field_conv := (NestedMvpCtorTyping.copy_field_conv) (only parsing).
Local Abbreviation copy_constructor_rel := (NestedMvpCtorTyping.copy_constructor_rel) (only parsing).
Local Abbreviation mvp_copy_capb_kx := (NestedMvpCtorTyping.mvp_copy_capb_kx) (only parsing).
Local Abbreviation mvp_beta_key_okb_wyl_true_of := (NestedMvpCtorTyping.mvp_beta_key_okb_wyl_true_of) (only parsing).
Local Abbreviation mvp_copy_hyps := (NestedMvpCtorTyping.mvp_copy_hyps) (only parsing).
Local Abbreviation mvp_copy_arity_wf_caps := (NestedMvpCtorTyping.mvp_copy_arity_wf_caps) (only parsing).
Local Abbreviation mvp_copy_sort_wf := (NestedMvpCtorTyping.mvp_copy_sort_wf) (only parsing).
Local Abbreviation mvp_copies_nil0 := (NestedMvpCtorTyping.mvp_copies_nil0) (only parsing).
Local Abbreviation mvp_copies_arity0 := (NestedMvpCtorTyping.mvp_copies_arity0) (only parsing).

(** Run 117 (T3): the index oracle of the gate, [mvp_copy_cv], is found
    automatically where a lemma is parametric in it. *)
#[export] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cv _)) => (eapply mvp_cvx_sound_copy_cv; eassumption) : typeclass_instances.
(** Run 118 (D117-2): likewise for the lead oracle of the gate, [mvp_copy_cvy]. *)
#[export] Hint Extern 0 (mvp_cvx_sound _ (mvp_copy_cvy _)) => (eapply mvp_cvx_sound_copy_cvy; eassumption) : typeclass_instances.
#[export] Hint Extern 0 (mvp_cvy_le _ (mvp_copy_cvy _)) => (exact (mvp_cvy_le_refl _)) : typeclass_instances.
(** Run 119 (D118-4, D118-6): likewise for the lead check at an oracle
    and for the strict late-field check of the gate. *)
#[export] Hint Extern 0 (mvp_lic_sound _ (mvp_lead_cvic _ _)) => (eapply mvp_lic_sound_cvic; first [eassumption|typeclasses eauto]) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lic_le _ (mvp_lead_cvic _ _)) => (apply mvp_lic_le_cvic; typeclasses eauto) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lsc_sound _ (mvp_lsc0 _)) => (exact (mvp_lsc_sound_lsc0 _)) : typeclass_instances.
#[export] Hint Extern 0 (mvp_lsc_le _ (mvp_lsc0 _)) => (exact (mvp_lsc_le_refl _)) : typeclass_instances.
