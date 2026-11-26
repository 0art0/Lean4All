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

(** G6: a β-reduced lambda key field, checked by [mvp_beta_redb], is a
    product of closed checked domains over a target body. *)
Lemma mvp_closed_typed_target (wfΣt : wf Σt.1) Γ B s : Σ ;;; [] |- B : tSort s -> closedn 0 B ->
  wf_local Σt Γ -> Σt ;;; Γ |- B : tSort s.
Proof.
  intros ht hcl hw.
  have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; [] |- B : tSort s.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf in h5. cbn in h5.
  have hw' : wf_local Σt ([] ,,, Γ) by rewrite app_context_nil_l.
  have h6 := weakening Σt [] Γ _ _ wfΣt hw' h5.
  rewrite app_context_nil_l (lift_closed _ _ _ hcl) in h6. exact (h6 _).
Qed.

(** Run 14 (X): the same for a closed term at a closed type. *)
Lemma mvp_closed_typed_target_ty (wfΣt : wf Σt.1) Γ x A : Σ ;;; [] |- x : A -> closedn 0 x -> closedn 0 A ->
  wf_local Σt Γ -> Σt ;;; Γ |- x : A.
Proof.
  intros ht hcx hcA hw.
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; [] |- x : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfA in h5. cbn in h5.
  have hw' : wf_local Σt ([] ,,, Γ) by rewrite app_context_nil_l.
  have h6 := weakening Σt [] Γ _ _ wfΣt hw' h5.
  rewrite app_context_nil_l (lift_closed _ _ _ hcx) (lift_closed _ _ _ hcA) in h6. exact (h6 _).
Qed.

(** Run 14 (X): an argument accepted by the closed-argument oracle is typed
    at its domain in every well-formed target context. *)
Lemma mvp_xokb_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) fd :
  forall Γ x A, wf_local Σt Γ -> mvp_beta_xok ue D fd x A = true -> Σt ;;; Γ |- x : A.
Proof.
  intros Γ x A hw. destruct fd as [l|]; [|discriminate]. cbn [mvp_beta_xok]. rewrite /mvp_xokb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcx] _] hcA] hck] _].
  have ht0 : Σ ;;; [] |- x : A.
  { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] x _ hck localenv_nil (mvp_ufreeb_wf Σ ue x hue hfree)). }
  exact (mvp_closed_typed_target_ty wfΣt Γ x A ht0 hcx hcA hw).
Qed.
Local Abbreviation mvp_xo_ctx_fixed := (NestedMvpCtorTyping.mvp_xo_ctx_fixed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn ftg) (only parsing).

Lemma mvp_xoko_typed_target ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) Γ doms x A :
  wf_local Σt Γ ->
  (forall i B, nth_error doms i = Some B -> closedn 0 B -> Σt ;;; Γ |- tRel i : B) ->
  mvp_xoko D ue doms x A = true -> Σt ;;; Γ |- x : A.
Proof.
  intros hw hinv h.
  destruct (mvp_xoko_typed Σ wfΣ0 D (fun _ => eq_refl) ue hue doms x A h)
    as (n & Γ0 & x0 & em & eb & -> & hcx & hwfu & _ & _ & _ & hcA & _ & hw0 & ht & _ & _).
  have hfix := mvp_xo_ctx_fixed Γ0 hw0 eb.
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; Γ0 |- x0 : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfA hfix in h5.
  have hcl : forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None.
  { intros d hd. split; [|exact (eb d hd)]. apply (mvp_wfu_closed 0).
    move: hwfu => /forallb_forall hwfu. apply hwfu. rewrite -em. exact (in_map decl_type _ _ hd). }
  apply (mvp_xo_subst_typed Σt wfΣt Γ Γ0 n x0 A h5 hcx hcA hcl hw).
  intros i d hn. apply hinv; [|exact (proj1 (hcl d (nth_error_In _ _ hn)))].
  have e : nth_error (skipn n doms) i = Some d.(decl_type) by rewrite -em nth_error_map hn.
  rewrite nth_error_skipn in e. exact e.
Qed.
Local Abbreviation mvp_xo_sound := (NestedMvpCtorTyping.mvp_xo_sound (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps) (only parsing).

Lemma mvp_xoko_sound ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) : mvp_xo_sound (mvp_xoko D ue).
Proof. intros wfΣt Γ doms x A hw hinv h. exact (mvp_xoko_typed_target ue hue wfΣt Γ doms x A hw hinv h). Qed.

Lemma mvp_xs_typed_target (wfΣt : wf Σt.1) Γ Γ0 σ x0 A :
  Σ ;;; Γ0 |- x0 : A -> wf_local Σ Γ0 -> closedn #|Γ0| x0 -> closedn 0 A ->
  (forall d, In d Γ0 -> closedn 0 d.(decl_type) /\ d.(decl_body) = None) ->
  wf_local Σt Γ -> All2 (fun a d => Σt ;;; Γ |- a : d.(decl_type)) σ Γ0 ->
  Σt ;;; Γ |- subst σ 0 x0 : A.
Proof.
  intros ht hw0 hcx hcA hcl hw hσ.
  have hfix := mvp_xo_ctx_fixed Γ0 hw0 (fun d hd => proj2 (hcl d hd)).
  have [hf hfA] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
  have h2 : Σs ;;; Γ0 |- x0 : A.
  { exact (weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfA hfix in h5.
  exact (mvp_xs_subst_typed Σt wfΣt Γ Γ0 σ x0 A h5 hcx hcA hcl hw hσ).
Qed.

Lemma mvp_beta_red_typed ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) t :
  forall Ξ s, mvp_beta_redb ue D target md #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, Ξ) -> Σt ;;; md.(ind_params) ,,, Ξ |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, Ξ) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, (vass na sA t1 :: Ξ)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rewrite es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [hm hu] hp] hb].
    destruct ind as [mind i]. cbn in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ| by move: hp; case: eqb_spec.
    subst mind ui args.
    destruct (nth_error md.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    move: hb => /andP [hsb hi].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    rewrite -es.
    have hc := mvp_mt_original_body _ _ e.
    change (mvp_instance md) with uabs.
    apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ e) |exact hw].
    transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ e)|by destruct (ind_indices b)].
Qed.

(** Run 9, stage 3 (ML1): the same for a reduct ending in a reference to a
    copy of the compiled block ([mvp_beta_redcb]).
    Run 119 (D118-2): stated at a reference block [mtb] whose bodies agree
    with the generic block in sort and indices ([hmtb]); the statement at
    [mvp_compile] is the instance at [mvp_mt_old_body], below. *)
Lemma mvp_beta_redc_typed_mt (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) t :
  forall Ξ s, mvp_beta_redcb_mt ue D target md mtb #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, Ξ) -> Σt ;;; md.(ind_params) ,,, Ξ |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn [mvp_beta_redcb_mt] in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, Ξ) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, (vass na sA t1 :: Ξ)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rewrite es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [/andP [/andP [hm hu] hp] hj] hfs] hb].
    destruct ind as [mind i]. cbn [inductive_mind inductive_ind] in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ| by move: hp; case: eqb_spec.
    subst mind ui args.
    destruct (nth_error mtb.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    have [bm [em' [esb' eib']]] := hmtb _ _ e. rewrite -esb' -eib' in hb. clear e esb' eib' b. rename bm into b, em' into e.
    move: hb => /andP [hsb hi].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    have hws : wf_sort Σ (ind_sort b).
    { rewrite es. have hwu := mvp_ufreeb_wf Σ ue (tSort s0) hue hfs. cbn in hwu. now apply/wf_sort_reflect. }
    rewrite -es. change (mvp_instance md) with uabs.
    apply (mvp_type_ind Ξ i _ e); [by destruct (ind_indices b)|exact hws|exact hw].
Qed.

(** Run 11 (C4): the same for a reduct ending in a reference to an
    indexed copy at variables of the capture telescope
    ([mvp_beta_redccb]); the reduct is typed after the captures and the
    binders [Ξ] (earlier fields and products of the reduct). *)
Lemma mvp_beta_redcc_typed_mt (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) (wfΣt : wf Σt.1) caps t :
  forall Ξ s, mvp_beta_redccb_mt ue D target md mtb caps #|Ξ| t s ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ nested_binders_context caps)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) |- t : tSort s.
Proof.
  induction t; intros Ξ s0 h hw; cbn [mvp_beta_redccb_mt] in h; try discriminate.
  - move: h => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    have ht0 : Σ ;;; [] |- t1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] t1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue t1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ nested_binders_context caps)) (j_vass_s na t1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA t1 :: Ξ) ++ nested_binders_context caps))
      by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' := IHt2 (vass na sA t1 :: Ξ) sB hT hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec. rewrite es. apply type_Prod; [exact hlX|exact hT'].
  - move: h => /andP [/andP [/andP [/andP [hm hu] hj] hfs] hb].
    destruct ind as [mind i]. cbn [inductive_mind inductive_ind] in hm, hb |- *.
    have em : mind = target by move: hm; case: eqb_spec.
    have eu : ui = mvp_instance md by move: hu; case: eqb_spec.
    subst mind ui.
    destruct (nth_error mtb.(ind_bodies) i) as [b|] eqn:e; [|discriminate].
    have [bm [em' [esb' eib']]] := hmtb _ _ e. rewrite -esb' -eib' in hb. clear e esb' eib' b. rename bm into b, em' into e.
    move: hb => /andP [/andP [hsb hp] hc].
    have es : ind_sort b = s0 by move: hsb; case: eqb_spec.
    have el : #|Ξ| + #|caps| = #|Ξ ++ nested_binders_context caps|
      by rewrite length_app /nested_binders_context List.length_rev length_map.
    rewrite el in hp hc.
    have ep : args = mvp_params_at #|md.(ind_params)| #|Ξ ++ nested_binders_context caps| ++ skipn #|md.(ind_params)| args
      by move: hp; case: eqb_spec.
    rewrite ep.
    have hws : wf_sort Σ (ind_sort b).
    { rewrite es. have hwu := mvp_ufreeb_wf Σ ue (tSort s0) hue hfs. cbn in hwu. now apply/wf_sort_reflect. }
    have eC : md.(ind_params) ,,, (Ξ ++ nested_binders_context caps) = (md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ
      by rewrite /app_context app_assoc.
    have hw2 : wf_local Σt ((md.(ind_params) ,,, nested_binders_context caps) ,,, Ξ) by rewrite -eC.
    have hci := mvp_rel_inst_check_at_sound Σt _ Ξ _ _ hw2 hc.
    rewrite -eC in hci.
    rewrite -es. change (mvp_instance md) with uabs.
    apply (mvp_type_iind (Ξ ++ nested_binders_context caps) i _ _ e hws hw). exact hci.
Qed.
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

Lemma copy_caps_wf_tgt_ag (wfΣt : wf Σt.1) Γ : wf_local Σt Γ -> wf_local Σt (Γ ,,, Γc).
Proof. apply copy_caps_wf_gen_ag. intros Γ0 B s ht hcl hw. exact (mvp_closed_typed_target wfΣt _ _ _ ht hcl hw). Qed.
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

(** The body of a lambda telescope key argument in the target
    environment, over its telescope. *)
Lemma copy_clamn_tgt_ag a p : mvp_clamn_arg_mb ue D target md caps ui a p = true ->
  ∑ bdy sT j bd idx,
    (mvp_lam_body #|mvp_lam_tele a| a = Some bdy) ×
    (mvp_strip_up bdy = tInd (mkInd target j) (mvp_instance md)
       (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)) ×
    (mvp_tele_sort (p.(decl_type)@[ui]) = Some sT) ×
    (match mvp_up_src bdy with Some b => b | None => sT end = bd.(ind_sort)) ×
    All (fun d => (d.(decl_body) = None) × closedn 0 d.(decl_type)) (mvp_lam_tele a) ×
    Σt ;;; md.(ind_params) ,,, (mvp_lam_tele a ++ Γc) |-
      tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx) : tSort bd.(ind_sort).
Proof.
  rewrite /mvp_clamn_arg_mb => hc. apply mvp_clamn_mbP in hc.
  destruct (copy_clamn_src [] a _ hc copy_params_caps_wf0_ag copy_caps_src_ag) as (_ & _ & _ & bdy & sT & j & bd & idx & hbody & hstrip & hsort & hsrc0 & hctx & hall & hfm & hI).
  rewrite app_nil_r in hstrip, hI. cbn [app] in hI.
  exists bdy, sT, j, bd, idx. repeat split; try assumption.
  have h := mvp_typing_swap _ _ _ hI.
  have hpars : map rn (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|)) = mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|).
  { rw /mvp_params_at map_map. reflexivity. }
  have ec : nested_map_context sw (mvp_lam_tele a ++ Γc) = mvp_lam_tele a ++ Γc.
  { rewrite copy_map_context_app hctx copy_caps_fixed_ag. reflexivity. }
  rewrite mvp_params_app ec in h.
  cbn [nested_map_names] in h. rewrite /nested_map_inductive /= map_app mvp_swap_kn hpars hfm in h.
  exact h.
Qed.

Lemma copy_arg_src_ag a p : mvp_arg_r9_capb ue D target md caps ui a p = true ->
  rn (rn a) = a × closedn 0 (p.(decl_type)@[ui]) × Σs ;;; md.(ind_params) ,,, Γc |- rn a : p.(decl_type)@[ui].
Proof.
  rw /mvp_arg_r9_capb. destruct (mvp_par_arg_okb ue D md caps ui a p) eqn:hpar0.
  { (* gate gap (d2): a parameter variable of the block *)
    intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ hpar0) as (i & d & T' & -> & hn & et & hcT & _).
    split; [reflexivity|split; [exact hcT|]].
    cbn [nested_map_names].
    have hnth : nth_error (md.(ind_params) ,,, Γc) (#|caps| + i) = Some d.
    { rw /app_context nth_error_app_ge; [rw copy_caps_len; lia|].
      rw copy_caps_len. replace (#|caps| + i - #|caps|) with i by lia. exact hn. }
    have h := type_Rel Σs _ _ _ copy_caps_src_ag hnth.
    have hcl' : closedn 0 d.(decl_type) by rw et; exact hcT.
    have e := lift_closed (S (#|caps| + i)) 0 _ hcl'. rw e in h. rw -et. exact h. }
  rewrite orb_false_r.
  destruct (mvp_up_arg_okb ue D ui a p) eqn:hup0.
  { (* E2 stage 1b: a closed key argument with lifts *)
    intros _. destruct (mvp_up_arg_okb_inv _ _ _ _ _ hup0) as (L & eL & hcu & hlv & hca & hcT & hck).
    have hL : LevelSet.Subset L (global_ext_levels Σ).
    { have h := hue. rewrite eL in h. exact h. }
    have ht : Σ ;;; [] |- a : p.(decl_type)@[ui].
    { exact (mvp_check_up_sound Σ (hup := hup) L [] a _ hL hck hlv localenv_nil). }
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
    rw hf. split; [exact hf|split; [exact hcT|]].
    exact (copy_closed_src _ _ _ ht hca hcT copy_caps_src_ag). }
  rewrite orb_false_r.
  destruct (mvp_clamn_arg_mb ue D target md caps ui a p) eqn:hcn0.
  { (* G7c-3: a lambda telescope key argument *)
    intros _. move: hcn0. rewrite /mvp_clamn_arg_mb => hc. apply mvp_clamn_mbP in hc.
    destruct (copy_clamn_src [] a _ hc copy_params_caps_wf0_ag copy_caps_src_ag) as (h1 & h2 & h3 & _).
    split; [exact h1|split; [exact h2|exact h3]]. }
  rewrite orb_false_r.
  destruct (mvp_clam_arg_mb ue D target md caps ui a p) eqn:hcl0.
  { (* G7c-1: a lambda key argument whose body is the block at index
       arguments over the captures and the binder *)
    intros _.
    destruct (copy_clam_src_ag _ _ hcl0) as (na & na' & sA & j & bd & A & idx & -> & ep & hrel & hca & hfA & hfm & hA0 & hr & hb & hI).
    set (b := bd.(ind_sort)) in *.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| (S #|caps|)) = mvp_params_at #|md.(ind_params)| (S #|caps|).
    { rw /mvp_params_at map_map. reflexivity. }
    have ea : rn (tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx))) =
      tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ idx)).
    { cbn [nested_map_names]. rw hfA /nested_map_inductive /= copy_swap_target map_app hpars hfm. reflexivity. }
    rw ea. split.
    { cbn [nested_map_names]. rw hfA /nested_map_inductive /= mvp_swap_kn map_app hpars hfm. reflexivity. }
    split; [by rw ep /= hca|].
    have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
    have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σs (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
    { intros nb e. split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
    have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σs (md.(ind_params) ,,, (vass nb sA A :: Γc)).
    { intros nb e. apply localenv_cons_abs; [exact copy_caps_src_ag|exact (hlA nb e)]. }
    have hwfb : wf_sort Σs b by exact (mvp_wf_sort_source _ _ _ hI).
    have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σs ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
    { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwfb]. }
    have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σs ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
    { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
    rw ep. eapply type_Conv.
    - eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
    - exact (hP na' hrel).
    - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
      constructor; first [reflexivity | exact (eq_sym hrel) | idtac]. }
  rewrite orb_false_r.
  destruct (mvp_cdirect_arg_mb ue D target md caps ui a p) eqn:hcd.
  { (* G7b-2: an original body at index arguments over the captures *)
    intros _. destruct (mvp_cdirect_arg_mb_inv _ _ _ _ _ _ _ _ hcd) as (j & b & idx & -> & hb & e & hix & hck).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    have hu : forallb (wf_universes Σ) idx.
    { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ hf].
      exact (mvp_ufreeb_wf Σ ue t hue hf). }
    have hwI : wf_local Σ (md.(ind_params) ,,, Γc ,,, lift_context #|Γc| 0 b.(ind_indices)).
    { exact (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0) (mvp_indices_wf _ _ hb) copy_params_caps_wf0_ag). }
    have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { rewrite forallb_rev -copy_caps_len. have h := wf_local_decl_universes Σ wfΣ0 _ hwI.
      rewrite /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
    have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (md.(ind_params) ,,, Γc) idx
      (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) _ _ _ hck
        copy_params_caps_wf0_ag hu huΔ). }
    have ci1 : ctx_inst (typing Σ) (md.(ind_params) ,,, Γc) idx (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
    have hfix : forallb (fun t => rn t == t) idx.
    { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
      have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
    have hfm : map rn idx = idx.
    { rewrite -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
    have ci2 : ctx_inst (typing Σs) (md.(ind_params) ,,, Γc) idx (List.rev (lift_context #|caps| 0 b.(ind_indices))).
    { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
    have hI : Σs ;;; md.(ind_params) ,,, Γc |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Γc| ++ idx) : tSort b.(ind_sort).
    { apply (mvp_type_iind_src Γc j b idx hb copy_caps_src_ag).
      rewrite (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)) copy_caps_len.
      exact ci2. }
    rewrite copy_caps_len in hI.
    cbn [nested_map_names]. rewrite /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs. exact hI. }
  rewrite orb_false_r.
  destruct (mvp_cap_arg_okb caps ui a p) eqn:hcap.
  { (* G6b: a captured variable *)
    intros _. move: hcap. rw /mvp_cap_arg_okb. destruct a; try discriminate.
    destruct (nth_error (List.rev caps) n) as [nb|] eqn:hn; [|discriminate].
    move=> /andP [et hcT]. apply eqb_eq in et.
    split; [reflexivity|split; [exact hcT|]].
    cbn [nested_map_names]. rw -et.
    have hnth : nth_error (md.(ind_params) ,,, Γc) n = Some (nested_binder_decl nb).
    { rw /app_context nth_error_app_lt.
      - rw copy_caps_len. apply nth_error_Some_length in hn. by rw List.length_rev in hn.
      - rw  /nested_binders_context -map_rev nth_error_map hn. reflexivity. }
    have h := type_Rel Σs _ n _ copy_caps_src_ag hnth.
    have hcl' : closedn 0 nb.(nb_type) by rw et; exact hcT.
    have e := lift_closed (S n) 0 _ hcl'. cbn [decl_type nested_binder_decl vass] in h. rw e in h. exact h. }
  rewrite orb_false_r.
  destruct (mvp_idirect_arg_mb ue D target md #|caps| ui a p) eqn:hid.
  { (* G7b-1: an original body at closed index arguments *)
    intros _. destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ hid) as (j & b & idx & -> & hb & e & hclI & hix & hck).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    have hu : forallb (wf_universes Σ) idx.
    { apply forallb_forall. intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [/andP [_ hf] _].
      exact (mvp_ufreeb_wf Σ ue t hue hf). }
    have hcl : forall t, In t idx -> closedn 0 t.
    { intros t ht. move: (proj1 (forallb_forall _ _) hix t ht) => /andP [_ h]. exact h. }
    have hass : forall d, In d (List.rev b.(ind_indices)) -> d.(decl_body) = None.
    { intros d hd. apply in_rev in hd.
      have := proj1 (forallb_forall _ _) (mvp_indexed_capb3_assumptions _ _ _ _ hidx b (nth_error_In _ _ hb)) d hd.
      rewrite /is_assumption. now destruct (decl_body d). }
    have huΔ : forallb (fun d => wf_universes Σ d.(decl_type)) (List.rev b.(ind_indices)).
    { rewrite forallb_rev. have h := wf_local_decl_universes Σ wfΣ0 _ (mvp_indices_wf _ _ hb).
      rewrite /app_context forallb_app in h. exact (proj1 (andb_prop _ _ h)). }
    have ci : ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) [] idx (List.rev b.(ind_indices)).
    { exact (mvp_inst_check_sound (lookup_global D) mvp_mono_inst Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] _ _ hck
        localenv_nil hu huΔ). }
    have ci1 : ctx_inst (typing Σ) [] idx (List.rev b.(ind_indices)).
    { exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
    have hfix : forallb (fun t => rn t == t) idx.
    { refine (ctx_inst_forallb _ _ _ _ _ _ ci1). intros t T ht.
      have [hft _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes. apply/eqb_spec. exact hft. }
    have hfm : map rn idx = idx.
    { rewrite -{2}(map_id idx). apply map_ext_in. intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hfix t ht). }
    have ci2 : ctx_inst (typing Σs) [] idx (List.rev b.(ind_indices)).
    { exact (ctx_inst_impl _ _ _ _ _ ci1 (fun t T ht => weakening_env_typing Σ _ _ _ ht Σs.1 mvp_wf_source (nested_arities_extends Σ kn md))). }
    have hw' : wf_local Σs ([] ,,, (md.(ind_params) ,,, Γc)) by rewrite app_context_nil_l; exact copy_caps_src_ag.
    have ci3 := ctx_inst_weaken_typing Σs [] (md.(ind_params) ,,, Γc) idx _ mvp_wf_source hw' hass ci2.
    rewrite app_context_nil_l rev_lift_context_mapi (closed_ctx_lift _ _ _ hclI) in ci3.
    have eidx : map (lift0 #|md.(ind_params) ,,, Γc|) idx = idx.
    { rewrite -{2}(map_id idx). apply map_ext_in. intros t ht. exact (lift_closed _ 0 _ (hcl t ht)). }
    rewrite eidx in ci3.
    have hI : Σs ;;; md.(ind_params) ,,, Γc |- tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| #|Γc| ++ idx) : tSort b.(ind_sort).
    { apply (mvp_type_iind_src Γc j b idx hb copy_caps_src_ag).
      rewrite (mvp_indices_inst _ _ hb) (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)) (closed_ctx_lift _ _ _ hclI).
      exact ci3. }
    rewrite copy_caps_len in hI.
    cbn [nested_map_names]. rewrite /nested_map_inductive /= !map_app copy_swap_target ?hpars ?hfm mvp_swap_kn ?hpars ?hfm.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs. exact hI. }
  rewrite orb_false_r.
  destruct (mvp_direct_arg_mb target md #|caps| ui a p) eqn:hd; cbn [orb]; intros hc.
  - clear hc. destruct (mvp_direct_arg_mb_inv _ _ _ _ _ _ hd) as (j & b & -> & hb & e & hbi).
    rw e.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|caps|) = mvp_params_at #|md.(ind_params)| #|caps|.
    { rw /mvp_params_at map_map. reflexivity. }
    cbn [nested_map_names]. rw /nested_map_inductive /= copy_swap_target hpars mvp_swap_kn hpars.
    split; [reflexivity|split; [reflexivity|]].
    change (mvp_instance md) with uabs.
    have h := mvp_type_ind_src Γc j b hb hbi copy_caps_src_ag. rw copy_caps_len in h. exact h.
  - move: hc. destruct (mvp_closed_arg_okb ue D ui a p) eqn:hcl; cbn [orb]; intros hc; last first.
    { (* G6: a lambda key argument [fun x : A => I_j pars]. *)
      destruct (mvp_lam_arg_mb_inv _ _ _ _ _ _ _ _ hc) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
      have hA0 : Σ ;;; [] |- A : tSort sA.
      { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
      have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| (S #|caps|)) = mvp_params_at #|md.(ind_params)| (S #|caps|).
      { rw /mvp_params_at map_map. reflexivity. }
      have ea : rn (tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|)))) =
        tLambda na sA (Sort.super b) A (tSort b) (tInd (mkInd kn j) uabs (mvp_params_at #|md.(ind_params)| (S #|caps|))).
      { cbn [nested_map_names]. rw hfA /nested_map_inductive /= copy_swap_target hpars. reflexivity. }
      rw ea. split.
      { cbn [nested_map_names]. rw hfA /nested_map_inductive /= mvp_swap_kn hpars. reflexivity. }
      split; [by rw ep /= hca|].
      have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
      have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σs (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
      { intros nb e. split; [exact tt|]. exists sA. split; [exact hAs|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
      have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σs (md.(ind_params) ,,, (vass nb sA A :: Γc)).
      { intros nb e. apply localenv_cons_abs; [exact copy_caps_src_ag|exact (hlA nb e)]. }
      have hI := mvp_type_ind_src (vass na sA A :: Γc) j bd hb hbi (hwA na eq_refl).
      rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
      have hwfb : wf_sort Σs b by exact (mvp_wf_sort_source _ _ _ hI).
      have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
        Σs ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
      { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwfb]. }
      have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
        Σs ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
      { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
      rw ep. eapply type_Conv.
      - eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
      - exact (hP na' hrel).
      - apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := mvp_wf_source)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
        constructor; first [reflexivity | exact (eq_sym hrel) | idtac]. }
    move: hcl. rw /mvp_closed_arg_okb => /andP [/andP [/andP [/andP [hcu hfree] hca] hcT] hck].
    have ht : Σ ;;; [] |- a : p.(decl_type)@[ui].
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] a _ hck localenv_nil (mvp_ufreeb_wf Σ ue a hue hfree)). }
    have [hf _] := typing_fixed Σ _ _ _ sw wfΣ0 ht mvp_swap_fixes.
    rw hf. split; [exact hf|split; [exact hcT|]].
    exact (copy_closed_src _ _ _ ht hca hcT copy_caps_src_ag).
Qed.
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

(** Run 44 (B'): the application case of [copy_beta_clam_typed_ag], with the
    oracle sound in the context of the field only. *)
Lemma copy_beta_clam_leaf_typed_ag {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1) cands X Ξ doms s0 t' :
  mvp_is_app X = true ->
  (forall x A, xok x A = true -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- x : A) ->
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s0 = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros happ hxok. revert happ. induction X; intros happ hc hok hb hinv hw; try discriminate happ.
  - clear IHX1 IHX2 IHX3 IHX4. cbn [mvp_beta_clamb] in hc.
    have hc' : existsb (fun ap => mvp_clamn_arg_mb ue D target md caps ui ap.1 ap.2 && mvp_lamn_sortb ui ap.2 s0 &&
        (mvp_head X3 == lift0 (#|caps| + #|Ξ| - #|caps|) ap.1)) cands = true.
    { apply orb_prop in hc. destruct hc as [hc|hc]; [|exact hc].
      apply existsb_exists in hc. destruct hc as [ap [hin h]]. apply existsb_exists. exists ap. split; [exact hin|].
      exact (mvp_clam_cand_of1 _ _ _ _ _ _ _ _ _ _ h). }
    clear hc. apply copy_existsb_sig in hc'. destruct hc' as [[a p] hc]. cbn [fst snd] in hc.
    move: hc => /andP [/andP [hclam hsort] hlam].
    destruct (copy_clamn_tgt_ag _ _ hclam) as (bdy & sT & j & bd & idx & hbody & hstrip & hts & hsrc0 & hall & hIt).
    move: hsort. rewrite /mvp_lamn_sortb hts => hsort. apply eqb_eq in hsort. injection hsort as <-.
    apply eqb_eq in hlam.
    have en : #|caps| + #|Ξ| - #|caps| = #|Ξ| by lia.
    rewrite en in hlam.
    cbn [mvp_beta] in hb. cbn [mvp_beta_okb] in hok.
    destruct (mvp_beta_leaf_inv _ _ _ hb) as (b' & ind & u & pars & hlb & hsb & _ & ->).
    rewrite (mvp_beta_leaf_okb_inv _ _ _ _ _ _ _ _ hlb hsb) in hok.
    rewrite mvp_head_tApp hlam in hlb, hok.
    have hlb2 := mvp_lam_body_lift _ _ _ #|Ξ| 0 hbody.
    have hstrip2 : mvp_strip_up (lift #|Ξ| (#|mvp_lam_tele a| + 0) bdy) =
      lift #|Ξ| (#|mvp_lam_tele a| + 0) (tInd (mkInd target j) (mvp_instance md)
        (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)).
    { rewrite mvp_strip_up_lift hstrip. reflexivity. }
    have elen := mvp_lam_body_nolam_inj _ _ _ _ _ hlb hlb2 (mvp_strip_ind_nolam _ _ _ _ hsb) (mvp_strip_ind_nolam _ _ _ _ hstrip2).
    (* the field is typed at the sort of the block: the source of the
       innermost lift of the body, or the telescope sort *)
    have esrc : mvp_beta_src target (tApp na sA sB X1 X2 X3 X4) = mvp_up_src bdy.
    { cbn [mvp_beta_src]. rewrite mvp_head_tApp hlam elen hlb2. cbv beta iota. rewrite hstrip2. cbn [lift inductive_mind].
      rewrite eqb_refl. apply mvp_up_src_lift. }
    rewrite esrc hsrc0. clear esrc.
    rewrite elen hlb2 in hlb. injection hlb as <-.
    rewrite hstrip2 in hsb. cbn [lift] in hsb. injection hsb as <- <- <-.
    have ectx : md.(ind_params) ,,, Γc ,,, Ξ = md.(ind_params) ,,, (Ξ ++ Γc) by rewrite /app_context app_assoc.
    have hwk : Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) ,,, mvp_lam_tele a |-
      lift #|Ξ| #|mvp_lam_tele a| (tInd (mkInd target j) (mvp_instance md)
        (mvp_params_at #|md.(ind_params)| (#|mvp_lam_tele a| + #|caps|) ++ idx)) : tSort bd.(ind_sort).
    { have hw2 : wf_local Σt ((md.(ind_params) ,,, Γc) ,,, Ξ) by rewrite ectx; exact hw.
      move: hIt.
      have -> : md.(ind_params) ,,, (mvp_lam_tele a ++ Γc) = md.(ind_params) ,,, Γc ,,, mvp_lam_tele a
        by rewrite /app_context app_assoc.
      move=> hIt.
      have h := weakening_typing (gcc := gcc) (Σ := Σt) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, Γc)
        (Γ' := mvp_lam_tele a) (Γ'' := Ξ) hw2 hIt.
      rewrite (copy_closed_tele_lift _ _ hall) ectx in h. exact h. }
    have hinv' := hinv.
    have hsub : subslet Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (mvp_args_subst (mvp_args (tApp na sA sB X1 X2 X3 X4))) (mvp_lam_tele a).
    { apply subslet_closed. exact (copy_beta_args_all _ doms hw hxok hinv' a #|Ξ| 0 _ hall elen hok). }
    have h := substitution (gcc := gcc) (Σ := Σt) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, (Ξ ++ Γc))
      (Γ' := mvp_lam_tele a) (Δ := []) hsub hwk.
    rewrite Nat.add_0_r. exact (h pst).
Qed.

Lemma copy_beta_clam_typed_ag {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1)
  (hxok : forall Γ x A, wf_local Σt Γ -> xok x A = true -> Σt ;;; Γ |- x : A) cands X : forall Ξ doms s t',
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s end).
Proof.
  induction X; intros Ξ doms s0 t' hc hok hb hinv hw; try solve [cbn in hc; discriminate].
  - cbn [mvp_beta_clamb] in hc. cbn [mvp_beta_okb] in hok. cbn [mvp_beta] in hb. cbn [mvp_beta_src].
    move: hc => /andP [/andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hns] hT].
    destruct (mvp_beta target X2) as [t2|] eqn:eb2; [|discriminate]. cbn in hb. injection hb as <-.
    have ht0 : Σ ;;; [] |- X1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] X1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue X1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (j_vass_s na X1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hT' : mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|vass na sA X1 :: Ξ|) X2 sB = true.
    { cbn [length]. rewrite Nat.add_succ_r. exact hT. }
    have hinv' : forall i A, nth_error (X1 :: doms) i = Some A -> closedn 0 A ->
      Σt ;;; md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc) |- tRel i : A
      by exact (copy_dom_rel_cons wfΣt (md.(ind_params) ,,, (Ξ ++ Γc)) (vass na sA X1) doms X1 hw' eq_refl hinv).
    have h := IHX2 (vass na sA X1 :: Ξ) (X1 :: doms) sB t2 hT' hok eq_refl hinv' hw'.
    move: hns h. destruct (mvp_beta_src target X2); [discriminate|]. intros _ h.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec.
    rewrite es. apply type_Prod; [exact hlX|exact h].
  - clear IHX1 IHX2 IHX3 IHX4.
    refine (copy_beta_clam_leaf_typed_ag wfΣt cands _ Ξ doms s0 t' _ (fun x A => hxok _ x A hw) hc hok hb hinv hw). reflexivity.
Qed.
Local Abbreviation copy_loc_arg_typed := (NestedMvpCtorTyping.copy_loc_arg_typed (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps) (only parsing).
Local Abbreviation copy_beta_redlc_leaf_typed := (NestedMvpCtorTyping.copy_beta_redlc_leaf_typed (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud onI hpa ue hue kc mtb hmtb) (only parsing).

(** Run 27 (C3): the β-reduct of a field accepted by [mvp_beta_redlcb]
    (indices at local binders whose closed domain is the index type). *)
Lemma copy_beta_redlc_typed {aok : term -> bool} {xok : term -> term -> bool} (wfΣt : wf Σt.1)
  (hxok : forall Γ x A, wf_local Σt Γ -> xok x A = true -> Σt ;;; Γ |- x : A) X : forall Ξ doms s t',
  mvp_beta_redlcb_mt ue D target md mtb caps #|Ξ| X s = true ->
  mvp_beta_okb aok xok doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort s.
Proof.
  induction X; intros Ξ doms s0 t' hc hok hb hinv hw; try solve [cbn in hc; discriminate].
  - cbn [mvp_beta_redlcb_mt] in hc. cbn [mvp_beta_okb] in hok. cbn [mvp_beta] in hb.
    move: hc => /andP [/andP [/andP [/andP [/andP [/andP [hcu hfree] hcl] hck] hr] hs] hT].
    destruct (mvp_beta target X2) as [t2|] eqn:eb2; [|discriminate]. cbn in hb. injection hb as <-.
    have ht0 : Σ ;;; [] |- X1 : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] X1 _ hck localenv_nil (mvp_ufreeb_wf Σ ue X1 hue hfree)). }
    have hB := mvp_closed_typed_target wfΣt _ _ _ ht0 hcl hw.
    have hlX : lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (j_vass_s na X1 sA).
    { split; [exact tt|]. exists sA. split; [exact hB|]. constructor. split; [reflexivity|]. exact (eqb_eq _ _ hr). }
    have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc)) by apply localenv_cons_abs; [exact hw|exact hlX].
    have hinv' : forall i A, nth_error (X1 :: doms) i = Some A -> closedn 0 A ->
      Σt ;;; md.(ind_params) ,,, ((vass na sA X1 :: Ξ) ++ Γc) |- tRel i : A
      by exact (copy_dom_rel_cons wfΣt (md.(ind_params) ,,, (Ξ ++ Γc)) (vass na sA X1) doms X1 hw' eq_refl hinv).
    have h := IHX2 (vass na sA X1 :: Ξ) (X1 :: doms) sB t2 hT hok eq_refl hinv' hw'.
    have es : s0 = Sort.sort_of_product sA sB by move: hs; case: eqb_spec.
    rewrite es. apply type_Prod; [exact hlX|exact h].
  - clear IHX1 IHX2 IHX3 IHX4.
    refine (copy_beta_redlc_leaf_typed wfΣt _ Ξ doms s0 t' _ (fun x A => hxok _ x A hw) hc hok hb hinv hw). reflexivity.
Qed.

(** Run 44 (B'): the two lemmas at the oracle [mvp_beta_xokw] of the gate.
    When the field is an application the open oracle is sound in the
    context of the field ([mvp_xoko_typed_target]); otherwise
    [mvp_beta_xokw] is the closed oracle.
    Run 122 (T2): stated over [mvp_beta_xokx xo] for a sound abstract
    oracle [xo] (the [_x] lemmas); the [_w] names are the instances at the
    gate's oracle, where [mvp_beta_xokx (mvp_xoko D ue)] is
    [mvp_beta_xokw] by conversion. *)
Lemma mvp_beta_xokx_typed {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms :
  mvp_is_app X = true ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  forall x A, mvp_beta_xokx xo ue D doms X x A = true -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- x : A.
Proof.
  intros ea hinv hw x A. rewrite /mvp_beta_xokx ea.
  destruct (mvp_xokb ue D x A) eqn:e.
  - intros _. exact (mvp_xokb_typed ue hue wfΣt (Some []) _ x A hw e).
  - exact (hxo wfΣt _ doms x A hw hinv).
Qed.
Local Abbreviation mvp_beta_xokx_noapp := (NestedMvpCtorTyping.mvp_beta_xokx_noapp Σ0 ue) (only parsing).
Local Abbreviation mvp_beta_xokw_noapp := (NestedMvpCtorTyping.mvp_beta_xokw_noapp (orc:=orc) Σ0 ue) (only parsing).

Lemma copy_beta_clam_typed_x_ag {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) cands X Ξ doms s0 t' :
  mvp_beta_clamb ue D target md caps ui cands (#|caps| + #|Ξ|) X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros hc hok hb hinv hw. destruct (mvp_is_app X) eqn:ea.
  - exact (copy_beta_clam_leaf_typed_ag wfΣt cands X Ξ doms s0 t' ea (mvp_beta_xokx_typed hxo wfΣt X Ξ doms ea hinv hw) hc hok hb hinv hw).
  - refine (copy_beta_clam_typed_ag wfΣt (mvp_xokb_typed ue hue wfΣt (Some [])) cands X Ξ doms s0 t' hc _ hb hinv hw).
    exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokx_noapp xo X doms x A ea) _ hok).
Qed.

Lemma copy_beta_redlc_typed_x {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms s0 t' :
  mvp_beta_redlcb_mt ue D target md mtb caps #|Ξ| X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort s0.
Proof.
  intros hc hok hb hinv hw. destruct (mvp_is_app X) eqn:ea.
  - exact (copy_beta_redlc_leaf_typed wfΣt X Ξ doms s0 t' ea (mvp_beta_xokx_typed hxo wfΣt X Ξ doms ea hinv hw) hc hok hb hinv hw).
  - refine (copy_beta_redlc_typed wfΣt (mvp_xokb_typed ue hue wfΣt (Some [])) X Ξ doms s0 t' hc _ hb hinv hw).
    exact (mvp_beta_okb_xok_mono _ _ _ _ (fun x A => mvp_beta_xokx_noapp xo X doms x A ea) _ hok).
Qed.

(** Run 48 (route G): the β-reduct of a field accepted by
    [mvp_beta_lcupb] (NestedMvpTarget.v) types at the source of the
    innermost lift of the lambda body, in the form the field typing below
    expects for a lifted β-field.  Read by [mvp_beta_alt] behind
    [mvp_gx] (run 49). *)
Lemma copy_beta_lcup_typed_x {aok : term -> bool} {xo} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) X Ξ doms s0 t' :
  mvp_beta_lcupb_mt ue D target md mtb caps #|Ξ| X s0 = true ->
  mvp_beta_okb aok (mvp_beta_xokx xo ue D doms X) doms X = true ->
  mvp_beta target X = Some t' ->
  (forall i A, nth_error doms i = Some A -> closedn 0 A -> Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- tRel i : A) ->
  wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξ ++ Γc) |- t' : tSort (match mvp_beta_src target X with Some b => b | None => s0 end).
Proof.
  intros hc hok hb hinv hw. destruct (mvp_beta_lcupb_mt_inv ue D target md mtb _ _ _ _ hc) as (b & -> & _ & hr).
  exact (copy_beta_redlc_typed_x hxo wfΣt X Ξ doms b t' hr hok hb hinv hw).
Qed.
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

(** The run 9 classes (frozen as [mvp_arg_s5_capb]). *)
Lemma copy_arg_tgt_s5_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_s5_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_s5_capb_mt. destruct (mvp_arg_r9_capb ue D target md caps ui a p) eqn:h9.
  - intros _. destruct (copy_arg_src_ag a p h9) as [e [hcl ht]]. split; [exact hcl|].
    have h := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h. exact h.
  - cbn [orb]. match goal with |- (?c || _) = true -> _ => destruct c eqn:hc end; cbn [orb]; intros hc'.
    { clear hc'. destruct (mvp_copyref_arg_mb_mt_inv _ _ _ _ _ _ _ hc) as (j & b & -> & hj & hb & hs & hi).
      rw hs. split; [reflexivity|].
      have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
      have h := mvp_type_ind_mt0 Γc j b hb hi (hp.2.1 _ hs) hw.
      rw copy_caps_len in h. exact h. }
    (* Run 9, stage 3 (ML1): a lambda over a reference to an earlier copy,
       typed directly in the target arities environment. *)
    clear hc. rename hc' into hc.
    destruct (mvp_lamcopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hc) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hbi).
    have hA0 : Σ ;;; [] |- A : tSort sA.
    { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
    have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
    have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
    have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
    { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
    have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
    have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
    have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
    { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
    have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
    { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
    have hwb' : wf_sort Σ bd.(ind_sort) by rewrite eb.
    have hI := mvp_type_ind_mt0 (vass na sA A :: Γc) j bd hb hbi hwb' (hwA na eq_refl).
    rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
    have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
    { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
    have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
      Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
    { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
    split; [by rw ep /= hca|].
    rw ep. eapply type_Conv.
    + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
    + exact (hP na' hrel).
    + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
      constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** The run 10 classes (frozen as [mvp_arg_r10_capb]). *)
Lemma copy_arg_tgt_r10_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_r10_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_r10_capb_mt. destruct (mvp_ccopyref_arg_mb_mt target md mt0 caps ui a p) eqn:hcc; cycle 1.
  { rewrite orb_false_r. intros hs5. move: hs5. rw /mvp_arg_s5_capb_mt. intros hs5. move: hs5. revert a hcc. intros a _.
    exact (copy_arg_tgt_s5_g_ag wfΣt a p hp). }
  { (* Run 10, stage 3: a reference to an indexed copy at variables. *) intros _.
    destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc) as (j & b & rs & -> & hj & hb & hs & hck & _).
    rw hs. split; [reflexivity|].
    have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
    have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, Γc) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Γc|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))).
    { rewrite copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ hw hck). }
    have h := mvp_type_iind_mt0 Γc j b rs hb (hp.2.1 _ hs) hw ci.
    rw copy_caps_len in h. exact h. }
Qed.
Local Abbreviation copy_upc_typed := (NestedMvpCtorTyping.copy_upc_typed (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps (hup:=hup) ue hue) (only parsing).

(** Run 39 (D1): a lifted reference to a copy ([mvp_upcopy_arg_mb]): the
    stripped reference types as in [copy_arg_tgt_r10_g_ag] at the innermost
    lift source, then [copy_upc_typed]. *)
Lemma copy_arg_tgt_upcopy_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_upcopy_arg_mb_mt ue target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp h. destruct (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ h) as (s' & s0 & x & _ & hT & hu & hc0 & hcc).
  destruct (copy_upc_typed (md.(ind_params) ,,, Γc) a s' s0 x hu (hp.2.1 _ hT)) as [hw0 hty].
  rewrite hT. split; [reflexivity|]. apply hty.
  destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc) as (j & b & rs & -> & hj & hb & hs & hck & _).
  cbn [decl_type] in hs. rewrite (PCUICUnivSubst.closedu_subst_instance ui _ hc0) in hs. injection hs as es. rewrite es. rewrite es in hw0.
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, Γc) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|Γc|)) 0 (List.rev (subst_instance uabs b.(ind_indices)))).
  { rewrite copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ hw hck). }
  have h' := mvp_type_iind_mt0 Γc j b rs hb hw0 hw ci.
  rewrite copy_caps_len in h'. exact h'.
Qed.

Lemma copy_arg_tgt_r14_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_r14_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_r14_capb_mt. destruct (mvp_lamccopyref_arg_mb_mt ue D target md mt0 caps ui a p) eqn:hlc; cycle 1.
  { rewrite orb_false_r. exact (copy_arg_tgt_r10_g_ag wfΣt a p hp). }
  (* Run 11 (C4): a lambda over a reference to an indexed copy at variables
     (the lambda variable excluded). *)
  intros _.
  destruct (mvp_lamccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hlc) as (na & na' & sA & b & j & bd & A & rs & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hri & _).
  have hA0 : Σ ;;; [] |- A : tSort sA.
  { exact (mvp_check_sound _ _ Σ (fun _ => eq_refl) (mvp_mono_inst_sound Σ) [] A _ hck localenv_nil (mvp_ufreeb_wf Σ ue A hue hfree)). }
  have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
  have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
  { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
  have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
  { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
  have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
  { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
  have hwb' : wf_sort Σ bd.(ind_sort) by rewrite eb.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, (vass na sA A :: Γc)) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|vass na sA A :: Γc|)) 0 (List.rev (subst_instance uabs bd.(ind_indices)))).
  { cbn [length]. rewrite copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ (hwA na eq_refl) hri). }
  have hI := mvp_type_iind_mt0 (vass na sA A :: Γc) j bd rs hb hwb' (hwA na eq_refl) ci.
  rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
  have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
  { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
  have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
  { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
  split; [by rw ep /= hca|].
  rw ep. eapply type_Conv.
  + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact hI].
  + exact (hP na' hrel).
  + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
    constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** Run 48 (route G), run 51 (route E): a lambda over a lifted reference
    to an indexed copy, at a domain accepted by [mvp_dom_wb]
    ([mvp_lamupx_arg_mb] of NestedMvpLamX.v; the domain may contain
    lifts).  The stripped reference types under the binder at the
    innermost lift source, the sort of the copy, as in
    [copy_arg_tgt_r14_g_ag]; the lift chain then types by [copy_upc_typed] at
    the codomain sort of the lambda.  The dispatcher reads the run 48
    class only ([copy_arg_tgt_lamupc_ag] below). *)
Lemma copy_arg_tgt_lamupx_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_lamupx_arg_mb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp hlc.
  destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hlc) as (na & na' & sA & b & c & j & bd & A & rs & body & -> & ep & _ & hu & hrel & hdom & hr & hj & hb & eb & hri & _).
  have hA0 : Σ ;;; [] |- A : tSort sA := copy_dom_ok A sA hdom.
  have hca : closedn 0 A = true := proj2 (mvp_dom_wb_closed _ _ _ _ hdom).
  have [hfA _] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have hAs : Σs ;;; md.(ind_params) ,,, Γc |- A : tSort sA := copy_closed_src _ _ _ hA0 hca eq_refl copy_caps_src_ag.
  have hAt : Σt ;;; md.(ind_params) ,,, Γc |- A : tSort sA.
  { have h := mvp_typing_swap _ _ _ hAs. rw mvp_params_app copy_caps_fixed_ag hfA in h. exact h. }
  have hwb : wf_sort Σ b by exact (hp.2.2 _ _ _ _ _ ep).
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hlA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> lift_typing typing Σt (md.(ind_params) ,,, Γc) (j_vass_s nb A sA).
  { intros nb e. split; [exact tt|]. exists sA. split; [exact hAt|]. constructor. split; [reflexivity|exact (eq_trans hr (eq_sym e))]. }
  have hwA : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) -> wf_local Σt (md.(ind_params) ,,, (vass nb sA A :: Γc)).
  { intros nb e. apply localenv_cons_abs; [exact hw|exact (hlA nb e)]. }
  destruct (copy_upc_typed (md.(ind_params) ,,, (vass na sA A :: Γc)) body b c _ hu hwb) as [hwc hty].
  have hwb' : wf_sort Σ bd.(ind_sort) by rewrite eb.
  have ci : ctx_inst (typing Σt) (md.(ind_params) ,,, (vass na sA A :: Γc)) rs
    (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| #|vass na sA A :: Γc|)) 0 (List.rev (subst_instance uabs bd.(ind_indices)))).
  { cbn [length]. rewrite copy_caps_len. change uabs with (mvp_instance md). exact (mvp_rel_inst_check_sound _ _ _ _ (hwA na eq_refl) hri). }
  have hI := mvp_type_iind_mt0 (vass na sA A :: Γc) j bd rs hb hwb' (hwA na eq_refl) ci.
  rw eb in hI. cbn [length] in hI. rw copy_caps_len in hI.
  have hsb : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, (vass nb sA A :: Γc) |- tSort b : tSort (Sort.super b).
  { intros nb e. apply type_Sort; [exact (hwA nb e)|exact hwb]. }
  have hP : forall nb : aname, nb.(binder_relevance) = na.(binder_relevance) ->
    Σt ;;; md.(ind_params) ,,, Γc |- tProd nb sA (Sort.super b) A (tSort b) : tSort (Sort.sort_of_product sA (Sort.super b)).
  { intros nb e. apply type_Prod; [exact (hlA nb e)|exact (hsb nb e)]. }
  split; [by rw ep /= hca|].
  rw ep. eapply type_Conv.
  + eapply type_Lambda; [exact (hlA na eq_refl)|exact (hsb na eq_refl)|exact (hty hI)].
  + exact (hP na' hrel).
  + apply (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣt)); [exact (hP na eq_refl)|exact (hP na' hrel)|].
    constructor; first [reflexivity | exact (eq_sym hrel) | idtac].
Qed.

(** Run 48 (route G): the same class with the domain universe-free and in
    the lift-free fragment ([mvp_lamupc_arg_mb]), which the run 51 class
    contains. *)
Lemma copy_arg_tgt_lamupc_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_lamupc_arg_mb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp hlc. exact (copy_arg_tgt_lamupx_ag wfΣt a p hp (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ hlc)).
Qed.

(** Run 15 (K'): an opaque key argument [a0{0 := H}], with [a0] checked by
    [mvp_check_x] in [D] under the hole [x : Type_b] and [H] a direct
    reference to an index-free body: transport [a0] to the target, weaken
    it to [params ,,, Γc] and substitute [H] for the hole. *)
Lemma copy_arg_tgt_hole_ag (wfΣt : wf Σt.1) a p :
  mvp_hole_arg_mb D target md #|caps| ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_hole_arg_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c1 & c2 & hi & hs & cT & cuT & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; [] ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (mvp_check_x_hole_sound Σ wfΣ0 (lookup_global D) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hck). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; [] ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfT in h5. cbn in h5.
  have hw : wf_local Σt (md.(ind_params) ,,, Γc) := copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target.
  have hH : Σt ;;; md.(ind_params) ,,, Γc |- mvp_hole_ref target md #|caps| j : tSort b.(ind_sort).
  { have h := mvp_type_ind_src Γc j b hb hi copy_caps_src_ag.
    have h' := mvp_typing_swap _ _ _ h. rewrite mvp_params_app copy_caps_fixed_ag in h'.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|Γc|) = mvp_params_at #|md.(ind_params)| #|Γc|.
    { rw /mvp_params_at map_map. reflexivity. }
    move: h'. cbn [nested_map_names]. rw /nested_map_inductive /= hpars mvp_swap_kn copy_caps_len.
    change uabs with (mvp_instance md). exact. }
  have hw0 : wf_local Σt ([] ,,, (md.(ind_params) ,,, Γc)) by rewrite app_context_nil_l.
  have h6 := weakening_typing (Γ := []) (Γ' := [mvp_hole_decl b.(ind_sort)]) (Γ'' := md.(ind_params) ,,, Γc) (wfΣ := wfΣt) hw0 h5.
  rewrite app_context_nil_l (lift_closed _ _ _ c1) (lift_closed _ _ _ (closed_upwards 1 (closedn_lift 1 0 0 T cT) ltac:(lia))) in h6.
  have h6' : Σt ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T by exact (h6 _).
  have h7 := substitution0 (Σ := Σt) (wfΣ := wfΣt) h6' hH.
  move: h7. rw /subst1 simpl_subst_k; solve [exact | reflexivity | cbn; lia].
Qed.

(** Run 18 (M3b stage 2): the parameter-open hole arm.  [a0] is checked by
    [mvp_check_x] in [D] under the parameters, the capture telescope and the
    hole; transport it to the target and substitute [H] for the hole. *)
Lemma copy_arg_tgt_hole_p_ag (wfΣt : wf Σt.1) a p :
  mvp_hole_arg_p_mb D target md caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_hole_arg_p_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c2 & hi & hs & cT & cuT & _ & _ & _ & _ & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (mvp_check_x_hole_sound Σ wfΣ0 (lookup_global D) (fun _ => eq_refl) _ _ _ _ hs copy_params_caps_wf0_ag hck). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfT in h5.
  have ectx : nested_map_context sw ((md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort)) =
    (md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort).
  { change (nested_map_context sw ((md.(ind_params) ,,, Γc) ,, mvp_hole_decl b.(ind_sort))) with
      (nested_map_context sw (md.(ind_params) ,,, Γc) ,, map_decl (nested_map_names sw) (mvp_hole_decl b.(ind_sort))).
    rewrite mvp_params_app copy_caps_fixed_ag. reflexivity. }
  rewrite ectx in h5.
  have hH : Σt ;;; md.(ind_params) ,,, Γc |- mvp_hole_ref target md #|caps| j : tSort b.(ind_sort).
  { have h := mvp_type_ind_src Γc j b hb hi copy_caps_src_ag.
    have h' := mvp_typing_swap _ _ _ h. rewrite mvp_params_app copy_caps_fixed_ag in h'.
    have hpars : map rn (mvp_params_at #|md.(ind_params)| #|Γc|) = mvp_params_at #|md.(ind_params)| #|Γc|.
    { rw /mvp_params_at map_map. reflexivity. }
    move: h'. cbn [nested_map_names]. rw /nested_map_inductive /= hpars mvp_swap_kn copy_caps_len.
    change uabs with (mvp_instance md). exact. }
  have h7 := substitution0 (Σ := Σt) (wfΣ := wfΣt) h5 hH.
  move: h7. rw /subst1 simpl_subst_k; solve [exact | reflexivity | cbn; lia].
Qed.

(** Run 21 (ruling 3): the open arm, typed in [D] under the parameters
    and the captures, is fixed by the swap. *)
Lemma copy_arg_tgt_open_ag (wfΣt : wf Σt.1) a p :
  mvp_open_arg_mb D md caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  destruct (mvp_open_arg_mb_inv D md caps ui a p hh) as (c2 & cT & cuT & _ & _ & _ & _ & hck).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hA0 : Σ ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (mvp_check_x_sound (lookup_global D) mvp_mono_inst mvp_sort_free Σ wfΣ0 (fun _ => eq_refl)
      (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) _ _ _ hck copy_params_caps_wf0_ag). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfT mvp_params_app copy_caps_fixed_ag in h5.
  exact h5.
Qed.

(** Run 35 (N3): the same for the open arm at the lift-aware inference
    [mvp_open_arg_ib]: the argument is typed in [D] under the parameters
    and the captures by [mvp_infer_cv] up to the copy-side oracle, so it
    is fixed by the swap. *)
Lemma copy_arg_tgt_open_g_ag (wfΣt : wf Σt.1) (cv : context -> Sort.t -> term -> term -> bool)
  (hcvs : mvp_cv_sound Σ cv) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_spec ue D md cv b caps ui a p ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros (L & s & (eL & _ & cT & _ & _ & _ & hlv & _ & hinf & hck)).
  split; [exact cT|].
  set (T := p.(decl_type)@[ui]) in *.
  have hL : LevelSet.Subset L (global_ext_levels Σ). { move: hue. rewrite eL. exact id. }
  destruct (mvp_levels_xpb_wf Σ L b hb a T _ hL hlv) as (hwa & hwT & _).
  have hw := copy_params_caps_wf0_ag.
  have hT0 : Σ ;;; [] |- T : tSort s.
  { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
      T [] _ hinf localenv_nil hwT). }
  have hTΓ : Σ ;;; md.(ind_params) ,,, Γc |- T : tSort s := copy_closed_0 _ T (tSort s) hT0 cT eq_refl hw.
  have hA0 : Σ ;;; md.(ind_params) ,,, Γc |- a : T.
  { move: hck. rewrite /mvp_check_cvi.
    destruct (mvp_infer_cv (lookup_global D) mvp_poly_inst cv (mvp_hole_pctx md caps) a) as [T0|] eqn:ha; [|discriminate].
    intros hc.
    have ta : Σ ;;; md.(ind_params) ,,, Γc |- a : T0.
    { exact (mvp_infer_cv_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) _ hcvs
        a _ _ ha hw hwa). }
    exact (mvp_cmp_cv_sound Σ _ hcvs _ s a T0 T hc hw ta hTΓ). }
  have [hf hfT] := typing_fixed Σ _ _ _ sw wfΣ0 hA0 mvp_swap_fixes.
  have h2 : Σs ;;; md.(ind_params) ,,, Γc |- a : T.
  { exact (weakening_env_typing Σ _ _ _ hA0 Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
  have h5 := mvp_typing_swap _ _ _ h2. rewrite hf hfT mvp_params_app copy_caps_fixed_ag in h5.
  exact h5.
Qed.

Lemma copy_arg_tgt_open_i_ag (wfΣt : wf Σt.1) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_wb ue D md b caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  have hcvs : mvp_cv_sound Σ (mvp_copy_cv D)
    by exact (mvp_cv_ext_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  exact (copy_arg_tgt_open_g_ag wfΣt _ hcvs b hb a p (mvp_open_arg_wb_spec ue D md b caps ui a p hh)).
Qed.

(** Run 45 (D2, step (d)): the same at the extended oracle [mvp_copy_dv],
    sound in [Σ] ([mvp_cv_d2_sound]). *)
Lemma copy_arg_tgt_open_d_ag (wfΣt : wf Σt.1) (b : bool) (hb : b = true -> use_sprop = false) a p :
  mvp_open_arg_db ue D md b caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hh.
  have hcvs : mvp_cv_sound Σ (mvp_copy_dv D)
    by exact (mvp_cv_d2_sound (lookup_global D) mvp_poly_inst Σ wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound Σ) D).
  exact (copy_arg_tgt_open_g_ag wfΣt _ hcvs b hb a p (mvp_open_arg_db_inv ue D md b caps ui a p hh)).
Qed.

Lemma copy_arg_tgt_g_ag (wfΣt : wf Σt.1) a p : copy_ptype_ok (p.(decl_type)@[ui]) ->
  mvp_arg_capb_mt ue D target md mt0 caps ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw mvp_arg_capb_mt_orb. destruct (mvp_arg_r14_capb_mt ue D target md mt0 caps ui a p) eqn:h; intros h'.
  - exact (copy_arg_tgt_r14_g_ag wfΣt a p hp h).
  - move: h'. cbn [orb]. destruct (mvp_hole_x_mb D target md caps ui a p) eqn:hx.
    + intros _. move: hx. rw mvp_hole_x_mb_orb. destruct (mvp_hole_arg_mb D target md #|caps| ui a p) eqn:h1 => /= h'.
      * exact (copy_arg_tgt_hole_ag wfΣt a p h1).
      * move/andP: h' => [_ h']. destruct (mvp_hole_arg_p_mb D target md caps ui a p) eqn:h2.
        -- exact (copy_arg_tgt_hole_p_ag wfΣt a p h2).
        -- move: h' => /= /andP [_ h']. exact (copy_arg_tgt_open_ag wfΣt a p h').
    + cbn [orb]. destruct (mvp_s2_arg_mb ue D target md caps ui a p) eqn:hs.
      * (* Run 30 (S2): a lifted reference to the block, the telescope
           check at the empty telescope *)
        intros _. apply mvp_s2_arg_mb_spec in hs.
        destruct (copy_clamn_src [] a _ hs copy_params_caps_wf0_ag copy_caps_src_ag) as (e & hcl & ht & _).
        split; [exact hcl|].
        have h0 := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h0. exact h0.
      * cbn [orb]. destruct (mvp_lx && mvp_upcopy_arg_mb_mt ue target md mt0 caps ui a p) eqn:hl.
        -- (* Run 39 (D1): a lifted reference to a copy *)
           intros _. move: hl => /andP [_ hl]. exact (copy_arg_tgt_upcopy_ag wfΣt a p hp hl).
        -- cbn [orb]. destruct (mvp_ox && mvp_open_arg_wb ue D md mvp_px caps ui a p) eqn:ho.
           ++ (* Run 35 (N3): the open arm at the lift-aware inference *)
              intros _. move: ho => /andP [_ ho]. exact (copy_arg_tgt_open_i_ag wfΣt _ mvp_px_ok a p ho).
           ++ (* Run 43: the telescope check with telescopes at the
                 conversion-aware inference; run 49 (route G): a lambda
                 over a lifted copy reference, behind [mvp_gx] *)
              cbn [orb]. intros hs'. apply Bool.orb_true_elim in hs'. destruct hs' as [hs'|hx']; cycle 1.
              { (* Run 55: the run 51 class, behind [mvp_ax] *)
                move: hx' => /andP [_ hx']. exact (copy_arg_tgt_lamupx_ag wfΣt a p hp hx'). }
              apply Bool.orb_true_elim in hs'. destruct hs' as [hs'|hg]; cycle 1.
              { move: hg => /andP [_ hg]. exact (copy_arg_tgt_lamupc_ag wfΣt a p hp hg). }
              move: hs' => /andP [_ hs'].
              destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hs') as [hs''|[_ ho']].
              { apply mvp_clamn_arg_ibP in hs''.
                destruct (copy_clamn_src [] a _ hs'' copy_params_caps_wf0_ag copy_caps_src_ag) as (e & hcl & ht & _).
                split; [exact hcl|].
                have h0 := mvp_typing_swap _ _ _ ht. rw mvp_params_app copy_caps_fixed_ag e (fst hp) in h0. exact h0. }
              (* Run 45 (D2, step (d)): the open arm at the extended oracle *)
              exact (copy_arg_tgt_open_d_ag wfΣt _ mvp_px_ok a p ho').
Qed.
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

Lemma copy_lead_term_ag (wfΣt : wf Σt.1) Ξ t T :
  Σ ;;; cmd.(ind_params)@[ui] ,,, Ξ |- t : T ->
  Σt ;;; md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc) |- subst (List.rev k.2) #|Ξ| t : subst (List.rev k.2) #|Ξ| T.
Proof.
  intros h1.
  have hwl := typing_wf_local h1.
  have hcl := closed_wf_local (Σ := Σ) wfΣ0 hwl.
  have htcl := subject_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have hTcl := type_closed (Σ := Σ) (wfΣ := wfΣ0) h1.
  have h2 : Σt ;;; [] ,,, (cmd.(ind_params)@[ui] ,,, Ξ) |- t : T.
  { rw app_context_nil_l. exact (weakening_env_typing Σ _ _ _ h1 Σt.1 wfΣt (nested_arities_extends Σ target mt)). }
  have hw : wf_local Σt ([] ,,, (md.(ind_params) ,,, Γc)).
  { rw app_context_nil_l. exact (copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target). }
  have h3 := weakening_typing (gcc := gcc) (wfΣ := wfΣt) hw h2.
  rw (closed_ctx_lift _ _ _ hcl) (lift_closed _ _ _ htcl) (lift_closed _ _ _ hTcl) /= app_context_nil_l app_context_assoc in h3.
  have h4 := substitution (gcc := gcc) (wfΣ := wfΣt) (Γ := md.(ind_params) ,,, Γc) (Γ' := cmd.(ind_params)@[ui]) (Δ := Ξ)
    (copy_subslet_tgt_ag wfΣt) h3.
  specialize (h4 pst). cbn in h4.
  have ectx : md.(ind_params) ,,, Γc ,,, subst_context (List.rev k.2) 0 Ξ =
    md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc).
  { rewrite /app_context app_assoc. reflexivity. }
  rw ectx in h4. exact h4.
Qed.

Lemma copy_lead_ag (wfΣt : wf Σt.1) Ξ T s :
  Σ ;;; cmd.(ind_params)@[ui] ,,, Ξ |- T : tSort s ->
  Σt ;;; md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ ++ Γc) |- subst (List.rev k.2) #|Ξ| T : tSort s.
Proof. intros h. exact (copy_lead_term_ag wfΣt Ξ T (tSort s) h). Qed.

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

(** G5: an index instance checked in the container ([mvp_inst_check_sound],
    in [Σu]) read in the target, under the key universe instance and the
    key parameter substitution. *)
Lemma copy_lead_inst_ag (wfΣt : wf Σt.1) Ξ ts Δ :
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst (fun Γ t T => lift_typing typing Σu Γ (TermTyp t T)) (cmd.(ind_params) ,,, Ξ) ts Δ ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) (md.(ind_params) ,,, (subst_context (List.rev k.2) 0 Ξ@[ui] ++ Γc))
    (map (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) ts)
    (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Ξ| + i) t@[ui])) Δ).
Proof.
  intros ha ci.
  have e : (fun t => subst (List.rev k.2) #|Ξ| t@[ui]) = (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui])
    by rw Nat.add_0_r.
  rw e.
  refine (ctx_inst_transport _ _ _ _ (fun n t => subst (List.rev k.2) (#|Ξ| + n) t@[ui]) _ _ ts Δ _ (tele_mapped_mapi _ _ ha) ci).
  - intros t0 T0 hj. refine (lift_TermTyp_map _ _ _ _ (fun t => subst (List.rev k.2) (#|Ξ| + 0) t@[ui]) _ _ _ _ hj).
    + intros a A ht. have hi := copy_univ_inst _ _ _ ht.
      rw subst_instance_app_ctx in hi. have h := copy_lead_term_ag wfΣt _ _ _ hi.
      rw subst_instance_length in h; rw Nat.add_0_r. exact h.
    + intros s. exists s@[ui]. reflexivity.
  - intros t0 n T0. rw !PCUICUnivSubst.subst_instance_subst /=.
    rw Nat.add_comm (Nat.add_comm _ (S n)) distr_subst_rec /= Nat.add_0_r. do 3 f_equal. lia.
Qed.
Local Abbreviation copy_indices_facts := (NestedMvpCtorTyping.copy_indices_facts (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_occ_index_tele := (NestedMvpCtorTyping.copy_occ_index_tele (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_caps_wf0_ag := (NestedMvpCtorTyping.copy_caps_wf0_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_arity_wf_g_ag := (NestedMvpCtorTyping.copy_arity_wf_g_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 onI hpa ue hue k cmd hcm hcons kc hcapsA (cvx:=cvx) (hcvx:=hcvx)) (only parsing).
Local Abbreviation copy_caps_closed_ag := (NestedMvpCtorTyping.copy_caps_closed_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 md (hup:=hup) wfΣ0 ue hue kc hcapsA) (only parsing).
Local Abbreviation copy_caps_rev := (NestedMvpCtorTyping.copy_caps_rev kc) (only parsing).
Local Abbreviation copy_target_tele_ag := (NestedMvpCtorTyping.copy_target_tele_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud onI ue hue k cmd hcm hcons kc mt0 hcapsA (cvx:=cvx) (hcvx:=hcvx)) (only parsing).

(** G6b: the captured variables instantiate the capture telescope. *)
Lemma copy_caps_all_ag (wfΣt : wf Σt.1) Ξ : wf_local Σt (md.(ind_params) ,,, (Ξ ++ Γc)) ->
  All2 (fun a nb => lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (TermTyp a nb.(nb_type))) (mvp_cap_args #|caps| #|Ξ|) caps.
Proof.
  intros hw.
  have h : All2 (fun a nb => lift_typing typing Σt (md.(ind_params) ,,, (Ξ ++ Γc)) (TermTyp a nb.(nb_type)))
    (map (fun j => tRel (#|Ξ| + j)) (seq 0 #|List.rev caps|)) (List.rev caps).
  { apply (All2_map_seq _ (fun j => tRel (#|Ξ| + j)) (List.rev caps) 0). intros j nb hj. cbn.
    have hnth : nth_error (md.(ind_params) ,,, (Ξ ++ Γc)) (#|Ξ| + j) = Some (nested_binder_decl nb).
    { rewrite /app_context -app_assoc nth_error_app_ge; [lia|]. replace (#|Ξ| + j - #|Ξ|) with j by lia.
      rewrite nth_error_app_lt.
      - rewrite copy_caps_len. apply nth_error_Some_length in hj. by rewrite List.length_rev in hj.
      - rewrite  /nested_binders_context -map_rev nth_error_map hj. reflexivity. }
    have ht := type_Rel Σt _ _ _ hw hnth. cbn [decl_type nested_binder_decl vass] in ht.
    have hin : In nb caps by apply in_rev; exact (nth_error_In _ _ hj).
    rewrite (lift_closed _ _ _ (copy_cap_typed_ag nb hin).2.1) in ht. split; [exact ht|].
    exists nb.(nb_sort). split; [exact (mvp_closed_typed_target wfΣt _ _ _ (copy_cap_typed_ag nb hin).1 (copy_cap_typed_ag nb hin).2.1 hw)|].
    constructor. cbn. split; exact I. }
  have h' := All2_rev _ _ _ _ _ h. rewrite List.rev_involutive List.length_rev in h'. exact h'.
Qed.
Local Abbreviation copy_caps_closedb_ag := (NestedMvpCtorTyping.copy_caps_closedb_ag (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 md (hup:=hup) ue hue kc hcapsA) (only parsing).

(** G5: index arguments checked by the leading-field restriction
    ([mvp_lead_instb], in [params ,,, Λ] after lowering [Ξ'] later fields)
    instantiate the copy's index telescope in the target, after
    [Ξ' ++ Λ] read under the key. *)
Lemma copy_index_inst_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc)) ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc))
    (map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) (subst_instance ui t)) idx)
    (List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw.
  destruct (copy_ix_facts _ _ hb hc) as (ha0 & hcl & huI & _).
  have ha : forall d, In d (List.rev (lift_context #|Λ| 0 bc.(ind_indices))) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. rewrite lift_context_alt in hd. apply In_nth_error in hd as [i hi].
    rewrite nth_error_mapi in hi. destruct (nth_error bc.(ind_indices) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. cbn. now rewrite (ha0 e (nth_error_In _ _ he)). }
  move: hl. rewrite /mvp_lead_instb_g /mvp_index_tele => /andP [hlow hck].
  have hlow' : forall t, In t idx -> lift0 #|Ξ'| (mvp_lower #|Ξ'| t) = t.
  { intros t ht. apply eqb_eq. exact (proj1 (forallb_forall _ _) hlow t ht). }
  have hu' : forallb (wf_universes Σu) (map (mvp_lower #|Ξ'|) idx).
  { rewrite forallb_map. apply forallb_forall. intros t ht.
    have := proj1 (forallb_forall _ _) hu t ht. rewrite -{1}(hlow' t ht) wf_universes_lift //. }
  have huΔ : forallb (fun d => wf_universes Σu d.(decl_type)) (List.rev (lift_context #|Λ| 0 bc.(ind_indices))).
  { rewrite forallb_rev lift_context_alt. apply forallb_forall. intros d hd. apply In_nth_error in hd as [i hi].
    rewrite nth_error_mapi in hi. destruct (nth_error bc.(ind_indices) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. rewrite [wf_universes _ _]wf_universes_lift. exact (proj1 (forallb_forall _ _) huI e (nth_error_In _ _ he)). }
  pose proof (hlic _ _ _ _ hck hwl hu' huΔ) as ci.
  have ci1 := copy_lead_inst_ag wfΣt Λ _ _ ha ci.
  have hw1 : wf_local Σt (md.(ind_params) ,,, (subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc) ,,, Ξ')
    by move: hw; rewrite /app_context -(app_assoc Ξ').
  have ha1 : forall d, In d (mapi (fun i => map_decl (fun t => subst (List.rev k.2) (#|Λ| + i) t@[ui]))
      (List.rev (lift_context #|Λ| 0 bc.(ind_indices)))) -> d.(decl_body) = None.
  { intros d hd. apply In_nth_error in hd as [i hi]. rewrite nth_error_mapi in hi.
    destruct (nth_error (List.rev (lift_context #|Λ| 0 bc.(ind_indices))) i) as [e|] eqn:he; cbn in hi; [|discriminate].
    injection hi as <-. cbn. now rewrite (ha e (nth_error_In _ _ he)). }
  have ci2 := ctx_inst_weaken_ctx _ Ξ' _ _ wfΣt hw1 ha1 ci1.
  rewrite {1}/app_context -app_assoc.
  have e : map (lift0 #|Ξ'|) (map (fun t => subst (List.rev k.2) #|Λ| t@[ui]) (map (mvp_lower #|Ξ'|) idx)) =
    map (fun t => subst (List.rev k.2) (#|Λ| + #|Ξ'|) t@[ui]) idx.
  { rewrite !map_map. apply map_ext_in. intros t ht.
    rewrite commut_lift_subst_rec; [lia|]. rewrite -PCUICUnivSubst.subst_instance_lift (hlow' t ht). reflexivity. }
  rewrite e in ci2.
  rewrite -[map (fun t => _) idx]map_id.
  refine (ctx_inst_transport _ _ _ _ (fun _ t => t) (fun t T h => h) (fun _ _ _ => eq_refl) _ _ _ _ ci2).
  split; [rewrite !mapi_length (List.length_rev (mvp_key_indices k bc)) (List.length_rev (lift_context _ _ _))
    mvp_key_indices_length lift_context_length //|].
  intros i d d' hd hd'. rewrite !nth_error_mapi in hd.
  destruct (nth_error (List.rev bc.(ind_indices)) i) as [e0|] eqn:he; cycle 1.
  { exfalso. apply nth_error_None in he. apply nth_error_Some_length in hd'.
    rewrite List.length_rev in he. rewrite List.length_rev mvp_key_indices_length in hd'. lia. }
  rewrite (rev_lift_context_nth _ _ _ _ he) /= in hd. injection hd as <-.
  have hj := mvp_key_indices_nth k bc i e0 he.
  have hce := closedn_ctx_rev_nth _ _ _ hcl hj.
  rewrite hj in hd'. injection hd' as <-.
  have hb0 := ha0 e0 (proj2 (in_rev _ _) (nth_error_In _ _ he)).
  destruct e0 as [na bd T s']; cbn in hb0. subst bd. rewrite /test_decl /= in hce.
  split; [reflexivity|split; [reflexivity|]]. cbn.
  rewrite PCUICUnivSubst.subst_instance_lift (Nat.add_comm #|Λ| i) -commut_lift_subst_rec; [lia|].
  rewrite (lift_closed #|Λ|); [exact hce|]. rewrite lift_closed; [exact hce|reflexivity].
Qed.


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

Lemma copy_late_typed_ag (wfΣt : wf Σt.1) Ξc T s :
  mvp_late_termb_g lsc cmd #|Ξc| T s -> wf_universes Σu T -> wf_local Σu cmd.(ind_params) ->
  wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- subst (List.rev k.2) #|Ξc| T@[ui] : tSort s@[ui].
Proof.
  intros hl8 hu0 hwp hw. rw /mvp_late_termb_g in hl8.
  destruct (andb_prop _ _ hl8) as [el' hc]. apply eqb_eq in el'.
  set (T' := mvp_lower #|Ξc| T) in el', hc.
  have hu : is_true (wf_universes Σu T') by rewrite -el' wf_universes_lift in hu0; exact hu0.
  have hs := hlsc _ _ _ _ hc hwp hu.
  have hi := copy_univ_inst _ _ _ hs. cbn [subst_instance subst_instance_constr] in hi.
  change (cmd.(ind_params)@[ui]) with (cmd.(ind_params)@[ui] ,,, []) in hi.
  have h2 := copy_lead_ag wfΣt [] _ _ hi. cbn in h2.
  have hw' : wf_local Σt (md.(ind_params) ,,, Γc ,,, Ξc) by move: hw; rewrite /app_context -(app_assoc Ξc).
  have h3 := weakening Σt (md.(ind_params) ,,, Γc) Ξc _ _ wfΣt hw' h2. cbn in h3.
  rewrite {1}/app_context -(app_assoc Ξc).
  rewrite -el' PCUICUnivSubst.subst_instance_lift.
  rewrite -(commut_lift_subst_rec T'@[ui] (List.rev k.2) #|Ξc| 0 0); [lia|]. exact (h3 _).
Qed.

(** Run 58 (option C): a late field checked in the parameters and the
    leading fields [Λ] of its constructor ([mvp_copy_late_term1b]), typed
    in the copy after the copies [subst_context (rev k.2) 0 Λ@[ui]] of the
    leading fields and the further fields [Ξ'']. *)
Lemma copy_late1_typed_ag (wfΣt : wf Σt.1) Ξ'' Λ T s :
  mvp_late_term1b_g lsc cmd Λ #|Ξ''| T s -> wf_universes Σu T -> wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  Σt ;;; md.(ind_params) ,,, ((Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc) |-
    subst (List.rev k.2) (#|Ξ''| + #|Λ|) T@[ui] : tSort s@[ui].
Proof.
  intros hl8 hu0 hwp hw. rewrite /mvp_late_term1b_g in hl8.
  destruct (andb_prop _ _ hl8) as [el' hc]. apply eqb_eq in el'.
  set (T' := mvp_lower #|Ξ''| T) in el', hc.
  have hu : is_true (wf_universes Σu T') by rewrite -el' wf_universes_lift in hu0; exact hu0.
  have hs := hlsc _ _ _ _ hc hwp hu.
  have hi := copy_univ_inst _ _ _ hs. cbn [subst_instance subst_instance_constr] in hi.
  rewrite subst_instance_app_ctx in hi.
  have h2 := copy_lead_ag wfΣt (subst_instance ui Λ) _ _ hi. rewrite subst_instance_length in h2. cbn in h2.
  set (SΛ := subst_context (List.rev k.2) 0 (subst_instance ui Λ)) in hw, h2 |- *.
  have ec : md.(ind_params) ,,, ((Ξ'' ++ SΛ) ++ Γc) = md.(ind_params) ,,, (SΛ ++ Γc) ,,, Ξ'' by rewrite /app_context -!app_assoc.
  rewrite ec in hw. rewrite ec.
  have h3 := weakening Σt (md.(ind_params) ,,, (SΛ ++ Γc)) Ξ'' _ _ wfΣt hw h2. cbn in h3.
  rewrite -el' PCUICUnivSubst.subst_instance_lift (Nat.add_comm #|Ξ''| #|Λ|).
  rewrite -(commut_lift_subst_rec T'@[ui] (List.rev k.2) #|Ξ''| #|Λ| 0); [lia|]. exact (h3 _).
Qed.
Local Abbreviation copy_body_ishape_g := (NestedMvpCtorTyping.copy_body_ishape_g k cmd hico) (only parsing).
Local Abbreviation copy_body_sort_wf := (NestedMvpCtorTyping.copy_body_sort_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 md wfΣ0 k cmd hcm hcons) (only parsing).
Local Abbreviation copy_lead_wf := (NestedMvpCtorTyping.copy_lead_wf (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md ue k cmd kc mt0) (only parsing).

(** G6b: the arguments of a copy occurrence after the parameters: the
    captured variables, then the index arguments. *)
Lemma copy_cap_index_inst_lift_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc q :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  q = #|Λ| + #|Ξ'| ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc))
    (mvp_cap_args #|caps| q ++ map (fun t => subst (List.rev k.2) q (subst_instance ui t)) idx)
    (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw ->.
  destruct (copy_indices_facts _ _ hb hc) as (hcl & _ & _).
  apply ctx_inst_closed_prefix.
  - exact copy_caps_closedb_ag.
  - intros s0 k0. apply closed_tele_subst_k. exact hcl.
  - have h := copy_caps_all_ag wfΣt (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) hw.
    rewrite length_app subst_context_length subst_instance_length Nat.add_comm in h. exact h.
  - have hw' : wf_local Σt (md.(ind_params) ,,, (Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ) ++ Γc))
      by rewrite app_assoc.
    have ci := copy_index_inst_ag wfΣt Λ Ξ' idx b0 bc hb hc hl hwl hu hw'. rewrite app_assoc in ci.
    exact ci.
Qed.

Lemma copy_cap_index_inst_ag (wfΣt : wf Σt.1) (Λ Ξ' : context) idx b0 bc q :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, Λ) #|Ξ'| idx (mvp_index_tele #|Λ| bc) ->
  wf_local Σu (cmd.(ind_params) ,,, Λ) ->
  forallb (wf_universes Σu) idx ->
  wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc)) ->
  q = #|Λ| + #|Ξ'| ->
  ctx_inst (typing Σt)
    (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc))
    (mvp_cap_args #|caps| q ++ map (fun t => subst (List.rev k.2) q (subst_instance ui t)) idx)
    (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)).
Proof.
  intros hb hc hl hwl hu hw hq.
  exact (ctx_inst_impl _ _ _ _ _ (copy_cap_index_inst_lift_ag wfΣt Λ Ξ' idx b0 bc q hb hc hl hwl hu hw hq) (fun t T h => unlift_TermTyp h)).
Qed.
Local Abbreviation copy_cinv4 := (NestedMvpCtorTyping.copy_cinv4 (hxf:=hxf) target k) (only parsing).
Local Abbreviation copy_born_lead := (NestedMvpCtorTyping.copy_born_lead) (only parsing).
Local Abbreviation copy_born_beta := (NestedMvpCtorTyping.copy_born_beta target k) (only parsing).
Local Abbreviation copy_born_ok_t := (NestedMvpCtorTyping.copy_born_ok_t (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_params_wf := (NestedMvpCtorTyping.copy_params_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_args_wf := (NestedMvpCtorTyping.copy_args_wf (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 wfΣ0 k cmd hcm) (only parsing).
Local Abbreviation copy_prepend_fields := (NestedMvpCtorTyping.copy_prepend_fields (hxf:=hxf) Σ0 kn target md cps) (only parsing).

Lemma copy_prepend_typed_ag (wfΣt : wf Σt.1) ri s Γ view :
  wf_local Σt Γ ->
  nested_constructor_typed Σt target uabs o ri s (Γ ,,, Γc) view ->
  nested_constructor_typed Σt target uabs o ri s Γ (nested_parameters_prepend caps view).
Proof.
  have gen : forall cs, (forall nb, In nb cs -> (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
      (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance))) ->
    forall Γ0, wf_local Σt Γ0 ->
    nested_constructor_typed Σt target uabs o ri s (Γ0 ,,, nested_binders_context cs) view ->
    nested_constructor_typed Σt target uabs o ri s Γ0 (nested_parameters_prepend cs view).
  { induction cs as [|b bs IH]; intros hc Γ0 hw h; [exact h|].
    cbn [nested_parameters_prepend].
    destruct (hc b (or_introl eq_refl)) as [ht [hcl hr]].
    have hl : lift_typing typing Σt Γ0 (j_vass_s b.(nb_name) (nested_field_target target uabs o (nfv_constant b.(nb_type))) b.(nb_sort)).
    { split; [exact tt|]. exists b.(nb_sort). split; [exact (mvp_closed_typed_target wfΣt _ _ _ ht hcl hw)|].
      constructor. split; [reflexivity|exact hr]. }
    constructor; [exact hl|].
    apply IH; [intros nb hin; apply hc; now right|apply localenv_cons_abs; [exact hw|exact hl]|].
    move: h. rewrite /nested_binders_context /app_context /= -app_assoc. exact id. }
  intros hw h. exact (gen caps copy_cap_typed_ag Γ hw h).
Qed.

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

Lemma copy_fields_typed_gbl_f_ag (wfΣt : wf Σt.1) (A : context) (g : nat) (res : nat -> list term) (ri : nat) (s : sort)
  (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbg : copy_born_lead A fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hcix : forall b cb, nth_error cmd.(ind_bodies) b = Some cb ->
     mvp_copy_ix_wb mvp_wx cvx ue D k cb)
  (hbody : forall d, In d A -> d.(decl_body) = None)
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hfix : copy_fix_ok A g L G fb)
  (hrec : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) = false ->
     fb #|Ξ1| d.(decl_type) = None ->
     (∑ b idx cb, (cls #|Ξ1| d.(decl_type) = mk_rec b idx) × ((nth_error cmd.(ind_bodies) b = Some cb) ×
       ((cb.(ind_sort) = d.(decl_sort)) ×
        mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (#|Ξ1| - g) idx
          (mvp_index_tele (g) cb)))) +
     (∑ na s1 s2 X b idx cb, (cls #|Ξ1| d.(decl_type) = mk_pi na s1 s2 X b idx) × (nth_error cmd.(ind_bodies) b = Some cb) ×
       (cb.(ind_sort) = s2) × (Sort.sort_of_product s1 s2 = d.(decl_sort)) × mvp_copy_late_termb D cmd #|Ξ1| X s1 ×
       mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (g) A)) (S (#|Ξ1| - g)) idx
          (mvp_index_tele (g) cb)))
  (R : context -> context -> Type) (hRS : copy_ctx_step fb R)
  (hborn : copy_born_ok_f A fb P R)
  (hres : forall Ξ', #|Ξ'| = #|A| - g ->
     wf_local Σt (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc)) ->
     nested_constructor_typed Σt target uabs o ri s
       (md.(ind_params) ,,, ((Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ++ Γc))
       (ncv_result (res #|A|))) :
  forall T Ξ1 Ξc, A = Ξ1 ++ T -> #|Ξc| = #|Ξ1| -> wf_local Σt (md.(ind_params) ,,, (Ξc ++ Γc)) ->
  (#|Ξ1| <= g -> Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev Ξ1))) ->
  (g <= #|Ξ1| -> ∑ Ξ', Ξc = Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (firstn (g) A)))) ->
  (G Ξ1 -> forall i A0, nth_error (L Ξ1) i = Some A0 -> closedn 0 A0 ->
     Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- tRel i : A0) ->
  copy_cinv4f fb P Ξ1 Ξc -> R Ξ1 Ξc ->
  nested_constructor_typed Σt target uabs o ri s (md.(ind_params) ,,, (Ξc ++ Γc))
    (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) #|Ξ1|
       (csf #|Ξ1| (mvp_inst_sorts ui T)) res).
Proof.
  set (Λ := List.rev (firstn g A)).
  have hgA : g <= #|A| by have := mvp_lead_le C A; lia.
  have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
  have hlSΛ : #|subst_context (List.rev k.2) 0 (subst_instance ui Λ)| = g
    by rewrite subst_context_length subst_instance_length hlΛ.
  induction T as [|d T IH]; intros Ξ1 Ξc eA hl hw hinv1 hinv2 hinv3 hinv4 hinv5; cbn [mvp_inst_sorts map]; rewrite ?hcf0 ?hcfS; cbn [mvp_fields].
  - rw app_nil_r in eA. subst A. destruct (hinv2 hgA) as [Ξ' ->].
    apply hres; [|exact hw]. rewrite length_app hlSΛ in hl. lia.
  - change (map _ T) with (mvp_inst_sorts ui T). cbn [mvp_set_sort decl_name decl_sort decl_type].
    set (σ0 := mvp_copy_sort_sh_ft _ _ _ _ _ _ _ _).
    have hinv5' : R (Ξ1 ++ [d]) (vass d.(decl_name) σ0
      (nested_field_target target uabs o (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type))) :: Ξc)
      := hRS Ξ1 d Ξc hinv5.
    have hT' := hT Ξ1 d T eA.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    have hd' : A = (Ξ1 ++ [d]) ++ T by rw eA -app_assoc.
    have el : S #|Ξ1| = #|Ξ1 ++ [d]| by rw length_app /=; lia.
    have hnth : nth_error A #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hlc : #|Ξc ++ Γc| = #|caps| + #|Ξ1| by rewrite length_app copy_caps_len hl; lia.
    pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have htyi := copy_inst_typing _ _ _ hne hty.
    rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
    (* the invariants after the field, whatever its target [t] *)
    have hsnoc : forall σ t, #|Ξ1| < g -> σ = d.(decl_sort)@[ui] -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui] ->
      vass d.(decl_name) σ t :: Ξc = subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros σ t hq -> ->. rw (hinv1 ltac:(lia)) List.rev_app_distr /=. change (d :: List.rev Ξ1) with (List.rev Ξ1 ,, d).
      change (subst_instance ui (List.rev Ξ1 ,, d))
        with (subst_instance ui (List.rev Ξ1) ,, map_decl_su (subst_instance ui) (subst_instance ui) d).
      rw subst_context_snoc0 subst_instance_length List.length_rev. f_equal.
      destruct d as [na [bd|] ty sd]; cbn in hbd |- *; [discriminate|reflexivity]. }
    have hinv1' : forall σ t, (#|Ξ1| < g -> σ = d.(decl_sort)@[ui]) ->
      (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      #|Ξ1 ++ [d]| <= g -> vass d.(decl_name) σ t :: Ξc =
        subst_context (List.rev k.2) 0 (subst_instance ui (List.rev (Ξ1 ++ [d]))).
    { intros σ t hσ ht h. rewrite length_app /= in h. apply hsnoc; [lia|apply hσ; lia|apply ht; lia]. }
    have hinv2' : forall σ t, (#|Ξ1| < g -> σ = d.(decl_sort)@[ui]) ->
      (#|Ξ1| < g -> t = subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      g <= #|Ξ1 ++ [d]| -> ∑ Ξ', vass d.(decl_name) σ t :: Ξc =
        Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
    { intros σ t hσ ht h. rewrite length_app /= in h.
      destruct (le_lt_dec g #|Ξ1|) as [hg|hg].
      - destruct (hinv2 hg) as [Ξ' eΞ]. exists (vass d.(decl_name) σ t :: Ξ'). now rw eΞ.
      - exists []. rewrite app_nil_l /Λ. have eg : g = #|Ξ1 ++ [d]| by rewrite length_app /=; lia.
        rewrite eg hd' List.firstn_app Nat.sub_diag List.firstn_O app_nil_r List.firstn_all.
        apply hsnoc; [lia|apply hσ; lia|apply ht; lia]. }
    (* G7c-2a: a fixed field that is not a β-field enters the domains with its own type *)
    have hinv3' : forall (σ : sort) t, wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc)) ->
        (G (Ξ1 ++ [d]) -> fb #|Ξ1| d.(decl_type) = None -> no_ind_occ C d.(decl_type) = true ->
        mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
        closedn 0 (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
        Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc) |- tRel 0 :
          subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) ->
      G (Ξ1 ++ [d]) ->
      forall i A0, nth_error (L (Ξ1 ++ [d])) i = Some A0 -> closedn 0 A0 ->
      Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σ t :: Ξc) ++ Γc) |- tRel i : A0.
    { intros σ t hwn ht hnb i A0. destruct (hGL Ξ1 d hnb) as [hnb1 [e0 [eL he]]]. rewrite eL. destruct i as [|i]; cbn [nth_error].
      - intros [= <-] hcl0. destruct (he hcl0) as [hfN ee]. move: hcl0. rewrite ee /mvp_beta_fdom /mvp_fdom /mvp_beta_spec.
        destruct (no_ind_occ k.1.1 d.(decl_type)) eqn:hn; cbn [andb]; [|discriminate].
        destruct (mvp_beta target _) eqn:hb; [discriminate|].
        intros hcl. first [exact (ht hnb hfN hn hb hcl)|exact (ht hnb hfN hn eq_refl hcl)].
      - intros h hcl.
        have h0 := weakening (gcc := gcc) Σt (md.(ind_params) ,,, (Ξc ++ Γc)) [vass d.(decl_name) σ t] _ _ wfΣt hwn (hinv3 hnb1 i A0 h hcl).
        change (lift0 #|[vass d.(decl_name) σ t]| (tRel i)) with (tRel (S i)) in h0.
        rewrite (lift_closed _ _ _ hcl) in h0. exact h0. }
    (* run 63: the copy context records the generic fixed fields *)
    have hinv4' : forall (σ : sort) t, (no_ind_occ C d.(decl_type) = true -> P #|Ξ1| -> fb #|Ξ1| d.(decl_type) = None ->
        t = fxt (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui])) ->
      copy_cinv4f fb P (Ξ1 ++ [d]) (vass d.(decl_name) σ t :: Ξc).
    { intros σ t ht.
      exact (mvp_inv_snoc Ξ1 d Ξc (vass d.(decl_name) σ t)
        (fun j dj o => P j -> no_ind_occ C dj.(decl_type) = true -> fb j dj.(decl_type) = None ->
           option_map decl_type o = Some (fxt (subst (List.rev k.2) j dj.(decl_type)@[ui])))
        hinv4 (fun hp hn hf => f_equal Some (ht hn hp hf))). }
    destruct (fb #|Ξ1| d.(decl_type)) as [v|] eqn:hfbv.
    { (* run 63: a born field (after the lead) *)
      have hq : g <= #|Ξ1| := hbg Ξ1 d T v eA hfbv.
        have egb : mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type) = v by rewrite /mvp_copy_field_gbft hfbv.
        rewrite egb in hinv5'. rw egb. clear egb.
        destruct (hborn Ξ1 d T v Ξc eA hfbv hl hw hinv4 hinv5) as [hty' hrelσ].
        have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
        have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σ0 (nested_field_target target uabs o v) :: Ξc) ++ Γc))
          by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
        econstructor.
        * exact hlt.
        * rw el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- exact hwn.
          -- exact (fun h => False_ind _ (mvp_snoc_gt Ξ1 d g hq h)).
          -- exact (fun _ => hinv2' _ _ (fun h => False_ind _ (mvp_lt_le_false _ _ h hq)) (fun h => False_ind _ (mvp_lt_le_false _ _ h hq))
               (mvp_snoc_ge Ξ1 d g hq)).
          -- apply hinv3'; [exact hwn|]. intros _ hfN. congruence.
          -- apply hinv4'. intros _ _ hn'. congruence.
          -- exact hinv5'. }
    have egb : mvp_copy_field_gbft cso fxt kc base vc fb C cmd k #|Ξ1| d.(decl_type) = mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type)
      by rewrite /mvp_copy_field_gbft hfbv.
    rewrite egb in hinv5'. rw egb. clear egb.
    destruct (no_ind_occ C d.(decl_type)) eqn:hno.
    + destruct (hfix Ξ1 d T Ξc eA hno hfbv hl hw hinv1 hinv2 hinv3) as [[hX' hσg] [hty' [hrelσ hrel0]]].
      set (X := subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) in *.
      set (FN := fxt X) in *.
      set (σN := fxs X d.(decl_sort)@[ui]) in *.
      have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
        vc (mvp_view_of_term target (mvp_instance md) FN)
        by rw /mvp_copy_field_gft copy_classify_fixed.
      have eft : nested_field_target target uabs o
        (vc (mvp_view_of_term target (mvp_instance md) FN)) = FN.
      { change (abstract_ind_instance mt) with (mvp_instance md).
        rewrite hvc. apply mvp_view_of_term_target. }
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
      have eσ : σ0 = σN
        by rewrite /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rewrite copy_classify_fixed.
      rewrite eσ in hinv5' |- *. clear eσ σ0.
      have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc))
        by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
      rewrite ef in hinv5'. rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- exact hwn.
        -- apply hinv1'; [exact hσg|exact hX'].
        -- apply hinv2'; [exact hσg|exact hX'].
        -- apply hinv3'; [exact hwn|]. intros _ _ _ hb hclX. exact (hrel0 hb hclX).
        -- apply hinv4'. intros _ _ _. reflexivity.
        -- rewrite eft in hinv5'. exact hinv5'.
    + have hq : g <= #|Ξ1|.
      { destruct (Nat.leb_spec g #|Ξ1|) as [h|h]; [exact h|].
        have := mvp_lead_spec C A _ _ hnth ltac:(lia). now rw hno. }
      destruct (hinv2 hq) as [Ξ' eΞ].
      have hlΞ' : #|Ξ'| = #|Ξ1| - g by rewrite -hl eΞ length_app hlSΛ; lia.
      have h1 := copy_univ_typing _ _ _ hne hty.
      have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
      have hwΛ : wf_local Σu (cmd.(ind_params) ,,, Λ) by exact (copy_lead_wf A g Ξ1 (d :: T) eA hq (typing_wf_local h1)).
      have hu : is_true (wf_universes Σu d.(decl_type)) by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
      destruct (hrec Ξ1 d T eA hno hfbv) as [(b & idx & cb & hcl & hcb & hs & hli)|(na & s1 & s2 & X & b & idx & cb & hcl & hcb & hs2 & hsp & hlX & hli)];
        cycle 1.
      { (* a recursive field [forall x : X, C ... idx] *)
        destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ hcl) as [eB _].
        have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
          nfv_product na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) (subst (List.rev k.2) #|Ξ1| X@[ui])
            (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + S #|Ξ1|))
              (mvp_cap_args #|caps| (S #|Ξ1|) ++ map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) (base + b))
          by rw /mvp_copy_field_gft hcl.
        destruct (hcpb _ _ hcb) as [bt [hcb' [ebs ebi]]].
        set (j := #|ind_bodies md| + (base + b)) in hcb'.
        rewrite eB in hu. cbn in hu. destruct (andb_prop _ _ hu) as [hus1 hu1]; destruct (andb_prop _ _ hu1) as [hus2 hu2]; destruct (andb_prop _ _ hu2) as [huX huB].
        have huidx : forallb (wf_universes Σu) idx.
        { move: huB. rewrite /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
        rewrite -hl in hlX.
        have hX := copy_late_typed_ag wfΣt Ξc X s1 (mvp_late_termb_g_of D lsc hlsc_of cmd _ X s1 hlX) huX hwp hw. rewrite hl in hX.
        have hr : isSortRel s1@[ui] na.(binder_relevance) by rewrite eB in htyi; exact (prod_dom_rel htyi).
        set (X' := subst (List.rev k.2) #|Ξ1| X@[ui]) in ef, hX |- *.
        have hlX' : lift_typing typing Σt (md.(ind_params) ,,, (Ξc ++ Γc)) (j_vass_s na X' s1@[ui]).
        { split; [exact tt|]. exists s1@[ui]. split; [exact hX|]. constructor. split; [reflexivity|exact hr]. }
        have hw' : wf_local Σt (md.(ind_params) ,,, ((vass na s1@[ui] X' :: Ξc) ++ Γc)) by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlX'].
        have hlcS : #|(vass na s1@[ui] X' :: Ξc) ++ Γc| = #|caps| + S #|Ξ1| by cbn [length app]; rewrite hlc; lia.
        have hwf2 : wf_sort Σ s2@[ui] by rw -hs2; exact (copy_body_sort_wf _ _ hcb).
        set (idx' := map (fun t => subst (List.rev k.2) (S #|Ξ1|) t@[ui]) idx) in ef |- *.
        have hB : Σt ;;; md.(ind_params) ,,, ((vass na s1@[ui] X' :: Ξc) ++ Γc) |-
          tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx')) :
          tSort (mvp_cap_sort_t cso caps ui cmd s2@[ui]).
        { rw -hs2 -hlcS. rewrite -ebs. apply (mvp_type_iind _ j _ _ hcb'); [rewrite ebs; apply copy_key_sort_wf_g_t_ag; rw hs2; exact hwf2|exact hw'|].
          rewrite ebi.
          match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k cb)) end;
            [|rewrite -(copy_target_tele_ag _ _ #|md.(ind_params)| #|(vass na s1@[ui] X' :: Ξc) ++ Γc| hcb (hcix _ _ hcb)); reflexivity].
          move: hw'. rewrite eΞ => hw'.
          refine (copy_cap_index_inst_ag wfΣt Λ (vass na s1@[ui] X' :: Ξ') idx b cb (S #|Ξ1|) hcb (hcix _ _ hcb) _ hwΛ huidx hw' _).
          - cbn [length]. rewrite hlΞ' hlΛ. exact hli.
          - cbn [length]. lia. }
        have hty' : Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |-
          tProd na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx'))) :
          tSort (Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui])).
        { apply type_Prod; [exact hlX'|exact hB]. }
        have eft : nested_field_target target uabs o (nfv_product na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X'
          (nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + S #|Ξ1|)) (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx') (base + b))) =
          tProd na s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]) X' (tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + S #|Ξ1|) ++ (mvp_cap_args #|caps| (S #|Ξ1|) ++ idx'))).
        { cbn [nested_field_target]. rw /j /mvp_originals length_map. reflexivity. }
        have er : relevance_of_sort (Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui])) =
          relevance_of_sort d.(decl_sort) by rewrite -hsp !relevance_sort_of_product copy_key_sort_rel_t.
        have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ er hT' hty'.
        have eσ : σ0 = Sort.sort_of_product s1@[ui] (mvp_cap_sort_t cso caps ui cmd s2@[ui]).
        { rewrite /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rewrite hcl.
          destruct (mvp_cap_sorts_okb_t cso _ _ _) eqn:eo; [|reflexivity].
          rewrite (mvp_cap_sort_t_id cso _ _ _ _ eo) -hsp. apply PCUICUnivSubst.product_subst_instance. }
        rewrite eσ in hinv5' |- *. clear eσ σ0.
        rewrite ef in hinv5'. rw ef. econstructor.
        * rw eft. exact hlt.
        * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
          -- exact hd'.
          -- cbn. rw length_app /=. lia.
          -- apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|rewrite -el; exact hlt].
          -- apply hinv1'; lia.
          -- apply hinv2'; lia.
          -- apply hinv3'; [apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|rewrite -el; exact hlt]|].
             intros _ _ hn'. congruence.
          -- apply hinv4'. intros hn'. congruence.
          -- rewrite eft el in hinv5'. exact hinv5'. }
      destruct (mvp_classify_rec _ _ _ _ _ _ _ _ hcl) as [eT _].
      set (idx' := map (fun t => subst (List.rev k.2) #|Ξ1| t@[ui]) idx).
      have ef : mvp_copy_field_gft cso fxt kc base vc C cmd k #|Ξ1| d.(decl_type) =
        nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at (mvp_npars md) (#|caps| + #|Ξ1|)) (mvp_cap_args #|caps| #|Ξ1| ++ idx') (base + b)
        by rw /mvp_copy_field_gft hcl.
      destruct (hcpb _ _ hcb) as [bt [hcb' [ebs ebi]]].
      set (j := #|ind_bodies md| + (base + b)) in hcb'.
      have huidx : forallb (wf_universes Σu) idx.
      { move: hu. rewrite eT /wf_universes /= forallb_app => /andP [_ /andP [_ h]]. exact h. }
      have hwf : wf_sort Σ d.(decl_sort)@[ui].
      { apply (mvp_wf_sort_source (cmd.(ind_params)@[ui] ,,, subst_instance ui (List.rev Ξ1)) d.(decl_type)@[ui]).
        exact (weakening_env_typing Σ _ _ _ htyi Σs.1 mvp_wf_source (nested_arities_extends Σ kn md)). }
      have hty' : Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |-
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + #|Ξ1|) ++ (mvp_cap_args #|caps| #|Ξ1| ++ idx')) :
        tSort (mvp_cap_sort_t cso caps ui cmd d.(decl_sort)@[ui]).
      { rw -hs -hlc. rewrite -ebs. apply (mvp_type_iind (Ξc ++ Γc) j _ _ hcb'); [rewrite ebs; apply copy_key_sort_wf_g_t_ag; rw hs; exact hwf|exact hw|].
        rewrite ebi.
        match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k cb)) end;
          [|rewrite -(copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξc ++ Γc| hcb (hcix _ _ hcb)); reflexivity].
        move: hw. rewrite eΞ => hw'.
        refine (copy_cap_index_inst_ag wfΣt Λ Ξ' idx b cb #|Ξ1| hcb (hcix _ _ hcb) _ hwΛ huidx hw' _).
        - rewrite hlΞ' hlΛ. exact hli.
        - lia. }
      have eft : nested_field_target target uabs o (nfv_container (mkInd C b) k.1.2 k.2
        (mvp_params_at (mvp_npars md) (#|caps| + #|Ξ1|)) (mvp_cap_args #|caps| #|Ξ1| ++ idx') (base + b)) =
        tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| (#|caps| + #|Ξ1|) ++ (mvp_cap_args #|caps| #|Ξ1| ++ idx')).
      { cbn [nested_field_target]. rw /j /mvp_originals length_map. reflexivity. }
      have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ (copy_key_sort_rel_t d.(decl_sort)) hT' hty'.
      have eσ : σ0 = mvp_cap_sort_t cso caps ui cmd d.(decl_sort)@[ui]
        by rewrite /σ0 /mvp_copy_sort_sh_ft; cbn [decl_type decl_sort]; rewrite hcl.
      rewrite eσ in hinv5' |- *. clear eσ σ0.
      rewrite ef in hinv5'. rw ef. econstructor.
      * rw eft. exact hlt.
      * rw eft el. eapply (IH (Ξ1 ++ [d]) (vass _ _ _ :: Ξc)).
        -- exact hd'.
        -- cbn. rw length_app /=. lia.
        -- apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
        -- apply hinv1'; lia.
        -- apply hinv2'; lia.
        -- apply hinv3'; [apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt]|].
           intros _ _ hn'. congruence.
        -- apply hinv4'. intros hn'. congruence.
        -- rewrite eft in hinv5'. exact hinv5'.
Qed.

Theorem copy_ncc_typed_genlx_f_ag (wfΣt : wf Σt.1)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb C cmd 0) = true) (hro : mvp_order_gb lsc ue D target C k cmd = true)
  (hlead : mvp_copy_lead_gb lic C cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view) (P : nat -> Prop)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ C d.(decl_type) = false ->
     fb q d.(decl_type) = None -> cls q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hfix : copy_fix_ok (List.rev c.(cstr_args)) g L G fb)
  (R : context -> context -> Type) (hRS : copy_ctx_step fb R) (hR0 : R [] [])
  (hborn : copy_born_ok_f (List.rev c.(cstr_args)) fb P R) :
  nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_wb_spec _ _ ue D k cmd hcix.
  destruct (mvp_copy_lead_gb_spec _ C cmd hlead bc c hbI hcI) as [hlf hlr].
  (* G6: the lead stops at the first β-field *)
  (* Run 30 (S2): the lead also stops at the first S2 field (a lifted
     reference to the block, whose copy field is the body of the lift);
     when the container has indices no constructor has an S2 field and
     the lead is the β-lead *)
  have [hs2g hs2f] := mvp_s2_key_okb_spec D target mvp_ssw k cmd hs2k bc c hbI hcI.
  set (gs := mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) in *.
  have [hlf0 hlr0] : (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn gs (List.rev c.(cstr_args)))) gs #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn gs (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - gs) c.(cstr_indices) (mvp_index_tele gs bc).
  { destruct (mvp_cmd_index_freeb cmd) eqn:hfr.
    - have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
      { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
      have hfree : mvp_index_free cmd.
      { apply mvp_index_free_of. apply forallb_forall => cb hcb. by rewrite (hind cb hcb). }
      have hci : c.(cstr_indices) = [].
      { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
      split; [intros; apply mvp_lead_fieldb_g_free; [intros; apply (mvp_lic_le_nil D lic hlic_of)|exact hfree|exact hind]|].
      rewrite hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
    - have eg0 : gs = mvp_blead target k 0 (List.rev c.(cstr_args)) by destruct hs2g as [h|h]; [discriminate|exact h].
      set (gb := mvp_blead target k 0 (List.rev c.(cstr_args))) in eg0.
      rewrite eg0. clear eg0.
      have hbfree : mvp_beta_idx_okb D target (Some []) k cmd \/ mvp_blead_gb lic target k cmd.
      { destruct hbfree0 as [h|h]; [|right; exact h].
        move: h => /mvp_beta_idx_okb_y_inv [h|[_ [_ h]]]; [left; exact h|right].
        exact (mvp_blead_gb_mono (mvp_lead_cvic (mvp_copy_cvy D) D) lic hlic_of target k cmd h). }
      move: hbfree => [hbfree|hbly]; last first.
      { (* run 53: the β-lead checks with the δβ oracle [mvp_copy_cvy];
           run 118, 119: or with the lead check [lic] *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { by move: hbly => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2]. }
      move: hbfree. rewrite /mvp_beta_idx_okb hfr /=. move/orP => [hbfree|hbl].
      + have hnb := proj1 (mvp_ctors_allb_spec cmd _) hbfree bc c hbI hcI.
        have eg : gb = mvp_lead C (List.rev c.(cstr_args)) := mvp_blead_no_beta target k 0 _ hnb.
        rewrite eg. split; [exact hlf|exact hlr].
      + (* G7c-2b: the lead checks were asked at the β-lead *)
        have hbl' : mvp_lead_ctorb_at_g lic C cmd gb bc c.
        { move/orP: hbl => [hbl|/andP [_ hbl]];
            move: hbl => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI) hbl.
          - exact (mvp_lead_ctorb_at_g_mono _ _ hlic_of C cmd gb bc c (mvp_lead_ctorb_at_cv_of_app (mvp_copy_cvy D) D C cmd gb bc c (mvp_lead_ctorb_at_app D C cmd gb bc c hbl))).
          - (* gate gap (c-idx): the lead checks with the conversion oracle *)
            exact (mvp_lead_ctorb_at_g_mono _ _ (fun Γ0 ts0 Δ0 h0 => hlic_of Γ0 ts0 Δ0 (mvp_lead_cvic_mono _ _ (mvp_copy_cvy_of D) D Γ0 ts0 Δ0 h0)) C cmd gb bc c hbl). }
        have [h1 h2] := mvp_lead_ctorb_at_g_spec _ C cmd gb bc c hbl'. split; [exact h1|exact h2]. }
  have [hlf' hlr'] : (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic C cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc).
  { destruct (Nat.lt_ge_cases g gs) as [hlt|hge]; [exact (hglead hlt)|].
    have -> : g = gs by lia. split; [exact hlf0|exact hlr0]. }
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  rw mvp_params_context.
  apply (copy_prepend_typed_ag wfΣt); [exact mvp_params_wf_target|]. rw mvp_inst_sorts_rev.
  change (md.(ind_params) ,,, Γc) with (md.(ind_params) ,,, ([] ++ Γc)).
  refine (copy_fields_typed_gbl_f_ag wfΣt (List.rev c.(cstr_args)) g _ _ (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    fb P L G hLlen hGL hbg hGb hne hcixb _ hT _ hfix _ R hRS hborn _
    (List.rev c.(cstr_args)) [] [] eq_refl eq_refl _ _ _ _ _ hR0).
  - exact hbody.
  - exact (Nat.le_trans _ _ _ hgs (mvp_slead_lead target mvp_ssw k 0 _)).
  - intros Ξ1 d Ξ2 eA hd hfb.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hlfd := hlf' Ξ1 d Ξ2 eA.
    destruct (cls #|Ξ1| d.(decl_type)) as [b idx|na s1 s2 X b idx| ] eqn:hcl.
    + left. destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * exists b, idx, cb. split; [reflexivity|split; [exact hcb|split]].
        -- destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
             as [cb' [e1 e2]]. congruence.
        -- exact (mvp_lead_fieldb_g_rec _ C cmd _ _ _ _ _ _ _ hlfd hcl hcb).
      * exfalso.
        destruct (proj1 (mvp_rec_sorts_okb_spec C cmd 0 _) (proj1 (mvp_ctors_allb_spec cmd _) hrs bc c hbI hcI) _ d b idx hn hcl)
          as [cb' [e1 e2]]. congruence.
    + right. have hpi := mvp_order_gb_pi lsc ue D target C k cmd hro bc c hbI hcI Ξ1 d Ξ2 na s1 s2 X b idx eA hcl.
      destruct (nth_error cmd.(ind_bodies) b) as [cb|] eqn:hcb.
      * destruct hpi as [hlX hex].
        have [e1 e2] : cb.(ind_sort) = s2 /\ Sort.sort_of_product s1 s2 = d.(decl_sort).
        { destruct hex as (cb' & hcb' & e1 & e2). injection hcb' as ->. now split. }
        exists na, s1, s2, X, b, idx, cb.
        exact (eq_refl, (hcb, (e1, (e2, (hlX, mvp_lead_fieldb_g_pi _ C cmd _ _ _ _ _ _ _ _ _ _ _ hlfd hcl hcb))))).
      * exfalso. destruct hpi as [_ hex]. destruct hex as (cb' & hcb' & _). congruence.
    + exfalso. exact (hrf _ d hn hd hfb hcl).
  - intros Ξ' hl hw. constructor.
    set (A := List.rev c.(cstr_args)) in *. set (Λ := List.rev (firstn g A)) in *.
    have hgA : g <= #|A| := Nat.le_trans _ _ _ hgs (mvp_slead_le target mvp_ssw k 0 A).
    have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
    destruct (hcpb _ _ hb) as [bt [hc [ebs ebi]]].
    have e1 : #|caps| + #|A| = #|(Ξ' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ)) ++ Γc|
      by rewrite !length_app subst_context_length subst_instance_length hlΛ copy_caps_len; lia.
    rewrite e1 -ebs. apply (mvp_type_iind _ _ _ _ hc); [rewrite ebs; exact (copy_key_sort_wf_g_t_ag _ (copy_body_sort_wf _ _ hb))|exact hw|].
    rewrite ebi.
    match goal with |- ctx_inst _ _ _ ?D => replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)) end;
      [|symmetry; exact (copy_target_tele_ag _ _ _ _ hb (hcixb _ _ hb))].
    rewrite /mvp_copy_cindices.
    have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
    have hwΛ := copy_lead_wf A _ A [] (eq_sym (app_nil_r A)) hgA hwA.
    have hu : forallb (wf_universes Σu) c.(cstr_indices).
    { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
      exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
    refine (copy_cap_index_inst_ag wfΣt Λ Ξ' _ b0 bc #|A| hb (hcixb _ _ hb) _ hwΛ hu hw _).
    + rewrite hl hlΛ. exact hlr'.
    + rewrite hl hlΛ. lia.
  - exact (copy_caps_wf_tgt_ag wfΣt _ mvp_params_wf_target).
  - intros _. reflexivity.
  - intros h. exists []. cbn in h. have -> : g = 0 by lia.
    reflexivity.
  - intros _ i A0 h. exfalso. have hl0 := hLlen []. destruct (L []) as [|x0 l0]; [by destruct i|discriminate hl0].
  - intros j0 dj h. by rewrite nth_error_nil in h.
Qed.

End CopyF.
Local Abbreviation copy_cinv4f := (NestedMvpCtorTyping.copy_cinv4f k) (only parsing).
Local Abbreviation copy_born_ok_f := (NestedMvpCtorTyping.copy_born_ok_f (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k cmd kc (cso:=cso)) (only parsing).
Local Abbreviation copy_ctx_step := (NestedMvpCtorTyping.copy_ctx_step (hxf:=hxf) Σ0 kn target md cps k cmd kc (cso:=cso) base vc) (only parsing).
Local Abbreviation copy_fix_at := (NestedMvpCtorTyping.copy_fix_at (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps kc) (only parsing).
Local Abbreviation copy_fix_ok := (NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc) (only parsing).

Lemma copy_fix_ok_beta_ag {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound xo) (wfΣt : wf Σt.1) (A : context) (g g1 : nat) (hg1 : g1 <= g)
  (fb : nat -> term -> option nested_field_view) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGb : forall (Ξ1 : context) d Ξ2 t', A = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' -> G Ξ1)
  (hne : cmd.(ind_bodies) <> [])
  (hT : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)))
  (hgl : g <= mvp_lead C A)
  (hgb : forall i d, nth_error A i = Some d -> i < g -> mvp_beta target (subst (List.rev k.2) i d.(decl_type)@[ui]) = None)
  (hgs : forall i d, nth_error A i = Some d -> i < g ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) i d.(decl_type)@[ui]) = false)
  (hs2rel : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_s2b target mvp_ssw (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true ->
     mvp_s2_relb (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d = true)
  (hlate : forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) -> fb #|Ξ1| d.(decl_type) = None ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = None ->
     g < #|Ξ1| -> mvp_late_fieldb_g lsc cmd #|Ξ1| d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 A)) g1 #|Ξ1| d)
  (hbeta : forall Ξ1 d Ξ2 t', A = Ξ1 ++ d :: Ξ2 -> no_ind_occ C d.(decl_type) ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = Some t' ->
     mvp_beta_okb (mvp_beta_aok (Some []))
       (mvp_beta_xokx xo ue D (L Ξ1 ++ mvp_cap_doms caps) (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))
       (L Ξ1 ++ mvp_cap_doms caps)
       (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) = true /\
     (negb (isSome (mvp_beta_src target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]))) &&
      mvp_beta_redb ue D target md (#|caps| + #|Ξ1|) t' d.(decl_sort)@[ui] ||
      mvp_beta_alt_mt ue D target md mtb caps k cmd #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) d.(decl_sort)@[ui]) = true) :
  NestedMvpCtorTyping.copy_fix_ok (hxf:=hxf) (cf:=cf) (gc:=gc) Σ0 kn target md cps k kc (fxt := mvp_beta_or_b target mvp_ssw) (fxs := mvp_fix_sort_beta target) A g L G fb.
Proof.
  rewrite /copy_fix_ok. set (Λ := List.rev (firstn g A)).
  intros Ξ1 d T Ξc eA hno hfbv hl hw hinv1 hinv2 hinv3.
  have hgA : g <= #|A| by have := mvp_lead_le C A; lia.
  have hT' := hT Ξ1 d T eA.
  have hnth : nth_error A #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
  have hlc : #|Ξc ++ Γc| = #|caps| + #|Ξ1| by rewrite length_app copy_caps_len hl; lia.
  pose proof hT' as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
  have htyi := copy_inst_typing _ _ _ hne hty.
  rw subst_instance_app_ctx in htyi. cbn [subst_instance subst_instance_constr] in htyi.
  rewrite /copy_fix_at /mvp_fix_sort_beta.
  set (X := subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]).
  (* run 30 (S2): the field is [FN], the body of the lift when [X]
     is a lifted reference to the block and the switch is on *)
  set (FN := mvp_beta_or_b target mvp_ssw X).
  (* G6: the field target is [X], or its β-reduct for a lambda key *)
  (* E2 stage 3 (K1): a β-field over a lifted body is typed at the
     source [b] of the innermost lift, which is the copy sort *)
  set (σX := match mvp_beta_src target X with Some b => b | None => d.(decl_sort)@[ui] end).
  set (σN := match mvp_beta_src_b target mvp_ssw X with Some b => b | None => d.(decl_sort)@[ui] end).
  (* a field that is not a β-field is typed at its own sort: in
     the leading context (positions up to and including [g]), or as
     a late field *)
  have hXty : mvp_beta target X = None ->
    Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- X : tSort d.(decl_sort)@[ui].
  { intros eb.
      destruct (le_dec #|Ξ1| g) as [hlt|hge].
      + have eΞ := hinv1 hlt.
        have h := copy_lead_ag wfΣt (subst_instance ui (List.rev Ξ1)) _ _ htyi.
        rw ?subst_instance_length ?List.length_rev -eΞ in h. exact h.
      + (* G1 late field, typed in the container's universe context, then instantiated (G2) *)
        have hl8 := hlate Ξ1 d T eA hno hfbv eb ltac:(lia).
        have h1 := copy_univ_typing _ _ _ hne hty.
        have hu : is_true (wf_universes Σu d.(decl_type))
          by exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 h1))).
        destruct (mvp_late_fieldb_g lsc cmd #|Ξ1| d) eqn:hl0.
        { have hwp : wf_local Σu cmd.(ind_params) by exact (wf_local_app_l _ _ _ (typing_wf_local h1)).
          rewrite -hl in hl0.
          have h := copy_late_typed_ag wfΣt Ξc d.(decl_type) d.(decl_sort) hl0 hu hwp hw.
          rewrite hl in h. exact h. }
        (* run 58 (option C): typed in the parameters and the first [g1] fields *)
        cbn [orb] in hl8.
        set (Λ1 := List.rev (firstn g1 A)) in hl8.
        have hlΛ1 : #|Λ1| = g1 by rewrite /Λ1 List.length_rev List.firstn_length_le //; lia.
        have hwp : wf_local Σu (cmd.(ind_params) ,,, Λ1).
        { have hw1 := typing_wf_local h1.
          have eΞ1 : List.rev Ξ1 = List.rev (skipn g1 Ξ1) ++ Λ1.
          { have ef1 : firstn g1 A = firstn g1 Ξ1.
            { rewrite eA List.firstn_app. have -> : g1 - #|Ξ1| = 0 by lia. by rewrite List.firstn_O app_nil_r. }
            rewrite /Λ1 ef1 -List.rev_app_distr List.firstn_skipn. reflexivity. }
          rewrite eΞ1 /app_context -app_assoc in hw1. exact (wf_local_app_l _ _ _ hw1). }
        destruct (hinv2 ltac:(lia)) as [Ξ' eΞ].
        set (Δ := List.rev (skipn g1 (firstn g A))).
        have eΛ : Λ = Δ ++ Λ1.
        { rewrite /Λ /Δ /Λ1 -List.rev_app_distr. f_equal.
          have -> : firstn g1 A = firstn g1 (firstn g A) by rewrite List.firstn_firstn; f_equal; lia.
          by rewrite List.firstn_skipn. }
        set (Ξ'' := Ξ' ++ subst_context (List.rev k.2) #|subst_instance ui Λ1| (subst_instance ui Δ)).
        have eΞc : Ξc = Ξ'' ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ1).
        { rewrite eΞ -/Λ eΛ subst_instance_app_ctx subst_context_app /Ξ'' Nat.add_0_r /app_context app_assoc. reflexivity. }
        have hlΞ'' : #|Ξ''| = #|Ξ1| - g1.
        { have := f_equal (@length _) eΞc. rewrite length_app subst_context_length subst_instance_length hlΛ1 hl. lia. }
        rewrite /mvp_late_field1b_g -hlΞ'' in hl8.
        rewrite eΞc in hw |- *.
        have h := copy_late1_typed_ag wfΣt Ξ'' Λ1 d.(decl_type) d.(decl_sort) hl8 hu hwp hw.
        rewrite hlΞ'' hlΛ1 in h. rewrite /X. have -> : #|Ξ1| = #|Ξ1| - g1 + g1 by lia. exact h. }
  have hold : (#|Ξ1| < g -> mvp_beta_or target X = X) ×
    (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- mvp_beta_or target X : tSort σX) ×
    (relevance_of_sort σX = relevance_of_sort d.(decl_sort)).
  { have eri : relevance_of_sort d.(decl_sort)@[ui] = relevance_of_sort d.(decl_sort) by destruct (decl_sort d).
    rewrite /mvp_beta_or. destruct (mvp_beta target X) as [t'|] eqn:eb.
    - have hq : g <= #|Ξ1|.
      { destruct (Nat.leb_spec g #|Ξ1|) as [h|h]; [exact h|]. by rewrite (hgb _ _ hnth h) in eb. }
      split; [intros; lia|].
      have [hokb hr] := hbeta Ξ1 d T t' eA hno eb.
      have hinv3b := hinv3 (hGb Ξ1 d T t' eA eb).
      apply Bool.orb_true_elim in hr. destruct hr as [hr|hr].
      { move: hr => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rewrite /X; destruct (mvp_beta_src target _).
        rewrite /σX esrc. split; [|exact eri].
        rewrite -hlc in hrd. exact (mvp_beta_red_typed ue hue wfΣt t' (Ξc ++ Γc) _ hrd hw). }
      (* G7c-1: an indexed lambda key, typed by substitution *)
      have hrel0 : relevance_of_sort σX = relevance_of_sort d.(decl_sort).
      { rewrite -eri /σX. destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
        exact (leq_relevance_eq (mvp_up_chain_leq _ (mvp_up_sound_ext Σ hup) _ _
          (mvp_beta_alt_mt_up ue D target md mtb caps k cmd #|Ξ1| X _ b0 hr esrc))). }
      split; [|exact hrel0].
      rewrite mvp_beta_alt_mt_orb in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 49 (route G): the lifted local-index alternative, typed
           at the source of the innermost lift *)
        move: hr => /andP [_ hrd].
        change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rewrite length_app copy_caps_len; lia.
        rewrite -eq1 in hrd.
        have efl : #|L Ξ1| = #|Ξc| by rewrite hLlen eq1.
        exact (copy_beta_lcup_typed_x hxo wfΣt X Ξc _ _ t' hrd hokb eb
          (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw). }
      apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 27 (C3): indices at earlier fields with closed domain *)
        move: hr; rewrite /mvp_beta_lccopyb_mt => /andP [/andP [_ hns] hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rewrite /X; destruct (mvp_beta_src target _).
        rewrite /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rewrite length_app copy_caps_len; lia.
        rewrite -eq1 in hrd.
        have efl : #|L Ξ1| = #|Ξc| by rewrite hLlen eq1.
        exact (copy_beta_redlc_typed_x hxo wfΣt X Ξc _ _ t' hrd hokb eb
          (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw). }
      rewrite /mvp_beta_alt_r26_mt in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 11 (C4): the reduct ends in a reference to an indexed copy *)
        move: hr; rewrite /mvp_beta_ccopyb_mt => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rewrite /X; destruct (mvp_beta_src target _).
        rewrite /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd. rewrite eb in hrd.
        have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rewrite length_app copy_caps_len; lia.
        rewrite -eq1 in hrd. exact (mvp_beta_redcc_typed_mt mtb hmtb ue hue wfΣt caps t' Ξc _ hrd hw). }
      rewrite /mvp_beta_alt_r10_mt in hr. apply Bool.orb_true_elim in hr. destruct hr as [hr|hr]; cycle 1.
      { (* run 9 stage 3: the reduct ends in a reference to a copy *)
        move: hr; rewrite /mvp_beta_copyb_mt => /andP [hns hrd].
        have esrc : mvp_beta_src target X = None by move: hns; rewrite /X; destruct (mvp_beta_src target _).
        rewrite /σX esrc. change (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[ui]) with X in hrd. rewrite eb in hrd.
        rewrite -hlc in hrd. exact (mvp_beta_redc_typed_mt mtb hmtb ue hue wfΣt t' (Ξc ++ Γc) _ hrd hw). }
      rewrite /mvp_beta_alt_r9 in hr.
      have eq1 : #|Ξc| = #|Ξ1| by move: hlc; rewrite length_app copy_caps_len; lia.
      have hr' : mvp_beta_clamb ue D target md caps ui (combine k.2 (List.rev cmd.(ind_params))) (#|caps| + #|Ξc|) X
        d.(decl_sort)@[ui] = true by rewrite eq1; exact hr.
      have efl : #|L Ξ1| = #|Ξc| by rewrite hLlen eq1.
      exact (copy_beta_clam_typed_x_ag hxo wfΣt _ X Ξc _ _ t' hr' hokb eb (copy_beta_fdoms_inv Ξc _ efl hw hinv3b) hw).
    - split; [reflexivity|].
      have esrc : mvp_beta_src target X = None.
      { destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
        destruct (mvp_beta_src_some _ _ _ esrc) as [_ [t' e]]. rewrite e in eb. discriminate. }
      rewrite /σX esrc. split; [|exact eri].
      exact (hXty eq_refl). }
  have [hX' [hty' hrelσ]] : (#|Ξ1| < g -> FN = X) ×
    (Σt ;;; md.(ind_params) ,,, (Ξc ++ Γc) |- FN : tSort σN) ×
    (relevance_of_sort σN = relevance_of_sort d.(decl_sort)).
  { destruct (mvp_s2b target mvp_ssw X) eqn:es2.
    - (* run 30 (S2): the body of the lift, at the source of the innermost lift *)
      have hnu := mvp_s2b_noup _ _ _ es2. have eb := mvp_noup_beta target X hnu.
      destruct (mvp_up_src X) as [s0|] eqn:es0;
        [|exfalso; destruct (mvp_noup_up_src _ hnu) as [s1 e1]; congruence].
      rewrite /FN /σN (mvp_beta_or_b_s2 _ _ _ es2) (mvp_beta_src_b_s2 _ _ _ es2) es0.
      split.
      { intros hlt0. exfalso. have e := hgs _ _ hnth hlt0.
        change (mvp_s2b target mvp_ssw X = false) in e. congruence. }
      split; [exact (up_strip_typed _ _ _ _ (hXty eb) es0)|].
      have h := hs2rel Ξ1 d T eA hno es2. change (mvp_s2_relb X d = true) in h.
      move: h. rewrite /mvp_s2_relb es0. intros h. exact (eqb_eq _ _ h).
    - rewrite /FN /σN (mvp_beta_or_b_nos2 _ _ _ es2) (mvp_beta_src_b_nos2 _ _ _ es2). exact hold. }
  clear hold.
  have hlt := lift_typing_resort _ _ _ _ _ _ _ _ _ hrelσ hT' hty'.
  have hσg : #|Ξ1| < g -> σN = d.(decl_sort)@[ui].
  { intros hlt0. have es2 := hgs _ _ hnth hlt0. change (mvp_s2b target mvp_ssw X = false) in es2.
    rewrite /σN (mvp_beta_src_b_nos2 _ _ _ es2).
    destruct (mvp_beta_src target X) as [b0|] eqn:esrc; [|reflexivity].
    destruct (mvp_beta_src_some _ _ _ esrc) as [_ [t' e]]. rewrite /X (hgb _ _ hnth hlt0) in e. discriminate. }
  have hwn : wf_local Σt (md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc))
    by apply (localenv_cons_abs (Γ := md.(ind_params) ,,, (Ξc ++ Γc))); [exact hw|exact hlt].
  (* the new variable at the recorded domain [X] *)
  have hrel0 : mvp_beta target X = None -> closedn 0 X ->
    Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc) |- tRel 0 : X.
  { intros hb hclX.
    have h0 : Σt ;;; md.(ind_params) ,,, ((vass d.(decl_name) σN FN :: Ξc) ++ Γc) |- tRel 0 : lift0 1 FN
      := type_Rel Σt _ 0 (vass d.(decl_name) σN FN) hwn eq_refl.
    destruct (mvp_s2b target mvp_ssw X) eqn:es2.
    - have eF : lift0 1 FN = mvp_strip_up X
        by rewrite /FN (mvp_beta_or_b_s2 _ _ _ es2) -mvp_strip_up_lift (lift_closed _ _ _ hclX).
      rewrite eF in h0.
      have hXw := weakening (gcc := gcc) Σt (md.(ind_params) ,,, (Ξc ++ Γc)) [vass d.(decl_name) σN FN] _ _ wfΣt hwn (hXty hb).
      rewrite (lift_closed _ _ _ hclX) in hXw.
      refine (up_raise_typed _ X _ _ _ h0). exact hXw.
    - have eF : lift0 1 FN = X
        by rewrite /FN (mvp_beta_or_b_nos2 _ _ _ es2) /mvp_beta_or hb (lift_closed _ _ _ hclX).
      rewrite eF in h0. exact h0. }
  exact ((hX', hσg), (hty', (hrelσ, hrel0))).
Qed.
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

Theorem copy_ncc_indices_gen_f_ag (wfΣt : wf Σt.1) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (g : nat) (fb : nat -> term -> option nested_field_view)
  (hgs : g <= (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hfx : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d ->
     fxt (subst (List.rev k.2) i d.(decl_type)@[ui]) = subst (List.rev k.2) i d.(decl_type)@[ui] /\
     fxs (subst (List.rev k.2) i d.(decl_type)@[ui]) d.(decl_sort)@[ui] = d.(decl_sort)@[ui])
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs o (#|md.(ind_bodies)| + (base + b0))
    (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (skipn #|mvp_params md| (nested_constructor_result (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))))
     (List.rev (lift_context #|nested_constructor_fields target uabs o (nested_parameters_prepend kc (mvp_fields (mvp_copy_field_gbft cso fxt kc base vc fb C cmd k) 0
       (csf 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kc| + q) ++ mvp_cap_args #|kc| q ++ mvp_copy_cindices k c q)))| 0
       (nested_binders_context (caps ++ mvp_copy_indices k bc)))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _ (onInductives copy_onI) hb)))
    as [cu [_ oc]].
  have hcargs := on_cargs oc.
  have hbody : forall d, In d (List.rev c.(cstr_args)) -> d.(decl_body) = None.
  { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
    destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
  have hcixb := mvp_copy_indices_wb_spec _ _ ue D k cmd hcix.
  have hT : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     lift_typing typing Σc (cmd.(ind_params) ,,, List.rev Ξ1) (j_vass_s d.(decl_name) d.(decl_type) d.(decl_sort)).
  { intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left. }
  have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rewrite mvp_params_context; exact mvp_params_wf_target).
  move: hwF. rewrite mvp_params_context.
  rewrite nested_parameters_prepend_result copy_prepend_fields rev_app_distr.
  change (List.rev (map nested_binder_decl caps)) with Γc.
  rewrite mvp_inst_sorts_rev mvp_fields_result.
  set (A := List.rev c.(cstr_args)) in *. set (Λ := List.rev (firstn g A)) in *.
  set (F := nested_constructor_fields _ _ _ _).
  intros hwF.
  have hgA : g <= #|A| := Nat.le_trans _ _ _ hgs (mvp_slead_le target mvp_ssw k 0 A).
  have hlΛ : #|Λ| = g by rewrite /Λ List.length_rev List.firstn_length_le //.
  have hlF : #|F| = #|A| by rewrite /F copy_fields_length csf_length /mvp_inst_sorts length_map.
  have eF : List.rev F = List.rev (skipn g F) ++ subst_context (List.rev k.2) 0 (subst_instance ui Λ).
  { rewrite -{1}(firstn_skipn g F) List.rev_app_distr. f_equal.
    rewrite /F copy_fields_firstn_gbf; [intros i d hi hd; rewrite Nat.add_0_l; exact (hfbn i d hi hd)|].
    rewrite copy_fields_lead_f.
    - intros i d hi hd. exact (proj1 (mvp_slead_spec target mvp_ssw k A 0 i d hd (Nat.lt_le_trans _ _ _ hi hgs))).
    - intros i d hi hd. rewrite Nat.add_0_l. exact (hfx i d hi hd).
    - apply copy_rev_mapi_vass. intros d hd. apply hbody. rewrite -(List.firstn_skipn g A). apply in_or_app. now left. }
  destruct (copy_indices_facts _ _ hb (hcixb _ _ hb)) as (hcl & _ & hwi).
  have eI : lift_context #|map nested_binder_decl caps ++ F| 0 (nested_binders_context (caps ++ mvp_copy_indices k bc)) =
    mvp_key_indices k bc ++ Γc.
  { have e : nested_binders_context (caps ++ mvp_copy_indices k bc) = mvp_key_indices k bc ++ Γc.
    { rewrite /nested_body_indices /= -(fst (copy_indices_wf _ _ hb (hcixb _ _ hb)))  /nested_binders_context map_app rev_app_distr. reflexivity. }
    rewrite e. apply closed_ctx_lift. change (closedn_ctx 0 (Γc ,,, mvp_key_indices k bc)).
    rewrite closedn_ctx_app copy_caps_closed_ag /=.
    eapply closedn_ctx_upwards; [|apply Nat.le_0_l]. exact hcl. }
  rewrite eI rev_app_distr copy_caps_rev.
  rewrite skipn_all_app_eq; [by rewrite mvp_params_at_length mvp_params_length|].
  rewrite /mvp_copy_cindices csf_length /mvp_inst_sorts length_map /= -/A.
  rewrite eF. rewrite eF in hwF.
  have hlS : #|List.rev (skipn g F)| = #|A| - g by rewrite List.length_rev length_skipn hlF.
  have e1 : #|A| = #|Λ| + #|List.rev (skipn g F)| by rewrite hlS hlΛ; lia.
  have hwA := copy_args_wf A hne hbody hT A [] (eq_sym (app_nil_r A)).
  have hwΛ := copy_lead_wf A _ A [] (eq_sym (app_nil_r A)) hgA hwA.
  have hu : forallb (wf_universes Σu) c.(cstr_indices).
  { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T ht.
    exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σu) wfΣ0 (copy_univ_typing _ _ _ hne (unlift_TermTyp ht))))). }
  refine (copy_cap_index_inst_lift_ag wfΣt Λ _ _ b0 bc #|A| hb (hcixb _ _ hb) _ hwΛ hu hwF e1).
  rewrite hlS hlΛ. exact hlr'.
Qed.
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
Lemma copy_arg_tgt_g : ltac:(mvp_ag_ty (@copy_arg_tgt_g_ag)).
Proof. mvp_ag_tm (@copy_arg_tgt_g_ag). Qed.
#[global] Arguments copy_arg_tgt_g wfΣt a p _ _.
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
