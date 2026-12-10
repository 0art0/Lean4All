(* Run 136: the section context of NestedMvpCtorTyping (lemmas abbreviated to it; the run 135 I4 twin was removed in run 137) and the typing of an original
   occurrence field of the G2 (ix) share: [orig_occ_typed_ix_tb], [orig_occ_typed_ix]. *)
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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpBetaChain NestedMvpLateG NestedMvpBetaMt.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.NestedMvpCapSort.
From MetaRocq.SetModel Require Import NestedMvpCapT.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpShareIx NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpOrigIxChecks.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpIndexed3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornTwinsIx.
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
Local Abbreviation rn := (nested_map_names sw).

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
Local Abbreviation mvp_original_body_indices := (NestedMvpCtorTyping.mvp_original_body_indices (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb3_asmb _ _ _ _ hidx)) (only parsing).
Local Abbreviation mvp_npars_eq := (NestedMvpCtorTyping.mvp_npars_eq (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md onI hblk) (only parsing).
Local Abbreviation mvp_source_body := (NestedMvpCtorTyping.mvp_source_body (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI) (only parsing).

Local Abbreviation mvp_rename_arities := (NestedMvpCtorTyping.mvp_rename_arities (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx)) (only parsing).
Local Abbreviation mvp_swap_kn := (NestedMvpCtorTyping.mvp_swap_kn kn target) (only parsing).
Local Abbreviation mvp_swap_to_target := (NestedMvpCtorTyping.mvp_swap_to_target kn target) (only parsing).
Local Abbreviation mvp_lookup_target := (NestedMvpCtorTyping.mvp_lookup_target Σ0 target ftg) (only parsing).
Local Abbreviation mvp_rename_base := (NestedMvpCtorTyping.mvp_rename_base (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target wfΣ0 fkn ftg) (only parsing).

Local Abbreviation mvp_agree := (NestedMvpCtorTyping.mvp_agree (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx)) (only parsing).

Local Abbreviation mvp_prefix_agree := (NestedMvpCtorTyping.mvp_prefix_agree (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx)) (only parsing).

Local Abbreviation mvp_rec_agree := (NestedMvpCtorTyping.mvp_rec_agree (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0) (only parsing).
Local Abbreviation mvp_fresh_target := (NestedMvpCtorTyping.mvp_fresh_target (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn target md cps wfΣ0 ftg) (only parsing).

Local Abbreviation mvp_typing_swap := (NestedMvpCtorTyping.mvp_typing_swap (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0) (only parsing).

Local Abbreviation mvp_lift_typing_swap := (NestedMvpCtorTyping.mvp_lift_typing_swap (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0) (only parsing).

Local Abbreviation mvp_wf_local_swap := (NestedMvpCtorTyping.mvp_wf_local_swap (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0) (only parsing).
(** *** Universes: the abstract instance acts as the identity *)

Local Abbreviation uabs := (abstract_ind_instance mt).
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

Local Abbreviation mvp_params_wf_target := (NestedMvpCtorTyping.mvp_params_wf_target (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (gcc:=gcc) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0) (only parsing).

Local Abbreviation D := Σ0.(declarations).
Local Abbreviation o := #|mvp_originals D kn target md|.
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
Local Abbreviation caps := kc (only parsing).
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
Local Abbreviation orig_index_inst := (NestedMvpCtorTyping.orig_index_inst_cv (orc:=orc) (hxf:=hxf) (cf:=cf) (gc:=gc) (pc:=pc) (pst:=pst) (gcc:=gcc) Σ0 kn target md cps (hup:=hup) wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hcps0 ue hue k cmd hcm hcons (cvx:=cvx) (hcvx:=hcvx) (mvp_late_cv3 Σ0.(declarations) kn md) (mvp_late_cv3_sound (pst:=pst) (gcc:=gcc) Σ0 kn md (hup:=hup) wfΣ0 hud fkn onI)) (only parsing).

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

Context (ik keys : list mvp_key).

Lemma orig_occ_typed_ix_tb (eb : base = mvp_base_in D keys k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv_ix D kn target md ik g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence_k_ix D kn target md ik g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence_k_ix D kn target md ik g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> wf_sort Σ bc.(ind_sort)@[ui] ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cv3 D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field_sh_ix D kn target md ik keys g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd bc.(ind_sort)@[ui]).
Proof.
  intros hfx hcap hceq eA hty ho hbc hwb hc hinst hl eΞ hw.
  have [hio hle] := mvp_occurrence_k_ix_some D kn target md ik _ _ _ _ ho.
  destruct (hcpb _ _ hbc) as [bt [hbt [ebs ebi]]].
  set (j := #|ind_bodies md| + (base + inductive_ind ind)) in hbt.
  have hlr : #|Ξr| = #|Ξ1| - g.
  { move: hl. rw eΞ length_app /nested_map_context /map_context length_map List.length_rev List.length_firstn eA length_app /=. lia. }
  have ef : firstn g A = firstn g Ξ1 by rw eA mvp_prefix_firstn.
  have hwΓ0 : wf_local Σs (md.(ind_params) ,,, List.rev (firstn g A)).
  { have hwl := typing_wf_local hty. rw ef. rw -{1}(firstn_skipn g Ξ1) List.rev_app_distr in hwl.
    rw /app_context -app_assoc in hwl. exact (wf_local_app_l _ (_ ++ _) _ hwl). }
  destruct d as [na bd ty sd]; cbn in hty, ho, hinst, hcap, hceq |- *.
  pose proof ho as ho0.
  destruct ty as [| | | | | | | | | | ind' u args| | | | | | | | | ];
    try (exfalso; destruct (mvp_occurrence_k_ix_inv D kn target md ik _ _ _ _ _ ho) as (args' & e & _); discriminate).
  have [ei [eu em]] : ind' = ind /\ u = k.1.2 /\ ind.(inductive_mind) = k.1.1.
  { destruct (mvp_occurrence_k_ix_inv D kn target md ik _ _ _ _ _ ho) as (args' & e & em & _). injection e as e1 e2 e3. now subst. }
  subst ind' u.
  have [c0 [hlk ec]] : { c0 | lookup_global D (inductive_mind ind) = Some (InductiveDecl c0) /\
    cmd = NestedMvpZeta.mvp_zeta_gd (inductive_mind ind) c0 }.
  { rw em. exact (mvp_occurrence_k_ix_lookup D kn target md ik _ _ _ _ _ _ ho0 hcm). }
  have enp0 : c0.(ind_npars) = cmd.(ind_npars).
  { rw ec. symmetry. exact (proj1 (proj2 (proj2 (NestedMvpZeta.mvp_zeta_gd_inv _ c0)))). }
  have enp : mvp_ind_npars D ind args = cmd.(ind_npars) by rw /mvp_ind_npars hlk enp0.
  have hzb := NestedMvpZeta.mvp_zeta_gd_body (inductive_mind ind) c0 (inductive_ind ind) bc.
  rw -ec in hzb. specialize (hzb hbc).
  destruct (nth_error c0.(ind_bodies) ind.(inductive_ind)) as [bc0|] eqn:hbc0;
    [|exfalso; destruct hzb as [? [? _]]; discriminate].
  have ebi0 : bc0.(ind_indices) = bc.(ind_indices) by (destruct hzb as [? [h1 h2]]; injection h1 as ->; exact h2).
  have eot : mvp_occ_index_tele D k k.1.2 bc0 = mvp_occ_index_tele D k k.1.2 bc.
  { rw /mvp_occ_index_tele /mvp_key_indices ebi0. reflexivity. }
  move: hinst. rw /mvp_orig_inst_cvb hlk hbc0 eot (copy_occ_index_tele _ _ hbc hc) enp0 => /andP [hlow hck].
  set cs := mvp_occ_captures D #|Ξ1| (tInd ind k.1.2 args) in hcap, hceq.
  have hu : forallb (wf_universes Σs) (skipn cmd.(ind_npars) args).
  { have := proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source hty)).
    rw -{1}(firstn_skipn cmd.(ind_npars) args) /wf_universes /= forallb_app => h0.
    specialize (h0 _ _). move: (proj2 (andb_prop _ _ h0)) => h1. exact (proj2 (andb_prop _ _ h1)). }
  have e2 : map (nested_map_names (mvp_rename kn target)) args = map rn args.
  { have e := mvp_field_rename _ _ _ hty. cbn in e. injection e; auto. }
  have eft : nested_field_target target uabs o (mvp_original_field_sh_ix D kn target md ik keys g #|Ξ1| (tInd ind k.1.2 args)) =
    tInd (mkInd target j) uabs (mvp_params_at #|md.(ind_params)| #|Ξc| ++
      (map tRel (List.rev cs) ++ map rn (skipn cmd.(ind_npars) args))).
  { rw /mvp_original_field_sh_ix ho0 /mvp_occ_indices enp map_skipn e2 -map_skipn.
    cbn. rw hl /j eb /mvp_originals length_map. reflexivity. }
  rw eft -ebs. apply (mvp_type_iind Ξc j _ _ hbt); [rw ebs; apply copy_key_sort_wf_g_t_ag; exact hwb|exact hw|].
  rw ebi.
  match goal with |- ctx_inst _ _ _ ?D =>
    replace D with (map nested_binder_decl caps ++ List.rev (mvp_key_indices k bc)) end;
    [|rw (copy_target_tele_ag _ _ #|md.(ind_params)| #|Ξc| hbc hc); reflexivity].
  apply ctx_inst_closed_prefix.
  - exact copy_caps_closedb_ag.
  - intros s0 k0. apply closed_tele_subst_k. exact (fst (copy_indices_facts _ _ hbc hc)).
  - (* the captured variables, at the types of the capture telescope *)
    refine (mvp_binders_types_All2 _ _ _ _ (fun a nb nb' e h => _) hceq _); [cbv beta in h |- *; rw -e; exact h|].
    rw /mvp_cap_binders. apply All2_map_mapi. intros p i hp. cbv beta.
    have hin : In i cs. { apply in_rev. exact (nth_error_In _ _ hp). }
    have hlt : i < #|Ξ1| := proj1 (hcap i hin).
    destruct (nth_error Ξ1 (#|Ξ1| - S i)) as [e|] eqn:he; cycle 1.
    { exfalso. destruct (hcap i hin) as (_ & e & he' & _). rw he in he'. discriminate. }
    have [hoe hcl] : mvp_occurrence_k_ix D kn target md ik g (#|Ξ1| - S i) e.(decl_type) = None /\ closedn 0 e.(decl_type).
    { destruct (hcap i hin) as (_ & e' & he' & hoe & hcl). rw he in he'. injection he' as <-. now split. }
    have hA : nth_error A (#|Ξ1| - 1 - i) = Some e.
    { rw eA nth_error_app1; [lia|]. have -> : #|Ξ1| - 1 - i = #|Ξ1| - S i by lia. exact he. }
    rw hA. cbn [nb_type].
    have hf := hfx _ _ he hoe. have ei : #|Ξ1| - S (#|Ξ1| - S i) = i by lia. rw ei in hf.
    destruct (nth_error Ξc i) as [dd|] eqn:hdd; [|discriminate]. cbn in hf. injection hf as hf.
    have hr : nth_error (md.(ind_params) ,,, Ξc) i = Some dd by rw /app_context nth_error_app1 //; lia.
    have ht := type_Rel Σt _ i dd hw hr. rw hf in ht.
    have e1 : forall n, lift0 n (nested_map_names (mvp_rename kn target) e.(decl_type)) =
      nested_map_names (mvp_rename kn target) e.(decl_type).
    { intros n. rw -nested_map_names_lift lift_closed //. }
    rw e1 in ht. rw /mvp_lower subst_closedn; [exact hcl|]. rw e1. exact ht.
  - rw -hlr in hlow hck. rw eΞ in hw |- *.
    refine (ctx_inst_impl _ _ _ _ _ (orig_index_inst wfΣt _ Ξr _ _ bc hbc hc hlow hck hwΓ0 hu hw) (fun t T h => unlift_TermTyp h)).
Qed.

Lemma orig_occ_typed_ix (eb : base = mvp_base_in D keys k) (wfΣt : wf Σt.1) (A : context) g Ξ1 d Ξ2 ind bc Ξc Ξr :
  mvp_fix_inv_ix D kn target md ik g Ξ1 Ξc ->
  (forall j, In j (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j < #|Ξ1| /\
     exists e, nth_error Ξ1 (#|Ξ1| - S j) = Some e /\
       mvp_occurrence_k_ix D kn target md ik g (#|Ξ1| - S j) e.(decl_type) = None /\ closedn 0 e.(decl_type)) ->
  map nb_type (mvp_cap_binders kn target A #|Ξ1| (mvp_occ_captures D #|Ξ1| d.(decl_type))) = map nb_type caps ->
  A = Ξ1 ++ d :: Ξ2 ->
  Σs ;;; md.(ind_params) ,,, List.rev Ξ1 |- d.(decl_type) : tSort d.(decl_sort) ->
  mvp_occurrence_k_ix D kn target md ik g #|Ξ1| d.(decl_type) = Some (ind, k) ->
  nth_error cmd.(ind_bodies) ind.(inductive_ind) = Some bc -> subst_instance k.1.2 bc.(ind_sort) = d.(decl_sort) ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  mvp_orig_inst_cvb (mvp_late_cv3 D kn md) D kn md (md.(ind_params) ,,, List.rev (firstn g A)) (#|Ξ1| - g) k d.(decl_type) ->
  #|Ξc| = #|Ξ1| -> Ξc = Ξr ++ nested_map_context sw (List.rev (firstn g A)) -> wf_local Σt (md.(ind_params) ,,, Ξc) ->
  Σt ;;; md.(ind_params) ,,, Ξc |- nested_field_target target uabs o (mvp_original_field_sh_ix D kn target md ik keys g #|Ξ1| d.(decl_type)) :
    tSort (mvp_cap_sort_t cso caps ui cmd d.(decl_sort)).
Proof.
  intros hfx hcap hceq eA hty ho hbc hs hc hinst hl eΞ hw. rw -hs.
  refine (orig_occ_typed_ix_tb eb wfΣt A g Ξ1 d Ξ2 ind bc Ξc Ξr hfx hcap hceq eA hty ho hbc _ hc hinst hl eΞ hw).
  rw hs. exact (mvp_wf_sort_source _ _ _ hty).
Qed.
Local Abbreviation cls q t := (mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q t).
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


End CopyT.
End CopyA.
End Copy.
End Env.
End WithOrc1.
