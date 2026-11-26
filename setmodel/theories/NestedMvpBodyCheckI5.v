(* Run 135: generated twin of NestedMvpBodyCheck at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(* Distributed under the terms of the MIT license. *)
(** * The body checks of the compiled MVP target (route (b), step (b4))

    [nested_body_check] for every body of [mvp_compile] ([nbc_arity],
    [nbc_constructors], [nbc_sorts], [nbc_relevance]), the parameter
    premises of the compiled-target theorem, and the end-to-end target
    theorem from the source [on_inductive] and the decidable MVP
    restrictions only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICPositivityDefault.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming FreshNameInvariance NestedMvpCompile
  NestedMvpTarget NestedMvpTyping NestedMutualSyntax NestedMvpCtorTyping NestedSupportedTarget
  SupportedSpec ModelNestedBlockRealization SetTheory ModelNestedChecking NestedMvpInfer NestedMvpILead NestedMvpConv NestedMvpCvLead.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpBodyCheck NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpCtorTypingI5.
Set Default Goal Selector "!".
Section WithOrc1.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Local Abbreviation map_fixed_All := (NestedMvpBodyCheck.map_fixed_All) (only parsing).
Local Abbreviation ind_fixed_mind := (NestedMvpBodyCheck.ind_fixed_mind) (only parsing).
Local Abbreviation prim_values := (NestedMvpBodyCheck.prim_values) (only parsing).
Local Abbreviation no_ind_occ_of_fixed := (NestedMvpBodyCheck.no_ind_occ_of_fixed) (only parsing).
Local Abbreviation mvp_check_ind_sorts := (NestedMvpBodyCheck.mvp_check_ind_sorts) (only parsing).
Local Abbreviation mvp_check_ind_sorts_inst := (NestedMvpBodyCheck.mvp_check_ind_sorts_inst) (only parsing).
Local Abbreviation mvp_check_ind_sorts_inst_caps := (NestedMvpBodyCheck.mvp_check_ind_sorts_inst_caps) (only parsing).
Local Abbreviation nested_parameters_prepend_universes := (NestedMvpBodyCheck.nested_parameters_prepend_universes) (only parsing).
Local Abbreviation mvp_fields_universes := (NestedMvpBodyCheck.mvp_fields_universes) (only parsing).
Local Abbreviation mvp_check_ind_sorts_gen := (NestedMvpBodyCheck.mvp_check_ind_sorts_gen) (only parsing).
Local Abbreviation Forall_mapi_rec := (NestedMvpBodyCheck.Forall_mapi_rec) (only parsing).
Local Abbreviation mvp_original_universes_smaller := (NestedMvpBodyCheck.mvp_original_universes_smaller (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_arg_smaller_leq := (NestedMvpBodyCheck.mvp_arg_smaller_leq) (only parsing).
Local Abbreviation mvp_copy_universes_smaller := (NestedMvpBodyCheck.mvp_copy_universes_smaller (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_universes_smaller_id := (NestedMvpBodyCheck.mvp_copy_universes_smaller_id (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation sorts_local_ctx_assumptions := (NestedMvpBodyCheck.sorts_local_ctx_assumptions) (only parsing).
Local Abbreviation mvp_dedup_nodup := (NestedMvpBodyCheck.mvp_dedup_nodup) (only parsing).
Local Abbreviation mvp_filter_filter := (NestedMvpBodyCheck.mvp_filter_filter) (only parsing).
Local Abbreviation mvp_filter_true := (NestedMvpBodyCheck.mvp_filter_true) (only parsing).
Local Abbreviation mvp_base_in_dedup_app := (NestedMvpBodyCheck.mvp_base_in_dedup_app) (only parsing).
Local Abbreviation mvp_dedup_nodup_id := (NestedMvpBodyCheck.mvp_dedup_nodup_id) (only parsing).
Local Abbreviation mvp_base_inner := (NestedMvpBodyCheck.mvp_base_inner (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copies_in_inv := (NestedMvpBodyCheck.mvp_copies_in_inv (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation nested_mvp_body_check_of := (NestedMvpBodyCheck.nested_mvp_body_check_of) (only parsing).
Local Abbreviation nested_mvp_empty_indices := (NestedMvpBodyCheck.nested_mvp_empty_indices) (only parsing).
Local Abbreviation All2_map_eq := (NestedMvpBodyCheck.All2_map_eq) (only parsing).
Local Abbreviation mvp_fields_universes_rev := (NestedMvpBodyCheck.mvp_fields_universes_rev) (only parsing).
Local Abbreviation on_ind_body_cunivs := (NestedMvpBodyCheck.on_ind_body_cunivs) (only parsing).
Local Abbreviation mono_constraints_subset := (NestedMvpBodyCheck.mono_constraints_subset) (only parsing).
Local Abbreviation nested_binders_valid_of := (NestedMvpBodyCheck.nested_binders_valid_of) (only parsing).
Local Abbreviation closed_ctx_rev_nth := (NestedMvpBodyCheck.closed_ctx_rev_nth) (only parsing).

(** ** The body checks of [mvp_compile] *)

Section Env.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
(** The SOURCE block is typed at an arbitrary stable positivity criterion
    [pc] that accepts what the production criterion accepts ([acc]; the
    normalizing gate arm uses a trivial one for the normalized block).  The
    environment below it is well formed at the production criterion
    ([wfp]), which is where the compiled target is checked, hence at [pc]
    ([wfΣ0], by [wf_production_transfer]). *)
Context {pc : PositivityCriterion} {mvp_pst : PositivityStable}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).

Local Abbreviation D := (Σ0.(declarations)) (only parsing).
Local Abbreviation Σ := ((Σ0, md.(ind_universes))) (only parsing).
Local Abbreviation mt := (mvp_compile D kn target md) (only parsing).
Local Abbreviation o := (#|mvp_originals D kn target md|) (only parsing).

Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Local Abbreviation wfΣ0 := (wf_production_transfer acc Σ0 wfp) (only parsing).
Let wfΣ0__h := wfΣ0.
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md) (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hfo : mvp_fields_okb D kn target md) (hcv : mvp_copies_validb D kn target md)
  (hord : mvp_order_capb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hcopy : mvp_copy_capb D kn target md) {wd : bool} (hdeps : mvp_deps_gokb wd D kn target md)
  (hs2 : mvp_s2_keys_okb D kn target md = true).


(** G4: the compiled originals carry the source indices (fixed by the renaming). *)
Lemma mvp_original_indices_eq i b : nth_error md.(ind_bodies) i = Some b ->
  nested_body_indices (mvp_original_body D kn target md b) = b.(ind_indices).
Proof. exact (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI hidx i b). Qed.

Lemma mvp_original_arity_wf i b : nth_error md.(ind_bodies) i = Some b ->
  wf_local Σ (nested_binders_context (mvp_params md) ,,, nested_body_indices (mvp_original_body D kn target md b)).
Proof.
  intros hb. rewrite (mvp_original_indices_eq i b hb) mvp_params_context //.
  eapply (mvp_indices_wf Σ0 kn); eassumption.
Qed.
Local Abbreviation mvp_params_wf_ext := (NestedMvpBodyCheck.mvp_params_wf_ext (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI hpa) (only parsing).

(** The arities alone (no constructor): typed and relevance-compatible.
    They give the well-formedness of the target arities environment, used
    to weaken the late fields inferred in the parameter context. *)
Lemma mvp_original_arity_check i b : nth_error md.(ind_bodies) i = Some b ->
  nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md b).
Proof.
  intros hb. have ob := mvp_source_body Σ0 kn md onI i b hb. split.
  - apply (nested_declaration_arity_typed Σ wfp); [|exact (mvp_body_sort_wf Σ0 kn md wfΣ0 onI i b hb)].
    rewrite nested_binders_context_app. exact (mvp_original_arity_wf i b hb).
  - exact (ind_relevance_compat ob).
Qed.
Local Abbreviation mvp_copy_arity_wf := (NestedMvpBodyCheck.mvp_copy_arity_wf (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (gcc:=gcc) (pc:=pc) (mvp_pst:=mvp_pst) Σ0 kn target md (hup:=hup) wfp acc hud fkn onI hsrc hpa hord hcopy hs2) (only parsing).
Local Abbreviation mvp_copy_arity_check := (NestedMvpBodyCheck.mvp_copy_arity_check (orc:=orc) (ft:=ft) (hxf:=hxf) (cf:=cf) (gc:=gc) (gcc:=gcc) (pc:=pc) (mvp_pst:=mvp_pst) Σ0 kn target md (hup:=hup) wfp acc hud fkn onI hsrc hpa hord hcopy hs2) (only parsing).
Local Abbreviation mvp_params_typed_ext := (NestedMvpBodyCheck.mvp_params_typed_ext (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI hpa) (only parsing).
Local Abbreviation mvp_params_typed := (NestedMvpBodyCheck.mvp_params_typed (cf:=cf) (gc:=gc) (pc:=pc) Σ0 kn md onI hpa) (only parsing).
End Env.
Local Abbreviation mvp_params_wf_ext := (NestedMvpBodyCheck.mvp_params_wf_ext) (only parsing).
Local Abbreviation mvp_copy_arity_wf := (NestedMvpBodyCheck.mvp_copy_arity_wf (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_copy_arity_check := (NestedMvpBodyCheck.mvp_copy_arity_check (orc:=orc) (ft:=ft) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_params_typed_ext := (NestedMvpBodyCheck.mvp_params_typed_ext) (only parsing).
Local Abbreviation mvp_params_typed := (NestedMvpBodyCheck.mvp_params_typed) (only parsing).

(** ** The end-to-end target model for an MVP-restricted nested block *)


End WithOrc1.
Local Abbreviation map_fixed_All := (NestedMvpBodyCheck.map_fixed_All) (only parsing).
Local Abbreviation ind_fixed_mind := (NestedMvpBodyCheck.ind_fixed_mind) (only parsing).
Local Abbreviation prim_values := (NestedMvpBodyCheck.prim_values) (only parsing).
Local Abbreviation no_ind_occ_of_fixed := (NestedMvpBodyCheck.no_ind_occ_of_fixed) (only parsing).
Local Abbreviation mvp_check_ind_sorts := (NestedMvpBodyCheck.mvp_check_ind_sorts) (only parsing).
Local Abbreviation mvp_check_ind_sorts_inst := (NestedMvpBodyCheck.mvp_check_ind_sorts_inst) (only parsing).
Local Abbreviation mvp_check_ind_sorts_inst_caps := (NestedMvpBodyCheck.mvp_check_ind_sorts_inst_caps) (only parsing).
Local Abbreviation nested_parameters_prepend_universes := (NestedMvpBodyCheck.nested_parameters_prepend_universes) (only parsing).
Local Abbreviation mvp_fields_universes := (NestedMvpBodyCheck.mvp_fields_universes) (only parsing).
Local Abbreviation mvp_check_ind_sorts_gen := (NestedMvpBodyCheck.mvp_check_ind_sorts_gen) (only parsing).
Local Abbreviation Forall_mapi_rec := (NestedMvpBodyCheck.Forall_mapi_rec) (only parsing).
Local Abbreviation mvp_original_universes_smaller := (NestedMvpBodyCheck.mvp_original_universes_smaller) (only parsing).
Local Abbreviation mvp_arg_smaller_leq := (NestedMvpBodyCheck.mvp_arg_smaller_leq) (only parsing).
Local Abbreviation mvp_copy_universes_smaller := (NestedMvpBodyCheck.mvp_copy_universes_smaller) (only parsing).
Local Abbreviation mvp_copy_universes_smaller_id := (NestedMvpBodyCheck.mvp_copy_universes_smaller_id) (only parsing).
Local Abbreviation sorts_local_ctx_assumptions := (NestedMvpBodyCheck.sorts_local_ctx_assumptions) (only parsing).
Local Abbreviation mvp_dedup_nodup := (NestedMvpBodyCheck.mvp_dedup_nodup) (only parsing).
Local Abbreviation mvp_filter_filter := (NestedMvpBodyCheck.mvp_filter_filter) (only parsing).
Local Abbreviation mvp_filter_true := (NestedMvpBodyCheck.mvp_filter_true) (only parsing).
Local Abbreviation mvp_base_in_dedup_app := (NestedMvpBodyCheck.mvp_base_in_dedup_app) (only parsing).
Local Abbreviation mvp_dedup_nodup_id := (NestedMvpBodyCheck.mvp_dedup_nodup_id) (only parsing).
Local Abbreviation mvp_base_inner := (NestedMvpBodyCheck.mvp_base_inner) (only parsing).
Local Abbreviation mvp_copies_in_inv := (NestedMvpBodyCheck.mvp_copies_in_inv) (only parsing).
Local Abbreviation nested_mvp_body_check_of := (NestedMvpBodyCheck.nested_mvp_body_check_of) (only parsing).
Local Abbreviation nested_mvp_empty_indices := (NestedMvpBodyCheck.nested_mvp_empty_indices) (only parsing).
Local Abbreviation All2_map_eq := (NestedMvpBodyCheck.All2_map_eq) (only parsing).
Local Abbreviation mvp_fields_universes_rev := (NestedMvpBodyCheck.mvp_fields_universes_rev) (only parsing).
Local Abbreviation on_ind_body_cunivs := (NestedMvpBodyCheck.on_ind_body_cunivs) (only parsing).
Local Abbreviation mono_constraints_subset := (NestedMvpBodyCheck.mono_constraints_subset) (only parsing).
Local Abbreviation nested_binders_valid_of := (NestedMvpBodyCheck.nested_binders_valid_of) (only parsing).
Local Abbreviation closed_ctx_rev_nth := (NestedMvpBodyCheck.closed_ctx_rev_nth) (only parsing).
Local Abbreviation mvp_params_wf_ext := (NestedMvpBodyCheck.mvp_params_wf_ext) (only parsing).
Local Abbreviation mvp_copy_arity_wf := (NestedMvpBodyCheck.mvp_copy_arity_wf) (only parsing).
Local Abbreviation mvp_copy_arity_check := (NestedMvpBodyCheck.mvp_copy_arity_check) (only parsing).
Local Abbreviation mvp_params_typed_ext := (NestedMvpBodyCheck.mvp_params_typed_ext) (only parsing).
Local Abbreviation mvp_params_typed := (NestedMvpBodyCheck.mvp_params_typed) (only parsing).
Module MvpCompiledTargetModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import T := NestedSupportedTarget.NestedSupportedTargetModel Z C.
End MvpCompiledTargetModel.
