(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpArgSOpenD15.
Require MetaRocq.SetModel.Nested.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.NestedMvpBornKey.
Require MetaRocq.SetModel.Nested.NestedMvpBornGxS MetaRocq.SetModel.Nested.NestedMvpBornL11.
Require MetaRocq.SetModel.Nested.NestedMvpBornN15 MetaRocq.SetModel.Nested.NestedMvpBornFinal.
Require MetaRocq.SetModel.Nested.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.NestedMvpBornArityFinal.
Require MetaRocq.SetModel.Nested.NestedMvpBornArity MetaRocq.SetModel.Nested.NestedMvpBornLevels.
Require MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedMvpBornCtorN2.
Require MetaRocq.SetModel.Nested.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT.
Require MetaRocq.SetModel.Nested.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.NestedMvpBornValidN2.
Require MetaRocq.SetModel.Nested.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.NestedMvpBornBodyFinal.
Require MetaRocq.SetModel.Nested.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.NestedMvpBornFieldCkC.
Require MetaRocq.SetModel.Nested.NestedMvpUeMono MetaRocq.SetModel.Nested.NestedMvpBornCtorN15.
Require MetaRocq.SetModel.Nested.NestedMvpBornLp MetaRocq.SetModel.Nested.NestedMvpEnvLevels.
Require MetaRocq.SetModel.Nested.NestedMvpFixLeq MetaRocq.SetModel.Nested.NestedMvpFixN2.
Require MetaRocq.SetModel.Nested.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.NestedMvpBornLeadGx2.
Require MetaRocq.SetModel.Nested.NestedMvpBornLx MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge.
Require MetaRocq.SetModel.Nested.NestedMvpBornOld MetaRocq.SetModel.Nested.NestedMvpBornTyping.
Require MetaRocq.SetModel.Nested.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.NestedMvpBornCtor MetaRocq.SetModel.Nested.NestedMvpBornBodiesFinal.
Require MetaRocq.SetModel.Nested.NestedMvpFixLeq2 MetaRocq.SetModel.Nested.NestedMvpBornBodyFinalU2.
Require MetaRocq.SetModel.Nested.NestedMvpCompileIx MetaRocq.SetModel.Nested.NestedMvpShareIx.
Require MetaRocq.SetModel.Nested.NestedMvpBornArIx MetaRocq.SetModel.Nested.NestedMvpBodyCheckAr.
Require MetaRocq.SetModel.Nested.NestedMvpBornCopiesG MetaRocq.SetModel.Nested.NestedMvpBornCopiesIx.
Require MetaRocq.SetModel.Nested.NestedMvpIndexed3.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.
Require MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.NestedMvpNonUniform.
Require MetaRocq.SetModel.Nested.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.NestedMvpNpOnInd.
Require MetaRocq.SetModel.Nested.NestedMvpNpIndSortsB MetaRocq.SetModel.Nested.NestedMvpBornFinalStepNp.
Require MetaRocq.SetModel.Nested.NestedMvpBornFinalStepIx MetaRocq.SetModel.Nested.NestedMvpOrigIxChecks.
Require MetaRocq.SetModel.Nested.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.NestedMvpBornOrigIx.
Require MetaRocq.SetModel.Nested.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.NestedMvpBornOrigCv.
Require MetaRocq.SetModel.Nested.NestedMvpBornBodiesFinalU2 Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
(** * Run 135 (D134-1, G2 layer 2d at the late oracle mvp_late_cv3)
    Twin of [mvp_born_ix_copies_bodies] (NestedMvpBornCopiesIx.v) whose
    indexed premise is [mvp_indexed_capb3] (NestedMvpIndexed3.v), true on
    convSpec0 under A', instead of [mvp_indexed_capb] (false there).  It
    goes through the copy tower (indexed hypothesis weakened in place, run 136).
    Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor
  NestedMvpBornBodiesFinal NestedMvpFixLeq2 NestedMvpBornBodyFinalU2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornArIx NestedMvpBodyCheckAr NestedMvpBornCopiesG NestedMvpBornCopiesIx
  NestedMvpIndexed3.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopiesIx3.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf (mvp_bshare_ix_old Σ0 kn target md sb))
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D (mvp_bshare_ix_old Σ0 kn target md sb))
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md (mvp_bshare_ix_old Σ0 kn target md sb))
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) (mvp_bshare_ix_old Σ0 kn target md sb)).

(** Every G2 copy passes [nested_body_check] over the G2 block. *)
Theorem mvp_born_ix_copies_bodies3 :
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target bx.(bsh_mt) #|bx.(bsh_sh).(msh_origs)| (mvp_params md))
    #|bx.(bsh_sh).(msh_origs)| bx.(bsh_cps).
Proof.
  rw (mvp_bshare_ix_origs_length sb D kn target md).
  apply (ar_body_checks (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt)
    (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
  exact (NestedMvpBornCopiesG.mvp_born_g_copies_bodies (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (mvp_bshare_ix_old Σ0 kn target md sb)
    eq_refl eq_refl (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI
    hblk hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hok hc0 hic hk2 hty).
Qed.

End CopiesIx3.

(* ---- run 211: merged from NestedMvpBornBodiesIx.v ---- *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor
  NestedMvpBornBodiesFinal NestedMvpFixLeq2 NestedMvpBornBodyFinalU2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornArIx NestedMvpBodyCheckAr NestedMvpBornCopiesG NestedMvpBornCopiesIx
  NestedMvpIndexed3.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpOrigIxChecks NestedMvpOrigIxChecks2 NestedMvpCtorTypingIx NestedMvpBornOrigIx NestedMvpBornTwinsIx NestedMvpBodyCheck NestedMvpBornValidN2 NestedMvpConvRup3.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import NestedMvpBornOrigCv NestedMvpCompileIx NestedMvpShareIx NestedMvpBornArIx NestedMvpBodyCheckAr NestedMvpBornCopiesG NestedMvpBornCopiesIx NestedMvpBornFinalStepIx.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Import PCUICEnvironment.

(** * Run 136 (G2 originals, field-24 arm): the body checks of the G2 (ix)
    originals over the G2 block, and [mvp_born_final_bodies_g] for the G2
    share.  The originals are typed over the block of the old originals
    with the G2 copies ([mvp_bix_mt_old]), then transferred to the G2 block
    by [ar_body_check] (same arities).  Additive. *)

Section UnivIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab}.
Context (D : global_declarations) (kn target : kername) (md : mutual_inductive_body) (ik keys : list mvp_key) (tbl : mvp_ctab).

Lemma mvp_orig_sorts_sh_ix_nth g q T0 i d : nth_error (mvp_orig_sorts_sh_ix D kn target md ik tbl g q T0) i = Some d ->
  { d0 : context_decl | nth_error T0 i = Some d0 /\
    d = mvp_set_sort (mvp_orig_sort_sh_ix D kn target md ik tbl g (q + i) d0) d0 }.
Proof.
  induction T0 as [|d0 T0 IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rw Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rw -Nat.add_succ_comm.
Qed.

Lemma mvp_original_universes_smaller_ix {cf : checker_flags} φ b c l :
  mvp_caps_ok_ix D kn target md ik ->
  (forall k cmd, In k (mvp_keys_k_ix D kn target md ik) -> mvp_container D k = Some cmd ->
     mvp_caps_of D kn target md tbl k = mvp_key_caps_k_ix D kn target md ik k) ->
  In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map decl_sort c.(cstr_args)) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l))
    (nested_constructor_universes (mvp_original_constructor_sh_ix D kn target md ik keys tbl c).2).
Proof.
  intros hcaps htbl hb hc hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort) (sType l).
  { intros d hd. apply in_rev in hd. exact (proj1 (Forall_forall _ _) hs _ (in_map decl_sort _ _ hd)). }
  rw /mvp_original_constructor_sh_ix. cbn [snd]. rw mvp_fields_universes.
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_orig_sorts_sh_ix_nth _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  have hin0 := nth_error_In _ _ hd0.
  rw /mvp_orig_sort_sh_ix. destruct (mvp_occurrence_k_ix _ _ _ _ _ _ _ _) as [[ind k]|] eqn:ho; [|exact (hsrc _ hin0)].
  destruct (mvp_container D k) as [cmd|] eqn:hcm; [|exact (hsrc _ hin0)].
  rw (htbl k cmd (mvp_keys_k_ix_complete D kn target md ik b c i d0 ind k hb hc hd0 ho) hcm).
  rw /mvp_cap_sort. destruct (mvp_cap_sorts_okb _ _ _); [exact (hsrc _ hin0)|].
  apply mvp_arg_smaller_lift_lub; [exact (hsrc _ hin0)|].
  apply (mvp_binders_sim_Forall_sort (fun s => constructor_arg_smaller φ s (sType l)) _ _
    (mvp_caps_ok_ix_spec D kn target md ik b c i d0 ind k hcaps hb hc hd0 ho)).
  rw /mvp_cap_binders /mapi. apply Forall_mapi_rec. intros p x.
  destruct (nth_error (List.rev c.(cstr_args)) (i - 1 - x)) as [d'|] eqn:hn; cbn.
  - exact (hsrc _ (nth_error_In _ _ hn)).
  - right. cbn. intros v _. change (0 <= val v l)%nat. apply Nat.le_0_l.
Qed.

Lemma mvp_originals_sh_ix_parameters :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals_sh_ix D kn target md ik keys tbl).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  rw /mvp_originals_sh_ix. apply All_map, All_of_In. intros b _.
  cbn. apply All_map, All_of_In. intros c _. cbn.
  apply (mvp_fields_parameters _ _ _ _ _ _ _ (fun _ => map (nested_map_names (mvp_rename kn target)) (cstr_indices c))).
  intros q. now rw hpl.
Qed.
End UnivIx.

Section BodiesIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Let bo := mvp_bshare_ix_old Σ0 kn target md sb.
Let T := bx.(bsh_T).
Let ik := mvp_inner_keys_ix D kn target md.
Let keys := mvp_keys_k_ix D kn target md ik.
Let tbl := mvp_caps_tbl_k_ix D kn target md ik keys.
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.

Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf bo)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps)).
Context {wd : bool}
  (hlate : mvp_late_okb_ix D kn target md ik mvp_dx (mvp_late_cv3 D kn md))
  (hlead : mvp_orig_lead_ix D kn target md ik (mvp_late_cv3 D kn md))
  (hsorts : mvp_copy_sorts_ix D kn target md ik)
  (hccl : mvp_caps_closed_ix D kn target md ik)
  (hcaps : mvp_caps_ok_ix D kn target md ik) (hdeps : mvp_deps_gokb_ix D kn target md ik wd)
  (hidxi : mvp_indexed_cvb_ix D kn target md (mvp_late_cv3 D kn md))
  (hokk : mvp_born_oldkeyb_ix D kn target md T).

Let hcps0 := mvp_born_cps0b_spec md cps hc0.
Let wfΣt : wf Σt.1 := NestedMvpBornCopiesG.mvp_born_g_target_arities_wf_pc (pst := pst) (gcc := gcc)
  Σ0 kn target md sb Lf bo (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) hue hok.

Lemma mvp_born_ix_hkx k cmd : In k keys -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
     mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
     mvp_copy_indices_wb mvp_wx (mvp_copy_cv10 D) ue D k cmd = true} *
  [/\ In k (mvp_bkeys T), mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps_k_ix D kn target md ik k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  intros hk hcm. have hx := mvp_born_oldkeyb_ix_at D kn target md T k cmd hokk hk hcm.
  split; [|exact hx]. destruct hx as [hkb _ _ _ _].
  destruct (mvp_born_okb_final_entry sb D kn target md Lf bo (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hkb) hcm)
    as [ue [hue' [[_ hargs _ _] [_ hix _]]]].
  exists ue. split; [destruct hue' as [->| ->]; [exact I|exact hue]|split].
  - exact (mvp_args_capb_n15_telescope ue D kn target md _ _ _ _ hargs).
  - exact (mvp_copy_indices_xb_or D _ ue k cmd hix).
Qed.

Let htbl k cmd (hk : In k keys) (hcm : mvp_container D k = Some cmd) :=
  mvp_caps_of_tbl_k_ix D kn target md ik keys k cmd hk hcm.

Lemma mvp_born_ix_originals_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) (mvp_originals_sh_ix D kn target md ik keys tbl).
Proof.
  have [_ [_ _ hc]] := mvp_born_okb_final_inv sb D kn target md Lf bo hok.
  move: hc. rw /mvp_origs_validb_bsh. cbn [bo mvp_bshare_ix_old bsh_mt bsh_sh].
  rw (mvp_bshare_ix_origs_length sb D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Lemma mvp_born_ix_original_body_check i bv : nth_error md.(ind_bodies) i = Some bv ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
Proof.
  intros hb.
  have hor : nth_error (mvp_originals_sh_ix D kn target md ik keys tbl) i = Some (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
  { rw /mvp_originals_sh_ix nth_error_map hb. reflexivity. }
  have hlo : #|mvp_originals_sh_ix D kn target md ik keys tbl| = o by apply mvp_originals_sh_ix_length.
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bv.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bv (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bv.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bv (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bv hb.
  have har : nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bv)
    := NestedMvpBodyCheck.mvp_original_arity_check (ft := ft) (mvp_pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb3_asmb _ _ _ _ hidx) i bv hb.
  (* the block of the old originals, seen with the ix originals: same arities *)
  set mt2 := nested_declaration_block target univs (mvp_params md) (mvp_originals_sh_ix D kn target md ik keys tbl) cps.
  have har2 : arities_decl mt = arities_decl mt2.
  { symmetry. apply nested_declaration_block_arities, mvp_originals_sh_ix_arity. }
  have hr : nth_error (mvp_originals_sh_ix D kn target md ik keys tbl ++ cps) i = Some (mvp_original_body_sh_ix D kn target md ik keys tbl bv).
  { rw nth_error_app_lt; [rw hlo /o mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  apply (ar_body_check mt2 mt (eq_sym har2)).
  rw -hlo.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - rw hlo. exact (fst har).
  - rw hlo. eapply All_impl; [exact (All_nth_error _ _ _ _ _ mvp_born_ix_originals_valid hor)|].
    intros c. apply (ar_constructor_valid mt mt2 har2).
  - rw hlo. exact (All_nth_error _ _ _ _ _ (mvp_originals_sh_ix_parameters D kn target md ik keys tbl) hor).
  - rw hlo -(ar_env mt mt2 har2) -(ar_abstract_instance mt mt2 har2).
    apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bv.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed_ix (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      tbl wfΣt hlate hlead hsorts hccl mvp_born_ix_hkx htbl hcaps hdeps hidxi i bv j c' hb hc).
  - cbn [mvp_original_body_sh_ix nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bv.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bv); try discriminate. intros hs _. exact hs. }
    rw (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bv) as [| |l]; try discriminate. intros hsm _.
    rw map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller_ix D kn target md ik keys tbl _ bv c l hcaps htbl (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - rw hlo -(ar_env mt mt2 har2) -(ar_abstract_instance mt mt2 har2).
    apply forall_nth_error_All. intros j c hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bv.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rw /mvp_params List.length_rev length_map.
    change (nested_body_indices (mvp_original_body_sh_ix D kn target md ik keys tbl bv)) with
      (nested_body_indices (mvp_original_body D kn target md bv)).
    rw (NestedMvpCtorTyping.mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb3_asmb _ _ _ _ hidx) i bv hb) (mvp_params_context md hpa) hpl.
    exact (mvp_original_ncc_indices_ix (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      tbl wfΣt hlate hlead hsorts hccl mvp_born_ix_hkx htbl hcaps hdeps hidxi i bv j c' hb hc).
Qed.

End BodiesIx.

(** ** [mvp_born_final_bodies_g] for the G2 share *)
Section FinalIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Let bo := mvp_bshare_ix_old Σ0 kn target md sb.
Let ik := mvp_inner_keys_ix D kn target md.
Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf bo)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D bo)
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md bo)
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) bo).
Context {wd : bool}
  (hlate : mvp_late_okb_ix D kn target md ik mvp_dx (mvp_late_cv3 D kn md))
  (hlead : mvp_orig_lead_ix D kn target md ik (mvp_late_cv3 D kn md))
  (hsorts : mvp_copy_sorts_ix D kn target md ik)
  (hccl : mvp_caps_closed_ix D kn target md ik)
  (hcaps : mvp_caps_ok_ix D kn target md ik) (hdeps : mvp_deps_gokb_ix D kn target md ik wd)
  (hidxi : mvp_indexed_cvb_ix D kn target md (mvp_late_cv3 D kn md))
  (hokk : mvp_born_oldkeyb_ix D kn target md bx.(bsh_T)).

Theorem mvp_born_ix_final_bodies_g :
  mvp_born_final_bodies_g Σ0 kn target md bx.(bsh_sh).(msh_origs) bx.(bsh_cps).
Proof.
  rw /mvp_born_final_bodies_g.
  apply Alli_app_inv.
  - apply forall_nth_error_Alli. intros r view hr.
    change (msh_origs (bsh_sh bx)) with (mvp_originals_sh_ix D kn target md ik (mvp_keys_k_ix D kn target md ik)
      (mvp_caps_tbl_k_ix D kn target md ik (mvp_keys_k_ix D kn target md ik))) in hr.
    rw /mvp_originals_sh_ix nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bv|] eqn:hb; [|discriminate]. injection hr as <-.
    rw Nat.add_0_l.
    apply (ar_body_check (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt) (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
    rw (mvp_bshare_ix_origs_length sb D kn target md).
    exact (mvp_born_ix_original_body_check (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf hcs0 (hup := hup)
      wfp acc hud fkn ftg ne onI hsrc hblk hpa hidx hue hok hc0 hlate hlead hsorts hccl hcaps hdeps hidxi hokk r bv hb).
  - rw Nat.add_0_l.
    exact (mvp_born_ix_copies_bodies3 (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf hcs0 (hup := hup) (hpxs := hpxs)
      wfp acc hud fkn ftg onI hblk hpa hidx hue hok hc0 hic hk2 hty).
Qed.
End FinalIx.

(* ---- run 212: merged from NestedMvpBornFinalStepNpIx.v ---- *)
Module NestedMvpBornFinalStepNpIx.
(** * Run 136: the born target step of the regrouped block, bodies discharged

    [nested_target_step_born_final_np_ix]: [nested_target_step_born_final_np]
    (NestedMvpBornFinalStepNp.v) at one oracle, with its premise
    [mvp_born_final_bodies_g] discharged by [mvp_born_ix_final_bodies_g]
    (NestedMvpBornBodiesIx.v): the bodies of the G2 block at [mvp_np_md md]
    follow from the decidable checks of that theorem (the ix order/side
    checks of the originals, [mvp_born_oldkeyb_ix], the run-135 copy checks
    on [mvp_bshare_ix_old], [mvp_indexed_capb3]).  [on_inductive] at the
    regrouped block comes from [np_on_inductive_b]. Additive. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.NestedMvpBorn MetaRocq.SetModel.Nested.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpBornIxW MetaRocq.SetModel.Nested.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.NestedMvpBornKey MetaRocq.SetModel.Nested.NestedMvpBornGxS MetaRocq.SetModel.Nested.NestedMvpBornL11 MetaRocq.SetModel.Nested.NestedMvpBornN15 MetaRocq.SetModel.Nested.NestedMvpBornFinal MetaRocq.SetModel.Nested.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.NestedMvpBornArity MetaRocq.SetModel.Nested.NestedMvpBornLevels MetaRocq.SetModel.Nested.NestedMvpBodyCheck MetaRocq.SetModel.Nested.NestedMvpBornCtorN2 MetaRocq.SetModel.Nested.NestedMvpBornFinalStep MetaRocq.SetModel.Nested.NestedMvpCapT MetaRocq.SetModel.Nested.NestedMvpBornOrigBx MetaRocq.SetModel.Nested.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.NestedMvpBornCtorAsm MetaRocq.SetModel.Nested.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.NestedMvpBornFieldCkC MetaRocq.SetModel.Nested.NestedMvpUeMono MetaRocq.SetModel.Nested.NestedMvpBornCtorN15 MetaRocq.SetModel.Nested.NestedMvpBornLp MetaRocq.SetModel.Nested.NestedMvpEnvLevels MetaRocq.SetModel.Nested.NestedMvpFixLeq MetaRocq.SetModel.Nested.NestedMvpFixN2 MetaRocq.SetModel.Nested.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.NestedMvpBornLeadGx2 MetaRocq.SetModel.Nested.NestedMvpBornLx MetaRocq.SetModel.Nested.NestedMvpBornN2Bridge MetaRocq.SetModel.Nested.NestedMvpBornOld MetaRocq.SetModel.Nested.NestedMvpBornTyping MetaRocq.SetModel.Nested.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.NestedMvpBornCtor MetaRocq.SetModel.Nested.NestedMvpBornBodiesFinal MetaRocq.SetModel.Nested.NestedMvpFixLeq2 MetaRocq.SetModel.Nested.NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMvpCompileIx MetaRocq.SetModel.Nested.NestedMvpShareIx MetaRocq.SetModel.Nested.NestedMvpBornArIx MetaRocq.SetModel.Nested.NestedMvpBodyCheckAr MetaRocq.SetModel.Nested.NestedMvpBornCopiesG MetaRocq.SetModel.Nested.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.NestedMvpIndexed3.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Nested.ModelNestedBlockRealization MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.NestedMvpNonUniform MetaRocq.SetModel.Nested.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.NestedMvpNpOnInd MetaRocq.SetModel.Nested.NestedMvpNpIndSortsB MetaRocq.SetModel.Nested.NestedMvpBornFinalStepNp MetaRocq.SetModel.Nested.NestedMvpBornFinalStepIx.
Import MetaRocq.SetModel.Nested.NestedMvpOrigIxChecks MetaRocq.SetModel.Nested.NestedMvpOrigIxChecks2 MetaRocq.SetModel.Nested.NestedMvpBornOrigIx MetaRocq.SetModel.Nested.NestedMvpBornTwinsIx MetaRocq.SetModel.Nested.NestedMvpIndexed3 MetaRocq.SetModel.Nested.NestedMvpBornOrigCv MetaRocq.SetModel.Nested.NestedMvpBornCopiesIx MetaRocq.SetModel.Nested.NestedMvpBornBodiesFinalU2.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section StepNpIx.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}
  {pst : PositivityStable} {hpxs : mvp_px_sound hxf}.

Theorem nested_target_step_born_final_np_ix
  (sb : bool) (Lf : mvp_btab -> LevelSet.t) univs retro rest kn md (wd : bool) :
  let Σ0 := mk_global_env univs rest retro in
  let md' := mvp_np_md md in
  let tg := mvp_target_name rest kn in
  let b := mvp_bshare_bixk_n3_ix sb rest kn tg md' in
  let bo := mvp_bshare_ix_old Σ0 kn tg md' sb in
  let ik := mvp_inner_keys_ix rest kn tg md' in
  let mt := b.(bsh_mt) in
  mvp_np_okbw md = true ->
  mvp_up_sound (global_constraints Σ0) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn rest ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md ->
  mvp_np_checkb2 rest kn md ->
  mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn md') md' ->
  mvp_np_sideb (global_ext_constraints (Σ0, md.(ind_universes))) md ->
  mvp_born_origs_itargetb_g tg md' b.(bsh_sh).(msh_origs) ->
  mvp_born_okb_final sb rest kn tg md' Lf b ->
  (* the bodies checks *)
  mvp_source_okb md' -> mvp_block_okb md' -> mvp_indexed_capb3 rest kn tg md' ->
  mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels (Σ0, md'.(ind_universes))) ->
  mvp_born_consb_t rest md' [] b.(bsh_T) ->
  mvp_born_okb_final sb rest kn tg md' Lf bo ->
  mvp_born_cps0b md' b.(bsh_cps) ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb rest bo ->
  NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb rest tg md' bo ->
  mvp_born_tyck_allb sb rest tg md' (mvp_tab_levels_e rest md' md' b.(bsh_T)) bo ->
  mvp_late_okb_ix rest kn tg md' ik mvp_dx (mvp_late_cv3 rest kn md') ->
  mvp_orig_lead_ix rest kn tg md' ik (mvp_late_cv3 rest kn md') ->
  mvp_copy_sorts_ix rest kn tg md' ik ->
  mvp_caps_closed_ix rest kn tg md' ik ->
  mvp_caps_ok_ix rest kn tg md' ik -> mvp_deps_gokb_ix rest kn tg md' ik wd ->
  mvp_indexed_cvb_ix rest kn tg md' (mvp_late_cv3 rest kn md') ->
  mvp_born_oldkeyb_ix rest kn tg md' b.(bsh_T) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg mt ×
   (supported_decl tg mt /\ plain_decl tg mt) ×
   (forall sel, iblock_shape mt sel)).
Proof.
  intros Σ0 md' tg b bo ik mt hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin
    hsrc hblk hidx hue hcs0 hokb hc0 hic hk2 hty hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  have onI' := np_on_inductive_b (orc := orc) (cf := cf) (gc := structural_guard_checker) (pc := pcuic_positivity_criterion) (pst := pst) (hnpos := mvp_np_pos_pcuic) (gcc := structural_guard_checker_correct) Σ0 kn md hok (hup := hup) wfΣ0 hud fkn onI hchk hwu hside.
  have e := mvp_np_md_universes md.
  have hud' : on_udecl univs md'.(ind_universes) by rw /md' e.
  have onI2 : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md'.(ind_universes)) kn md'
    by rw /md' e; exact onI'.
  have hbod := @mvp_born_ix_final_bodies_g orc hxf ft ft2 cf structural_guard_checker pcuic_positivity_criterion pst
    structural_guard_checker_correct Σ0 kn tg md' sb Lf hcs0 hup hpxs wfΣ0 (fun _ _ _ h => h) hud' fkn
    (mvp_target_name_fresh rest kn) (fun h => mvp_target_name_neq rest kn (eq_sym h)) onI2 hsrc hblk
    (mvp_np_md_assumptions md hok) hidx hue hokb hc0 hic hk2 hty wd hlate hlead hsorts hccl hcaps hdeps hidxi hokk.
  exact (@nested_target_step_born_final_np orc cf orc ft ft2 hxf pst sb Lf univs retro rest kn md
    hok hup wfΣ0 hud fkn onI hchk hwu hside hit hfin hbod).
Qed.
End StepNpIx.
End NestedMvpBornFinalStepNpIx.
