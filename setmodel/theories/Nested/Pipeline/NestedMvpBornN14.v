(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSubslet.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll.
Require MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp MetaRocq.SetModel.Nested.NestedMvpArgsMt.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13 Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Module NestedMvpBornN13.
(** * Run 115 (D114-2): the born acceptance twin with the n13 argument check

    [mvp_acb_n13]: [mvp_args_capb_n13] (NestedMvpArgSOpenZ13.v: n12 or the
    sopen arm over the oracle [mvp_cv_d6], NestedMvpConvCert.v) on the raw
    key arguments.  Old-implies-new: [mvp_born_okb_gue_n13_of_n12].
    Soundness per entry ([copy_subslet_tgt_gue_n13], [_ok]): the statements
    of [copy_subslet_tgt_gue_n12].  Not wired. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSubslet.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5 MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section GE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_n13 ue mt caps k cmd : bool := mvp_args_capb_n13 ue Σ kn target md mt caps k cmd.

Lemma mvp_acb_n13_of_n12 ue mt caps k cmd : mvp_acb_n12 Σ kn target md ue mt caps k cmd -> mvp_acb_n13 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n13_of_n12 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_born_okb_gue_n13_of_n12 Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf (mvp_acb_n12 Σ kn target md) lk oki cv b ->
  mvp_born_okb_gue sb Σ kn target md Lf mvp_acb_n13 lk oki cv b.
Proof. exact (mvp_born_okb_gue_of sb Σ kn target md Lf _ _ mvp_acb_n13_of_n12 lk oki cv b). Qed.
End GE.

(** ** Soundness per entry, for [mvp_acb_n13] *)
Section WithOrcS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Section SoundGueN12.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Context (cps : list nested_body_view).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hcap : mvp_copy_capb_g_l sb D kn target md (mvp_acb_n13 D kn target md) (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_gue_n13 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n13 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** From the twin acceptance itself. *)
Lemma copy_subslet_tgt_gue_n13_ok lk oki cv
  (hok : mvp_born_okb_gue sb D kn target md Lf (mvp_acb_n13 D kn target md) lk oki cv b) (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  clear hcap.
  have hcap := mvp_born_okb_gue_copy sb D kn target md Lf _ lk oki cv b hok.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n13 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.
End SoundGueN12.
End WithOrcS.
End NestedMvpBornN13.

(* ---- run 212: host file NestedMvpBornN14.v ---- *)
(** * Run 116 (D115-2): the born acceptance twin with the n14 argument check

    [mvp_acb_n14]: [mvp_args_capb_n14] (NestedMvpArgSOpenZ14.v: n13 or the
    sopen arm over the oracle [mvp_cv_d8], NestedMvpConvRup.v) on the raw
    key arguments.  Old-implies-new: [mvp_born_okb_gue_n14_of_n13].
    Soundness per entry ([copy_subslet_tgt_gue_n14], [_ok]): the statements
    of [copy_subslet_tgt_gue_n13].  Not wired. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpArgSOpenZ14.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity.
Import NestedMvpBornN14.NestedMvpBornN13.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section GE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_n14 ue mt caps k cmd : bool := mvp_args_capb_n14 ue Σ kn target md mt caps k cmd.

Lemma mvp_acb_n14_of_n13 ue mt caps k cmd : mvp_acb_n13 Σ kn target md ue mt caps k cmd -> mvp_acb_n14 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n14_of_n13 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_born_okb_gue_n14_of_n13 Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf (mvp_acb_n13 Σ kn target md) lk oki cv b ->
  mvp_born_okb_gue sb Σ kn target md Lf mvp_acb_n14 lk oki cv b.
Proof. exact (mvp_born_okb_gue_of sb Σ kn target md Lf _ _ mvp_acb_n14_of_n13 lk oki cv b). Qed.
End GE.

(** ** Soundness per entry, for [mvp_acb_n14] *)
Section WithOrcS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Section SoundGueN12.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Context (cps : list nested_body_view).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hcap : mvp_copy_capb_g_l sb D kn target md (mvp_acb_n14 D kn target md) (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_gue_n14 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n14 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** From the twin acceptance itself. *)
Lemma copy_subslet_tgt_gue_n14_ok lk oki cv
  (hok : mvp_born_okb_gue sb D kn target md Lf (mvp_acb_n14 D kn target md) lk oki cv b) (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  clear hcap.
  have hcap := mvp_born_okb_gue_copy sb D kn target md Lf _ lk oki cv b hok.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n14 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.
End SoundGueN12.
End WithOrcS.
