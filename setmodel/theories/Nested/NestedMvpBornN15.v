(* Distributed under the terms of the MIT license. *)
(** * Run 116 (D115-3): the born acceptance twin with the n15 argument check

    [mvp_acb_n15]: [mvp_args_capb_n15] (NestedMvpArgSOpenD15.v: n14, or the
    dependent pass with the conversion-aware parameter-type and safety
    tests) on the raw key arguments.  Old-implies-new:
    [mvp_born_okb_gue_n15_of_n14].  Soundness per entry
    ([copy_subslet_tgt_gue_n15], [_ok]): the statements of
    [copy_subslet_tgt_gue_n14].  Not wired. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpCopyArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15.
Import MetaRocq.SetModel.Nested.NestedMvpBornN14.NestedMvpBornN13.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section GE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_n15 ue mt caps k cmd : bool := mvp_args_capb_n15 ue Σ kn target md mt caps k cmd.

Lemma mvp_acb_n15_of_n14 ue mt caps k cmd : mvp_acb_n14 Σ kn target md ue mt caps k cmd -> mvp_acb_n15 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n15_of_n14 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_born_okb_gue_n15_of_n14 Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf (mvp_acb_n14 Σ kn target md) lk oki cv b ->
  mvp_born_okb_gue sb Σ kn target md Lf mvp_acb_n15 lk oki cv b.
Proof. exact (mvp_born_okb_gue_of sb Σ kn target md Lf _ _ mvp_acb_n15_of_n14 lk oki cv b). Qed.
End GE.

(** ** Soundness per entry, for [mvp_acb_n15] *)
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
  (hcap : mvp_copy_capb_g_l sb D kn target md (mvp_acb_n15 D kn target md) (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_gue_n15 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** From the twin acceptance itself. *)
Lemma copy_subslet_tgt_gue_n15_ok lk oki cv
  (hok : mvp_born_okb_gue sb D kn target md Lf (mvp_acb_n15 D kn target md) lk oki cv b) (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  clear hcap.
  have hcap := mvp_born_okb_gue_copy sb D kn target md Lf _ lk oki cv b hok.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.
End SoundGueN12.
End WithOrcS.
