(* Distributed under the terms of the MIT license. *)
(** * Run 113, item 2 (D112-1): the level-parametrised born acceptance twin

    [mvp_born_okb_gue Lf acb] is [mvp_born_okb_gu acb] (NestedMvpBornN5.v)
    with its level set [mvp_tab_levels Σ md (bsh_T b)] replaced by
    [Lf (bsh_T b)] (in the [allb] conjunct and in the copy check); the
    intended instance is [Lf := mvp_tab_levels_e D md0 md]
    (NestedMvpEnvLevels.v, whose [mvp_ue_ok] is [mvp_tab_levels_e_ue_ok]).
    [mvp_born_okb_gu_gue]: the old acceptance is the instance
    [Lf := mvp_tab_levels Σ md] (definitional).

    Argument checks:
    - [mvp_acb_n12]: [mvp_args_capb_n12] (n11 plus the run-113 copy-arity
      arm, NestedMvpArgSOpenZ12.v) on the raw key arguments;
    - [mvp_acb_n12r]: [mvp_acb_n12], or the run-106 eqb side conditions
      ([mvp_rcd_arg_eqb] on every argument) and [mvp_acb_n12] on the
      rechained key [mvp_rcd_key] (every argument [mvp_rcd_arg] against its
      instantiated parameter, as in the run-111/112 probes).
    Old-implies-new: n11 -> n12 -> n12r ([mvp_born_okb_gue_n12_of_n11],
    [mvp_born_okb_gue_n12r_of_n12]).

    Soundness, per entry ([copy_subslet_tgt_gue_n12]): from the copy check
    at [Lf T] with [mvp_acb_n12], an entry's arguments form a substitution of
    its container's parameters in the target arities environment (the
    statement of [copy_subslet_tgt_atl_n6], with [hmt0r : mvp_mt0_r]).
    The rechained disjunct of [mvp_acb_n12r] has NO soundness lemma: the
    checker types [mvp_rcd_arg a], the substitution needs [a], and
    NestedMvpRechainTyping.v only relates the two when both are typed
    ([mvp_rcd_arg_conv]) or transports the other direction
    ([mvp_rcd_arg_retype]); see the run-113 handoff (D113-1).  Not wired. *)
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
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section GE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_born_okb_gue (Lf : mvp_btab -> LevelSet.t)
  (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool)
  lk oki cv (b : mvp_bshared) : bool :=
  let L := Lf b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_g_l sb Σ kn target md acb L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_gu_gue acb lk oki cv b :
  mvp_born_okb_gu sb Σ kn target md acb lk oki cv b = mvp_born_okb_gue (mvp_tab_levels Σ md) acb lk oki cv b.
Proof. reflexivity. Qed.

Lemma mvp_born_okb_gue_of Lf
  (acb0 acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool)
  (acb_of : forall ue mt caps k cmd, acb0 ue mt caps k cmd -> acb ue mt caps k cmd) lk oki cv b :
  mvp_born_okb_gue Lf acb0 lk oki cv b -> mvp_born_okb_gue Lf acb lk oki cv b.
Proof.
  rw /mvp_born_okb_gue. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3 => //.
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  destruct (mvp_copy_capb_g_l sb Σ kn target md acb0 _ b) eqn:e; [|done].
  by rw (mvp_copy_capb_g_l_of sb Σ kn target md acb0 acb acb_of _ _ e).
Qed.

Lemma mvp_born_okb_gue_copy Lf acb lk oki cv b :
  mvp_born_okb_gue Lf acb lk oki cv b -> mvp_copy_capb_g_l sb Σ kn target md acb (Lf b.(bsh_T)) b.
Proof.
  rw /mvp_born_okb_gue. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3 => //.
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  by case: mvp_copy_capb_g_l.
Qed.

(** *** Argument checks *)
Definition mvp_acb_n11 ue mt caps k cmd : bool := mvp_args_capb_n11 ue Σ kn target md mt caps k cmd.
Definition mvp_acb_n12 ue mt caps k cmd : bool := mvp_args_capb_n12 ue Σ kn target md mt caps k cmd.

(** The rechained key: every argument rechained against its instantiated
    parameter (the earlier raw arguments instantiate the later parameters). *)
Fixpoint mvp_rcd_args (mt : mutual_inductive_body) (ui : Instance.t) (prev : list term)
  (args : list term) (ps : context) : list term :=
  match args, ps with
  | a :: args, p :: ps => mvp_rcd_arg Σ target mt ui (mvp_inst_decl ui prev p) a :: mvp_rcd_args mt ui (a :: prev) args ps
  | _, _ => args
  end.

Fixpoint mvp_rcd_args_eqb (mt : mutual_inductive_body) (ui : Instance.t) (prev : list term)
  (args : list term) (ps : context) : bool :=
  match args, ps with
  | a :: args, p :: ps => mvp_rcd_arg_eqb Σ target mt ui (mvp_inst_decl ui prev p) a && mvp_rcd_args_eqb mt ui (a :: prev) args ps
  | _, _ => true
  end.

Definition mvp_rcd_key (mt : mutual_inductive_body) (k : mvp_key) (cmd : mutual_inductive_body) : mvp_key :=
  (k.1, mvp_rcd_args mt k.1.2 [] k.2 (List.rev cmd.(ind_params))).

Definition mvp_acb_n12r ue mt caps k cmd : bool :=
  mvp_acb_n12 ue mt caps k cmd ||
  (mvp_rcd_args_eqb mt k.1.2 [] k.2 (List.rev cmd.(ind_params)) && mvp_acb_n12 ue mt caps (mvp_rcd_key mt k cmd) cmd).

Lemma mvp_acb_n12_of_n11 ue mt caps k cmd : mvp_acb_n11 ue mt caps k cmd -> mvp_acb_n12 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n12_of_n11 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_acb_n12r_of_n12 ue mt caps k cmd : mvp_acb_n12 ue mt caps k cmd -> mvp_acb_n12r ue mt caps k cmd.
Proof. rw /mvp_acb_n12r => ->. reflexivity. Qed.

Lemma mvp_born_okb_gue_n12_of_n11 Lf lk oki cv b :
  mvp_born_okb_gue Lf mvp_acb_n11 lk oki cv b -> mvp_born_okb_gue Lf mvp_acb_n12 lk oki cv b.
Proof. exact (mvp_born_okb_gue_of Lf _ _ mvp_acb_n12_of_n11 lk oki cv b). Qed.

Lemma mvp_born_okb_gue_n12r_of_n12 Lf lk oki cv b :
  mvp_born_okb_gue Lf mvp_acb_n12 lk oki cv b -> mvp_born_okb_gue Lf mvp_acb_n12r lk oki cv b.
Proof. exact (mvp_born_okb_gue_of Lf _ _ mvp_acb_n12r_of_n12 lk oki cv b). Qed.

End GE.

(** ** Soundness per entry, for [mvp_acb_n12] *)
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
  (hcap : mvp_copy_capb_g_l sb D kn target md (mvp_acb_n12 D kn target md) (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_gue_n12 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n12 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** From the twin acceptance itself. *)
Lemma copy_subslet_tgt_gue_n12_ok lk oki cv
  (hok : mvp_born_okb_gue sb D kn target md Lf (mvp_acb_n12 D kn target md) lk oki cv b) (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  clear hcap.
  have hcap := mvp_born_okb_gue_copy sb D kn target md Lf _ lk oki cv b hok.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n12 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.
End SoundGueN12.
End WithOrcS.
