(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.NestedMvpLateG.

Module NestedMvpBornCons.
(** * Run 66, item 1: the consistency and sort premises of [hkey] for the
    born table of [mvp_bshare].

    [mvp_born_okb_bsh] contains (run 66) the decidable conjunct
    [mvp_born_consb]: every born-only key carries an instance consistent
    with no constraint ([mvp_poly_inst]) whose levels are those of the gate
    ([mvp_levels md cmd]).  The old keys (those of [mvp_keys]) get the
    consistency from the source check ([mvp_key_consistent]).  The sort of
    every body of a key is then well formed at the key instance
    ([copy_body_sort_wf]).  [mvp_bshare_hkey] is the full [hkey] premise of
    [born_ctor_any_typed] at the table of [mvp_bshare]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornCons.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_born_okb_bsh_inv D kn target md b : mvp_born_okb_bsh D kn target md b ->
  mvp_born_closedb D target md b.(bsh_T) /\ mvp_born_allb D target md b.(bsh_T) /\
  mvp_born_ctorsb D target md b.(bsh_sh).(msh_keys) b.(bsh_T) /\
  mvp_born_consb D md b.(bsh_sh).(msh_keys) b.(bsh_T) /\ mvp_born_keyb D kn target md b /\
  mvp_copies_validb_bsh D kn target md b /\ mvp_copy_capb_bsh D kn target md b.
Proof.
  rw /mvp_born_okb_bsh.
  case: mvp_born_closedb => //. case: mvp_born_allb => //. case: mvp_born_ctorsb => //.
  case: mvp_born_consb => //. case: mvp_born_keyb => //. case: mvp_copies_validb_bsh => //.
  case: mvp_copy_capb_bsh => //.
Qed.

(** Run 69: the originals' validity conjunct. *)
Lemma mvp_born_okb_bsh_origs D kn target md b : mvp_born_okb_bsh D kn target md b ->
  mvp_origs_validb_bsh kn target md b.
Proof.
  rw /mvp_born_okb_bsh.
  case: mvp_born_closedb => //. case: mvp_born_allb => //. case: mvp_born_ctorsb => //.
  case: mvp_born_consb => //. case: mvp_born_keyb => //. case: mvp_copies_validb_bsh => //.
  case: mvp_copy_capb_bsh => //.
Qed.

Lemma mvp_born_consb_in D md keys T k cmd : mvp_born_consb D md keys T ->
  In k (mvp_bkeys T) -> ~ In k keys -> mvp_container D k = Some cmd ->
  mvp_poly_inst cmd.(ind_universes) k.1.2 /\ forallb (mvp_univ_okb (mvp_levels md cmd)) k.1.2.
Proof.
  rw /mvp_born_consb. move/forallb_forall => h hk hn hcm. move: (h k hk).
  destruct existsb eqn:he.
  - exfalso. apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. exact (hn hin).
  - rw hcm. by case: mvp_poly_inst.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) Σ kn md) (hsrc : mvp_source_okb md).

(** The instance of every key of the born table is consistent. *)
Lemma mvp_bshare_key_consistent (hok : mvp_born_okb_bsh D kn target md (mvp_bshare D kn target md)) k cmd :
  In k (mvp_bkeys (mvp_bshare D kn target md).(bsh_T)) -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hk hcm. have [_ [_ [_ [hcs _]]]] := mvp_born_okb_bsh_inv D kn target md _ hok.
  destruct (existsb (fun k0 => k == k0) (mvp_bshare D kn target md).(bsh_sh).(msh_keys)) eqn:he.
  - have hin' : In k (mvp_keys D kn target md).
    { apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. move: hin. rw /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. by rw mvp_share_keys. }
    exact (mvp_key_consistent Σ0 kn target md wfΣ0 onI hsrc k cmd hin' hcm).
  - have hn : ~ In k (mvp_bshare D kn target md).(bsh_sh).(msh_keys).
    { intros hin. have : existsb (fun k0 => k == k0) (mvp_bshare D kn target md).(bsh_sh).(msh_keys).
      { apply existsb_exists. exists k. split; [exact hin|exact (eqb_refl k)]. }
      by rw he. }
    have [hp hu] := mvp_born_consb_in D md _ _ k cmd hcs hk hn hcm.
    apply (mvp_poly_inst_sound Σ _ _ hp). apply forallb_forall. intros u hu'.
    apply (mvp_univ_okb_wf Σ (mvp_levels md cmd) u).
    + intros l hl. apply LevelSet.union_spec. right.
      exact (mvp_key_levels Σ0 kn md wfΣ0 hud fkn onI k cmd hcm l hl).
    + exact (proj1 (forallb_forall _ _) hu u hu').
Qed.

(** Run 66, item 1: the full [hkey] premise of [born_ctor_any_typed] at the
    table of [mvp_bshare], from [mvp_born_okb_bsh]. *)
Theorem mvp_bshare_hkey (hok : mvp_born_okb_bsh D kn target md (mvp_bshare D kn target md)) :
  let b := mvp_bshare D kn target md in
  let T := b.(bsh_T) in
  let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T) in
  forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
  nth_error cmd'.(ind_bodies) b0 = Some bc' ->
  {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
    consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
    mvp_args_capb_mt ue' D target md mt (mvp_bcaps T k') k' cmd' = true /\
    mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]}.
Proof.
  intros b T mt k' cmd' b0 bc' hk hcm hb.
  have hc := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md _ hok)))))).
  have hcons := mvp_bshare_key_consistent hok k' cmd' hk hcm.
  destruct (mvp_bshare_hkey_gate Σ0 kn target md wfΣ0 hud fkn onI hc k' cmd' b0 bc' hk hcm hb) as [ue' [h1 [_ [h3 h4]]]].
  exists ue'. split; [exact h1|]. split; [exact hcons|]. split; [exact h3|]. split; [exact h4|].
  exact (copy_body_sort_wf Σ0 md wfΣ0 k' cmd' hcm hcons b0 bc' hb).
Qed.

End BornCons.
End NestedMvpBornCons.

Module NestedMvpBornAll.
(** * Run 66, item 2: every constructor of the born block of [mvp_bshare]
    is typed, from [mvp_born_okb_bsh].

    The premises of [born_ctor_any_typed] at the table of [mvp_bshare]:
    - [hkey]: [mvp_bshare_hkey] (run 66, item 1);
    - [hpre]: the table extends the share's keys ([mvp_bshare_pre]);
    - [hico], [hro], [hs2k], [hassum], [hbk]: the run 66 shape conjunct
      [mvp_born_keyb] ([mvp_born_keyb_in]);
    - [hargs], [hrfb], [hrs], [hlead], [hcix]: the born capture check at the
      [ue] it chooses ([mvp_bkey_atl], [mvp_bkey_atl_inv]);
    - [hcons]: [mvp_bshare_key_consistent];
    - [hcl], [hall], [hctors]: the other conjuncts. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornOld MetaRocq.SetModel.Nested.NestedMvpLateG NestedMvpBornArity.NestedMvpBornCons.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornAll.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_bkey_atl_inv D target md T ue k cmd mt caps :
  mvp_container_capb_atl_bsh D target md T ue k cmd mt caps ->
  mvp_rec_ctors_okb_b D target md T k caps cmd /\ mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) /\
  mvp_lead_yb mvp_yx D k.1.1 cmd.
Proof.
  rw /mvp_container_capb_atl_bsh.
  case: closedu_instance => //. case: mvp_args_capb_mt => //. case: mvp_rec_ctors_okb_b => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //.
Qed.

Lemma mvp_born_keyb_in D kn target md b k cmd : mvp_born_keyb D kn target md b ->
  In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  mvp_ico cmd k /\ mvp_copy_orderb D k.1.1 cmd /\ mvp_s2_key_okb D target mvp_ssw k cmd /\
  mvp_beta_key_okb_wyl (mvp_bkey_ue D target md b.(bsh_T) b.(bsh_mt) k cmd) D target md true
    (mvp_beta_alt (mvp_bkey_ue D target md b.(bsh_T) b.(bsh_mt) k cmd) D target md kn (mvp_bcaps b.(bsh_T) k) k cmd)
    (Some []) #|mvp_bcaps b.(bsh_T) k| (mvp_cap_doms (mvp_bcaps b.(bsh_T) k)) k cmd.
Proof.
  rw /mvp_born_keyb /mvp_bkey_ue /mvp_ico. move/forallb_forall => h hk hcm. move: (h k hk). rw hcm.
  case hic: mvp_icontainer => //. case: Nat.eqb_spec => // hn. case: mvp_copy_orderb => //. case: mvp_s2_key_okb; [|done].
  intros hb. split; [split; [exact (mvp_icontainer_npr_full _ hic)|exact hn]|]. split; [reflexivity|]. split; [reflexivity|exact hb].
Qed.

Lemma mvp_bshare_pre D kn target md :
  let b := mvp_bshare D kn target md in exists E, mvp_bkeys b.(bsh_T) = b.(bsh_sh).(msh_keys) ++ E.
Proof.
  cbv zeta. rw /mvp_bshare /mvp_bshare_of. cbn [bsh_T bsh_sh].
  set ik := msh_ik _. set keys := msh_keys _.
  have [E e] := mvp_born_pass_ext D target md D (mvp_btab0 D kn target md ik keys) keys.
  rw e. exists (mvp_bkeys E). rw /mvp_bkeys map_app /mvp_btab0 map_map /=. by rw map_id.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let b := mvp_bshare D kn target md.
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let T := b.(bsh_T).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies D kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v))
  (hsrc : mvp_source_okb md).

(** Run 66, item 2: [mvp_born_okb_bsh] at [mvp_bshare] types every
    constructor of every copy of the born block. *)
Theorem mvp_bshare_ctor_typed (wfΣt : wf Σt.1) (hok : mvp_born_okb_bsh D kn target md b)
  k cmd b0 bc j c (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) c).2.
Proof.
  have [hcl [hall [hctors [_ [hkb _]]]]] := mvp_born_okb_bsh_inv D kn target md b hok.
  have hc := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).
  have hkey := mvp_bshare_hkey (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok.
  have hcons := mvp_bshare_key_consistent (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok k cmd hk hcm.
  have [hico [hro [hs2k hbk]]] := mvp_born_keyb_in D kn target md b k cmd hkb hk hcm.
  have hatl := mvp_bkey_atl D kn target md b k cmd hc hk hcm.
  have [_ [hargs0 hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  have [hrfb [hrs hlead0]] := mvp_bkey_atl_inv D target md _ _ _ _ _ _ hatl.
  have hlead := mvp_lead_yb_cvy mvp_yx D k.1.1 cmd hlead0.
  have hargs : mvp_args_capb_mt (mvp_bkey_ue D target md T b.(bsh_mt) k cmd) D target md mt (mvp_bcaps T k) k cmd = true.
  { rw /mt /cps /ik /keys /T /univs -mvp_bshare_mt_T. exact hargs0. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc' c' hbc hc'. move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc' hbc)].
    move=> /andP [_ /forallb_forall hcs]. exact (hcs c' hc'). }
  exact (born_ctor_any_typed Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0
    hcpsa wfΣt _ (mvp_bkey_hue Σ0 kn target md wfΣ0 hud fkn onI T b.(bsh_mt) k cmd hcm) hkey (mvp_bshare_pre D kn target md)
    k cmd hico hcm hcons hargs hk hcl hall (mvp_born_ctorsb_x_of _ _ D target md (mvp_lic_le_refl D) (mvp_lsc_le_refl D) keys T hctors) hrfb hrs (mvp_order_gb_of _ _ D target _ k cmd hro) hlead hcix (mvp_beta_key_okb_wylx_g_of _ (mvp_lsc0 D) _ _ _ _ _ _ _ _ _ _ hbk) hs2k hassum b0 bc j c hb hj).
Qed.

End BornAll.
End NestedMvpBornAll.

(* ---- run 212: host file NestedMvpBornArity.v ---- *)
(** * Run 68, item 2.1 (layer A): the arities of the born block of
    [mvp_bshare] are typed, and its arities environment is well formed.

    - [mvp_bshare_cps0], [mvp_bshare_cpsa]: the Env premises [hcps0]/[hcpsa]
      of [NestedMvpCtorTyping] at the born copies of [mvp_bshare] (the old
      copies are a prefix, with the same arities);
    - [mvp_copies_T_in_inv]: inversion of a lookup in [mvp_copies_T];
    - [mvp_born_arities_check], [mvp_born_target_arities_wf(_pc)]: the
      analogues of [mvp_arities_check], [mvp_target_arities_wf(_pc)]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpBorn NestedMvpBornChecks.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey.
Import NestedMvpBornArity.NestedMvpBornCons NestedMvpBornArity.NestedMvpBornAll.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornArity.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Lemma mvp_copies_T_in_inv D target md ik keys T r v : NoDup (mvp_bkeys T) ->
  nth_error (mvp_copies_T D target md ik keys T) r = Some v ->
  { k & { cmd & { b & { bc & [× In k (mvp_bkeys T), mvp_container D k = Some cmd, nth_error cmd.(ind_bodies) b = Some bc,
     r = mvp_base_in D (mvp_bkeys T) k + b & v = mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc] } } } }.
Proof.
  rw /mvp_copies_T. move: r. generalize (mvp_bkeys T) as l.
  induction l as [|k' l IH]; intros r; cbn [map concat].
  { intros _ h. exfalso. destruct r; discriminate. }
  intros hnd h. have hnd' : NoDup l by (inversion hnd; assumption).
  have hk' : ~ In k' l by (inversion hnd; assumption).
  destruct (lt_dec r #|mvp_copies_of_b D target md ik keys T k'|) as [lt|ge].
  - rw nth_error_app_lt // in h. move: h lt. rw /mvp_copies_of_b.
    destruct (mvp_container D k') as [cmd|] eqn:hc; [|cbn; lia].
    intros h _. rw nth_error_map in h. destruct (nth_error _ r) as [bc|] eqn:hb; [|discriminate].
    injection h as <-. exists k', cmd, r, bc. split; [now left|exact hc|exact hb| |reflexivity].
    cbn. now rw eqb_refl.
  - rw nth_error_app_ge in h; [lia|].
    destruct (IH _ hnd' h) as (k & cmd & b & bc & [hin hc hb er ev]).
    exists k, cmd, b, bc. split; [now right|exact hc|exact hb| |exact ev].
    cbn. destruct (eqb_spec k k') as [->|]; [contradiction|].
    rw mvp_copies_of_b_length in ge er. lia.
Qed.

Lemma mvp_nth_varity_prefix (l1 l2 E : list nested_body_view) i v :
  map mvp_varity l1 = map mvp_varity l2 -> nth_error l1 i = Some v ->
  ∑ v', (nth_error (l2 ++ E) i = Some v') × (mvp_varity v' = mvp_varity v).
Proof.
  induction l1 as [|a l1 IH] in l2, i |- *; [destruct i; discriminate|].
  destruct l2 as [|a2 l2]; [discriminate|]. intros e h. cbn [map] in e.
  have e1 := f_equal (hd (mvp_varity a)) e. have e2 := f_equal (@tl _) e. cbn [hd] in e1. cbn [tl] in e2.
  destruct i as [|i]; cbn in h |- *.
  - injection h as <-. exists a2. split; [reflexivity|exact (eq_sym e1)].
  - exact (IH l2 i e2 h).
Qed.

(** The parameters of every constructor of a block with born copies (any table). *)
Theorem mvp_born_parameters D kn target md ik keys T :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals D kn target md ++ mvp_copies_T D target md ik keys T).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  apply All_app_inv.
  - exact (fst (All_app (mvp_compile_parameters D kn target md))).
  - rw /mvp_copies_T. induction (mvp_bkeys T) as [|k ks IH]; cbn [map concat]; [constructor|].
    apply All_app_inv; [|exact IH]. rw /mvp_copies_of_b. destruct mvp_container as [cmd|]; [|constructor].
    apply All_map, All_of_In. intros bo _. cbn. apply All_map, All_of_In. intros c _. cbn.
    apply (mvp_fields_parameters_prepend _ _ _ _ _ _ _ _
      (fun q => mvp_cap_args #|mvp_bcaps T k| q ++ mvp_copy_cindices k c q)).
    intros q. now rw hpl.
Qed.

Lemma mvp_born_nodup D target md T : mvp_born_closedb D target md T -> NoDup (mvp_bkeys T).
Proof.
  rw /mvp_born_closedb => /andP [/Nat.eqb_eq hd _].
  apply mvp_dedup_length_nodup. rw hd /mvp_bkeys length_map //.
Qed.

(** [hcps0] and [hcpsa] at the born copies of [mvp_bshare]. *)
Lemma mvp_bshare_cps0 D kn target md :
  let b := mvp_bshare D kn target md in
  md.(ind_bodies) = [] -> mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T) = [].
Proof.
  cbv zeta. intros hb. rw mvp_bshare_T /mvp_btab_born /mvp_btab_init.
  have hk : mvp_keys_k D kn target md (mvp_inner_keys D kn target md) = [].
  { rw mvp_keys_k_eq /mvp_keys /mvp_inner_keys hb. reflexivity. }
  cbv zeta. rw hk /=. rw mvp_born_pass_none //.
Qed.

Lemma mvp_bshare_cpsa D kn target md :
  let b := mvp_bshare D kn target md in
  forall i v, nth_error (mvp_copies D kn target md) i = Some v ->
  ∑ v', (nth_error (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)) i = Some v') ×
    (mvp_varity v' = mvp_varity v).
Proof.
  cbv zeta. intros i v h. rw mvp_bshare_T.
  have ek : mvp_bkeys (mvp_btab_born D kn target md) =
    mvp_keys D kn target md ++ skipn #|mvp_keys D kn target md| (mvp_bkeys (mvp_btab_born D kn target md)).
  { destruct (mvp_btab_born_ext D kn target md) as [E eE].
    have e : mvp_bkeys (mvp_btab_born D kn target md) = mvp_keys D kn target md ++ mvp_bkeys E.
    { by rw eE /mvp_bkeys map_app -/(mvp_bkeys (mvp_btab_c D kn target md)) mvp_bkeys_c. }
    rw {2}e skipn_all_app. exact e. }
  rw /mvp_copies_T ek map_app concat_app.
  apply (mvp_nth_varity_prefix (mvp_copies D kn target md)); [|exact h].
  rw /mvp_copies !concat_map !map_map. f_equal. apply map_ext_in. intros k hk.
  rw /mvp_copies_of /mvp_copies_of_b. destruct mvp_container as [cmd|]; [|reflexivity].
  rw !map_map. apply map_ext. intros bc.
  rw /mvp_varity /mvp_copy_body /mvp_copy_body_b /mvp_key_sort /=.
  rw (mvp_keys_born_caps D kn target md k hk). reflexivity.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let b := mvp_bshare D kn target md.
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let T := b.(bsh_T).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hsrc : mvp_source_okb md)
  (hok : mvp_born_okb_bsh D kn target md b).

Lemma mvp_born_original_arity_check i bo : nth_error md.(ind_bodies) i = Some bo ->
  nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bo).
Proof. intros hb. exact (mvp_original_arity_check Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb). Qed.

Lemma mvp_born_copy_arity_check k cmd b0 bc : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_arity_check Σ target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_b D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hk hcm hb.
  have hcons := mvp_bshare_key_consistent (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI hsrc hok k cmd hk hcm.
  have hc := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).
  have hatl := mvp_bkey_atl D kn target md b k cmd hc hk hcm.
  have [_ [hargs hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  have hue := mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI T b.(bsh_mt) k cmd hcm.
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  split.
  - apply (nested_declaration_arity_typed Σ wfp).
    + cbn. exact (copy_arity_wf_g (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfΣ0 onI hpa _ hue k cmd hcm hcons _ _ hargs
        b0 bc hb (mvp_copy_indices_wb_spec _ _ _ D k cmd hcix b0 bc hb)).
    + exact (copy_key_sort_wf_g (pst := pst) (gcc := gcc) Σ0 target md (hup := hup) wfΣ0 _ hue k cmd _ _ hargs _
        (copy_body_sort_wf (pst := pst) (gcc := gcc) Σ0 md wfΣ0 k cmd hcm hcons b0 bc hb)).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body_b nbv_sort nbv_relevance].
    rw mvp_cap_sort_relevance.
    move: hr'. now destruct (ind_sort bc).
Qed.

Lemma mvp_born_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  have hnd : NoDup (mvp_bkeys T) by exact (mvp_born_nodup D target md T (proj1 (mvp_born_okb_bsh_inv D kn target md b hok))).
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_original_arity_check r bo hb).
  - rw nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_in_inv D target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rw -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_born_copy_arity_check k cmd b0 bc hin hc hb).
Qed.

Lemma mvp_born_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_born_arities_check. have ht := mvp_params_typed_ext Σ0 kn md onI hpa.
  rw /Σ /mt /o /D in h ht |- *. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

Lemma mvp_born_target_arities_wf_pc : wf (arities_env Σ target mt).1.
Proof. exact (wf_production_transfer acc _ mvp_born_target_arities_wf). Qed.

End BornArity.
