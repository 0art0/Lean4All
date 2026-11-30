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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey NestedMvpBornOld NestedMvpLateG NestedMvpBornLeadX
  NestedMvpBornCons.
From Stdlib Require Import ssreflect ssrbool.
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
