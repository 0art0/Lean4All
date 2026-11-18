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
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey.
From Stdlib Require Import ssreflect ssrbool.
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
  rewrite /mvp_born_okb_bsh.
  case: mvp_born_closedb => //. case: mvp_born_allb => //. case: mvp_born_ctorsb => //.
  case: mvp_born_consb => //. case: mvp_born_keyb => //. case: mvp_copies_validb_bsh => //.
  case: mvp_copy_capb_bsh => //.
Qed.

(** Run 69: the originals' validity conjunct. *)
Lemma mvp_born_okb_bsh_origs D kn target md b : mvp_born_okb_bsh D kn target md b ->
  mvp_origs_validb_bsh kn target md b.
Proof.
  rewrite /mvp_born_okb_bsh.
  case: mvp_born_closedb => //. case: mvp_born_allb => //. case: mvp_born_ctorsb => //.
  case: mvp_born_consb => //. case: mvp_born_keyb => //. case: mvp_copies_validb_bsh => //.
  case: mvp_copy_capb_bsh => //.
Qed.

Lemma mvp_born_consb_in D md keys T k cmd : mvp_born_consb D md keys T ->
  In k (mvp_bkeys T) -> ~ In k keys -> mvp_container D k = Some cmd ->
  mvp_poly_inst cmd.(ind_universes) k.1.2 /\ forallb (mvp_univ_okb (mvp_levels md cmd)) k.1.2.
Proof.
  rewrite /mvp_born_consb. move/forallb_forall => h hk hn hcm. move: (h k hk).
  destruct existsb eqn:he.
  - exfalso. apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. exact (hn hin).
  - rewrite hcm. by case: mvp_poly_inst.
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
    { apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. move: hin. rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. by rewrite mvp_share_keys. }
    exact (mvp_key_consistent Σ0 kn target md wfΣ0 onI hsrc k cmd hin' hcm).
  - have hn : ~ In k (mvp_bshare D kn target md).(bsh_sh).(msh_keys).
    { intros hin. have : existsb (fun k0 => k == k0) (mvp_bshare D kn target md).(bsh_sh).(msh_keys).
      { apply existsb_exists. exists k. split; [exact hin|exact (eqb_refl k)]. }
      by rewrite he. }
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
