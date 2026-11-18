(** * Run 72, item 1: the born block ([mt = bsh_mt]) as an instance of the
    syntactic generic hypotheses of [TContainerG] / [NewIndG]
    ([ModelNestedTauSourceG], [ModelNestedTauNewIndG]).

    - block equations [mt_params], [mt_npars], [mt_univ], [mt_orig],
      [mt_copy] for the explicit born block
      [nested_declaration_block tg md.univs (mvp_params md) (mvp_originals ..)
         (mvp_copies_T .. (mvp_bshare ..).bsh_T)];
    - per-key facts [kx_cu], [kx_args] (converting the born [ue] to
      [global_levels univs]), [kx_ccl], from the born capture check
      [mvp_copy_capb_bsh] (a conjunct of [mvp_born_okb_bsh]).

    [nopi] and [orig_okb] come from [tau_block_okb tg mt] exactly as in the
    old instance ([tau_compile_orig_okb]); they are taken inside the functor
    ([ModelNestedBornReal]).  [kx_real] is the joint born realization. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpCtorTyping NestedMvpArgsMt
  NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey NestedMvpBornCons NestedMvpBornAll
  NestedMvpBornArity NestedMvpBornBody.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornInst.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Let b := mvp_bshare rest kn tg md.
Let T := b.(bsh_T).
Definition mvp_born_mt : mutual_inductive_body :=
  nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals rest kn tg md)
    (mvp_copies_T rest tg md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T).
Let mt := mvp_born_mt.

Lemma born_mt_eq : (mvp_bshare rest kn tg md).(bsh_mt) = mt.
Proof. exact (mvp_bshare_mt_T (mk_global_env ContextSet.empty rest Retroknowledge.empty) kn tg md). Qed.

Lemma born_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md).
Proof. reflexivity. Qed.

Lemma born_mt_npars : mt.(ind_npars) = #|md.(ind_params)|.
Proof. by rewrite /mt /mvp_born_mt /= /mvp_params List.length_rev length_map. Qed.

Lemma born_mt_univ : mt.(ind_universes) = md.(ind_universes).
Proof. reflexivity. Qed.

Lemma born_mt_orig j bo : nth_error md.(ind_bodies) j = Some bo ->
  nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_params md) j (mvp_original_body rest kn tg md bo)).
Proof.
  intros hb. cbn [mt mvp_born_mt nested_declaration_block ind_bodies]. rewrite nth_error_mapi nth_error_app_lt.
  { rewrite /mvp_originals length_map. now apply nth_error_Some_length in hb. }
  rewrite /mvp_originals nth_error_map hb. reflexivity.
Qed.

Lemma born_mt_copy k cmd b0 bc : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc -> bc.(ind_indices) = [] ->
  ∑ B, nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base rest kn tg md k + b0)) = Some B ×
    List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md k).
Proof.
  intros hk hc hb hidx.
  have hk' := mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk.
  destruct (mvp_block_T_body (hxf := hxf) (ft := ft) rest kn tg md md.(ind_universes) b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T k cmd b0 bc hk' hc hb)
    as (bt & hbt & _ & hix).
  have eb : mvp_base_in rest (mvp_bkeys T) k = mvp_base rest kn tg md k.
  { have [E e] := mvp_bshare_pre (ft := ft) (hxf := hxf) rest kn tg md. cbv zeta in e. rewrite /T /b e.
    rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. rewrite mvp_share_keys. exact (mvp_base_in_app rest _ E k hk). }
  rewrite eb in hbt. exists bt. split; [exact hbt|].
  rewrite hix /T (mvp_bshare_old_caps (ft := ft) (hxf := hxf) rest kn tg md k hk) /nested_binders_context /NestedMvpCompile.mvp_copy_indices hidx /=
    app_nil_r List.rev_involutive. reflexivity.
Qed.

Section Gate.
Context (hok : mvp_born_okb_bsh rest kn tg md b).
Let hcpb : mvp_copy_capb_bsh rest kn tg md b :=
  proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv rest kn tg md b hok)))))).

Lemma born_kx_cu k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  closedu_instance 0 k.1.2 = true.
Proof.
  intros hk hcm.
  have hatl := mvp_bkey_atl (ft := ft) (hxf := hxf) rest kn tg md b k cmd hcpb (mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk) hcm.
  exact (proj1 (mvp_container_capb_atl_bsh_inv (ft := ft) (hxf := hxf) rest tg md _ _ _ _ _ _ hatl)).
Qed.

Lemma born_kx_ccl : mvp_caps_closedb rest kn tg md = true.
Proof. exact (mvp_bshare_hccl (ft := ft) (hxf := hxf) rest kn tg md hcpb). Qed.

(** [kx_args]: the [ue] is the one the born capture check chooses; its
    levels are global as soon as the container levels are (the
    [keys_levels] fact of the old instance, [mvp_key_levels] below). *)
Lemma born_kx_args_lv (G : LevelSet.t) k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) G ->
  sigT (fun ue : option LevelSet.t => mvp_ue_ok ue G /\
    mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true).
Proof.
  intros hk hcm hlv.
  have hatl := mvp_bkey_atl (ft := ft) (hxf := hxf) rest kn tg md b k cmd hcpb (mvp_bshare_old_in (ft := ft) (hxf := hxf) rest kn tg md k hk) hcm.
  set ue := mvp_bkey_ue rest tg md _ _ k cmd in hatl.
  have [_ [hargs _]] := mvp_container_capb_atl_bsh_inv (ft := ft) (hxf := hxf) rest tg md _ _ _ _ _ _ hatl.
  rewrite (mvp_bshare_old_caps (ft := ft) (hxf := hxf) rest kn tg md k hk) born_mt_eq in hargs.
  exists ue. split; [|exact hargs].
  clear hargs hatl. rewrite /ue /mvp_bkey_ue. by case: mvp_container_capb_atl_bsh.
Qed.
End Gate.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.

Lemma born_kx_args univs retro (wfr : wf (mk_global_env univs rest retro))
  (hud : on_udecl univs md.(ind_universes)) (fkn : fresh_global kn rest)
  (onI : on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md)
  (hok : mvp_born_okb_bsh rest kn tg md b) k cmd :
  In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
    mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true).
Proof.
  intros hk hcm. apply (born_kx_args_lv hok _ k cmd hk hcm).
  exact (mvp_key_levels (pst := pst) (gcc := gcc) (mk_global_env univs rest retro) kn md wfr hud fkn onI k cmd hcm).
Qed.
End BornInst.
