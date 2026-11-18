(* Distributed under the terms of the MIT license. *)
(** * Decision F stage 3 (run 65): the per-key hypotheses of the born table

    [born_field_typed] / [born_ctor_typed] take, for every key [k'] of the
    born table [T], hypotheses [hkey] about the copy of [k'].  Since run 65
    the argument check in them reads the bodies of the BORN block
    ([mvp_args_capb_mt .. mt ..], option (i) of run 64: the generic
    [Section Copy] of [NestedMvpCtorTyping] reads any block [mt0] whose
    bodies agree in sort and indices with the section block).

    This file discharges the parts of [hkey] read off the born capture
    conjunct [mvp_copy_capb_bsh] of [mvp_born_okb_bsh]: for every key of the
    table, at the [ue] that the gate chooses for it ([mvp_bkey_ue]),
    - [mvp_ue_ok ue (global_ext_levels Σ)];
    - [mvp_args_capb_mt ue .. (bsh_mt b) (mvp_bcaps T k) k cmd];
    - [mvp_copy_ix_wb .. ue .. k bc] for every body [bc];
    - [closedu_instance 0 k.1.2].
    The consistency of the instance and the well-formedness of the copy
    sorts of a born key are NOT read off the gate here (see the handoff). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_bcaps_in (T : mvp_btab) k : In k (mvp_bkeys T) -> In (k, mvp_bcaps T k) T.
Proof.
  rewrite /mvp_bkeys /mvp_bcaps. intros h.
  destruct (find (fun e => k == e.1) T) as [e|] eqn:hf.
  - apply find_some in hf as [hin he]. apply eqb_eq in he. subst k. by destruct e.
  - apply in_map_iff in h as [e [<- hin]]. have := find_none _ _ hf e hin. by rewrite eqb_refl.
Qed.

Section BornKey.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Section Gate.
Context (D : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** The [ue] the born capture check chooses for the key [k]. *)
Definition mvp_bkey_ue (T : mvp_btab) (mt : mutual_inductive_body) (k : mvp_key) (cmd : mutual_inductive_body) : option LevelSet.t :=
  if mvp_container_capb_atl_bsh D target md T None k cmd mt (mvp_bcaps T k) then None else Some (mvp_levels md cmd).

Lemma mvp_container_capb_atl_bsh_inv T ue k cmd mt caps :
  mvp_container_capb_atl_bsh D target md T ue k cmd mt caps ->
  closedu_instance 0 k.1.2 /\ mvp_args_capb_mt ue D target md mt caps k cmd = true /\
  mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd.
Proof.
  rewrite /mvp_container_capb_atl_bsh.
  case: closedu_instance => //. case: mvp_args_capb_mt => //. case: mvp_rec_ctors_okb_b => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. case: mvp_copy_indices_wb => //.
Qed.

Lemma mvp_bkey_atl (b : mvp_bshared) k cmd :
  mvp_copy_capb_bsh D kn target md b -> In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  mvp_container_capb_atl_bsh D target md b.(bsh_T) (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) k cmd b.(bsh_mt)
    (mvp_bcaps b.(bsh_T) k).
Proof.
  rewrite /mvp_copy_capb_bsh. move/andP => [/andP [hf _] _] hk hcm.
  have h := proj1 (forallb_forall _ _) hf _ (mvp_bcaps_in _ _ hk). cbv beta in h. cbn [fst snd] in h.
  rewrite hcm in h. move: h. rewrite /mvp_container_capb_bsh /mvp_bkey_ue.
  case e: (mvp_container_capb_atl_bsh D target md (bsh_T b) None k cmd (bsh_mt b) (mvp_bcaps (bsh_T b) k)); move=> h;
    [exact e|exact h].
Qed.

(** The gate-read parts of [hkey] at the chosen [ue]. *)
Lemma mvp_bkey_gate (b : mvp_bshared) k cmd b0 bc :
  mvp_copy_capb_bsh D kn target md b -> In k (mvp_bkeys b.(bsh_T)) -> mvp_container D k = Some cmd ->
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  closedu_instance 0 k.1.2 /\
  mvp_args_capb_mt (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) D target md b.(bsh_mt) (mvp_bcaps b.(bsh_T) k) k cmd = true /\
  mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) (mvp_bkey_ue b.(bsh_T) b.(bsh_mt) k cmd) D k bc.
Proof.
  intros hc hk hcm hb.
  have [hu [ha hi]] := mvp_container_capb_atl_bsh_inv _ _ _ _ _ _ (mvp_bkey_atl b k cmd hc hk hcm).
  split; [exact hu|split; [exact ha|]].
  exact (proj1 (forallb_forall _ _) hi bc (nth_error_In _ _ hb)).
Qed.
End Gate.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs) (fkn : fresh_global kn D)
  (onI : on_inductive (lift_typing typing) Σ kn md).

Lemma mvp_bkey_hue T mt k cmd : mvp_container D k = Some cmd ->
  mvp_ue_ok (mvp_bkey_ue D target md T mt k cmd) (global_ext_levels Σ).
Proof.
  intros hcm. rewrite /mvp_bkey_ue. destruct mvp_container_capb_atl_bsh; [exact I|]. cbn.
  intros l hl. apply LevelSet.union_spec. right.
  exact (mvp_key_levels Σ0 kn md wfΣ0 hud fkn onI k cmd hcm l hl).
Qed.

(** The born block of [mvp_bshare] is the block of [born_ctor_typed] at
    the table and keys of the share. *)
Lemma mvp_bshare_mt_T :
  let b := mvp_bshare D kn target md in
  b.(bsh_mt) = nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) b.(bsh_T)).
Proof.
  cbv zeta. rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_mt bsh_sh bsh_T]. by rewrite mvp_share_origs.
Qed.

(** Run 65, item 1: the [ue], [mvp_args_capb_mt] and [mvp_copy_ix_wb]
    parts of [hkey] of [born_field_typed] / [born_ctor_typed], for every key
    of the table of [mvp_bshare], from the born capture conjunct. *)
Theorem mvp_bshare_hkey_gate (hc : mvp_copy_capb_bsh D kn target md (mvp_bshare D kn target md)) :
  let b := mvp_bshare D kn target md in
  let T := b.(bsh_T) in
  let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md)
    (mvp_copies_T D target md b.(bsh_sh).(msh_ik) b.(bsh_sh).(msh_keys) T) in
  forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
  nth_error cmd'.(ind_bodies) b0 = Some bc' ->
  {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
    closedu_instance 0 k'.1.2 /\
    mvp_args_capb_mt ue' D target md mt (mvp_bcaps T k') k' cmd' = true /\
    mvp_copy_ix_wb mvp_wx (mvp_copy_cv D) ue' D k' bc'}.
Proof.
  intros b T mt k' cmd' b0 bc' hk hcm hb.
  exists (mvp_bkey_ue D target md T b.(bsh_mt) k' cmd').
  split; [exact (mvp_bkey_hue T b.(bsh_mt) k' cmd' hcm)|].
  rewrite /mt -mvp_bshare_mt_T. exact (mvp_bkey_gate D kn target md b k' cmd' b0 bc' hc hk hcm hb).
Qed.
End BornKey.
