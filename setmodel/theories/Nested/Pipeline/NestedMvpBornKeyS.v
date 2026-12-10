(** * Run 118 (D117-3): the key check of the born acceptance, reading the
    compiled block from the table

    The key check [mvp_born_keyb_n3] (NestedMvpBornChecksN3.v) tests the
    β-fields of every key with [mvp_beta_alt .. kn ..] (NestedMvpTarget.v),
    whose alternatives [mvp_beta_copyb], [mvp_beta_ccopyb],
    [mvp_beta_lccopyb], [mvp_beta_lcupb] read the sort and the indices of a
    copy in [mvp_compile Σ kn target md], recomputed at every call (on the
    block of [typing]: 220 s per alternative and per field in the native
    recorder, 1343 s for the whole check).

    NestedMvpTarget.v already has the same alternatives reading a block
    given as a value ([mvp_beta_alt_mt], run 31), and the table carries the
    compiled block: [msh_mt (bsh_sh b)], which is [mvp_compile Σ kn target
    md] for the shared structure [mvp_share] ([mvp_share_mt]).

    - [mvp_born_keyb_mt mtc b]: the text of [mvp_born_keyb_n3] with
      [mvp_beta_alt_mt .. mtc ..];
    - [mvp_born_keyb_mt_eq]: at [mtc := mvp_compile Σ kn target md] it is
      [mvp_born_keyb_n3] (by conversion);
    - [mvp_born_keyb_sh b := mvp_born_keyb_mt (msh_mt (bsh_sh b)) b]: the
      block is read from the table, nothing is recompiled;
    - [mvp_born_keyb_sh_eq], [mvp_born_keyb_sh_share]: it EQUALS
      [mvp_born_keyb_n3 b] when the table's block is the compiled one, in
      particular when [bsh_sh b = mvp_share Σ kn target md];
      [mvp_born_keyb_sh_n3] is the case of the table
      [mvp_bshare_bixk_n3];
    - [mvp_born_okb_gul8s]: the acceptance [mvp_born_okb_gul8]
      (NestedMvpBornLx.v) with that key check; [mvp_born_okb_gul8s_eq]
      (equal to the acceptance with [mvp_born_keyb_n3] under the same
      hypothesis), [mvp_born_okb_gul8s_of_gue8].

    Second part (D117-2, part 3): the β-lead test of the key check at the
    lead oracle.

    - [mvp_born_keyb_mtx lcv mtc b]: [mvp_born_keyb_mt] with
      [mvp_beta_key_okb_wylx lcv] (NestedMvpCtorTyping.v), i.e. the old
      test, or (lazy [if]) the same field test with the β-lead test taken
      with [lcv];
    - [mvp_born_keyb_mtx_of_mt]: old implies new, for every [lcv];
    - [mvp_born_keyb_mtx_in]: the conjuncts for one key, in the form of
      the hypotheses [hico], [hro], [hs2k], [hbk] of the consumer theorems
      ([born_ctor_any_typed], NestedMvpBornOld.v) at [cvl := lcv];
    - [mvp_born_keyb_shx lcv b], [mvp_born_okb_gul8x]: the key check and
      the acceptance at the table's block and the lead oracle
      [mvp_copy_cvy8]; [mvp_born_okb_gul8x_of_gul8s].

    The live gate is untouched.  No new typing rule, hypothesis or axiom. *)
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
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section KS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_born_keyb_mt (mtc : mutual_inductive_body) (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ target mvp_ssw k cmd then
        mvp_beta_key_okb_wyl ue Σ target md true (mvp_beta_alt_mt ue Σ target md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_keyb_mt_eq b :
  mvp_born_keyb_mt (mvp_compile Σ kn target md) b = mvp_born_keyb_n3 sb Σ kn target md b.
Proof. reflexivity. Qed.

Definition mvp_born_keyb_sh (b : mvp_bshared) : bool := mvp_born_keyb_mt b.(bsh_sh).(msh_mt) b.

Lemma mvp_born_keyb_sh_eq b : b.(bsh_sh).(msh_mt) = mvp_compile Σ kn target md ->
  mvp_born_keyb_sh b = mvp_born_keyb_n3 sb Σ kn target md b.
Proof. unfold mvp_born_keyb_sh. intros ->. exact (mvp_born_keyb_mt_eq b). Qed.

Lemma mvp_born_keyb_sh_share b : b.(bsh_sh) = mvp_share Σ kn target md ->
  mvp_born_keyb_sh b = mvp_born_keyb_n3 sb Σ kn target md b.
Proof. intros e. apply mvp_born_keyb_sh_eq. rw e. exact (mvp_share_mt Σ kn target md). Qed.

Lemma mvp_born_keyb_sh_n3 :
  mvp_born_keyb_sh (mvp_bshare_bixk_n3 sb Σ kn target md) =
  mvp_born_keyb_n3 sb Σ kn target md (mvp_bshare_bixk_n3 sb Σ kn target md).
Proof. apply mvp_born_keyb_sh_share. reflexivity. Qed.

Context {cf : checker_flags}.
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Definition mvp_born_okb_gul8s (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul8 sb Σ kn target md acb mvp_born_keyb_sh Lf b.

Lemma mvp_born_okb_gul8s_eq Lf b : b.(bsh_sh).(msh_mt) = mvp_compile Σ kn target md ->
  mvp_born_okb_gul8s Lf b = mvp_born_okb_gul8 sb Σ kn target md acb (mvp_born_keyb_n3 sb Σ kn target md) Lf b.
Proof.
  intros e. unfold mvp_born_okb_gul8s, mvp_born_okb_gul8, mvp_born_okb_gulx.
  rw (mvp_born_keyb_sh_eq b e). reflexivity.
Qed.

Lemma mvp_born_okb_gul8s_of_gue8 Lf b : b.(bsh_sh).(msh_mt) = mvp_compile Σ kn target md ->
  mvp_born_okb_gue8 sb Σ kn target md acb Lf (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy8 Σ) b ->
  mvp_born_okb_gul8s Lf b.
Proof.
  intros e h. rw (mvp_born_okb_gul8s_eq Lf b e).
  exact (mvp_born_okb_gul8_of_gue8 sb Σ kn target md acb Lf b h).
Qed.

(** ** The β-lead test at the lead oracle *)

Definition mvp_born_keyb_mtx (lcv : context -> Sort.t -> term -> term -> bool) (mtc : mutual_inductive_body)
  (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_copy_orderb Σ k.1.1 cmd then
      if mvp_s2_key_okb Σ target mvp_ssw k cmd then
        mvp_beta_key_okb_wylx lcv ue Σ target md (mvp_beta_alt_mt ue Σ target md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_keyb_mtx_of_mt lcv mtc b : mvp_born_keyb_mt mtc b -> mvp_born_keyb_mtx lcv mtc b.
Proof.
  unfold mvp_born_keyb_mt, mvp_born_keyb_mtx. move/forallb_forall => h. apply/forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  destruct (mvp_icontainer_nu cmd); [|done]. destruct (cmd.(ind_npars) =? #|k.2|); [|done].
  destruct (mvp_copy_orderb Σ k.1.1 cmd); [|done]. destruct (mvp_s2_key_okb Σ target mvp_ssw k cmd); [|done].
  exact (mvp_beta_key_okb_wylx_of _ _ _ _ _ _ _ _ _ _ _).
Qed.

Lemma mvp_born_keyb_mtx_in lcv mtc b k cmd : mvp_born_keyb_mtx lcv mtc b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  let caps := mvp_bcaps b.(bsh_T) k in
  let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
  [/\ icontainer_nu_spec cmd, cmd.(ind_npars) = #|k.2|, mvp_copy_orderb Σ k.1.1 cmd, mvp_s2_key_okb Σ target mvp_ssw k cmd &
      mvp_beta_key_okb_wylx lcv ue Σ target md (mvp_beta_alt_mt ue Σ target md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true].
Proof.
  unfold mvp_born_keyb_mtx. move/forallb_forall => h hin hc. move: (h k hin). rw hc. cbv zeta.
  destruct (mvp_icontainer_nu cmd) eqn:e1; [|done]. destruct (Nat.eqb_spec cmd.(ind_npars) #|k.2|) as [e2|]; [|done].
  destruct (mvp_copy_orderb Σ k.1.1 cmd); [|done]. destruct (mvp_s2_key_okb Σ target mvp_ssw k cmd); [|done].
  intros hb. split; [exact (proj1 (mvp_icontainer_nu_spec cmd) e1)|exact e2|reflexivity|reflexivity|exact hb].
Qed.

Definition mvp_born_keyb_shx (lcv : context -> Sort.t -> term -> term -> bool) (b : mvp_bshared) : bool :=
  mvp_born_keyb_mtx lcv b.(bsh_sh).(msh_mt) b.

Lemma mvp_born_keyb_shx_of_sh lcv b : mvp_born_keyb_sh b -> mvp_born_keyb_shx lcv b.
Proof. exact (mvp_born_keyb_mtx_of_mt lcv _ b). Qed.

Definition mvp_born_okb_gul8x (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul8 sb Σ kn target md acb (mvp_born_keyb_shx (mvp_copy_cvy8 Σ)) Lf b.

Lemma mvp_born_okb_gul8x_of_gul8s Lf b : mvp_born_okb_gul8s Lf b -> mvp_born_okb_gul8x Lf b.
Proof.
  unfold mvp_born_okb_gul8s, mvp_born_okb_gul8x, mvp_born_okb_gul8.
  apply mvp_born_okb_gulx_kb. intros _. exact (mvp_born_keyb_shx_of_sh _ b).
Qed.

End KS.
