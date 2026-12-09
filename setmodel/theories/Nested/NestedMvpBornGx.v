(** * Run 117 (T3 / D116-3): the per-entry acceptance, parametric in the index oracle

    [mvp_container_capb_atl_g] (NestedMvpBornN5.v) tests the index
    telescopes of a container, instantiated at the key
    ([mvp_copy_indices_wb]), with the hard-coded conversion oracle
    [mvp_copy_cv Σ].  On the real block of [typing] the two [All2] keys are
    refused there and accepted with the certified oracle [mvp_copy_dv8]
    (NestedMvpArgSOpenZ14.v).

    This file restates the chain with one more parameter, the index oracle
    [icv]:

    - [mvp_copy_indices_xb icv ue k cmd] is the old test, or (lazy [if],
      evaluated only where the old one fails) the same test with [icv];
    - [mvp_container_capb_atl_gx], [mvp_container_capb_gx_l],
      [mvp_copy_capb_gx_l], [mvp_born_okb_guex] are the definitions of
      NestedMvpBornN5.v / NestedMvpBornN12.v with that test.

    Old implies new for every [icv]: [mvp_container_capb_atl_gx_of_g],
    [mvp_copy_capb_gx_l_of_g], [mvp_born_okb_guex_of_gue].  Inversions:
    [mvp_container_capb_atl_gx_inv], [mvp_copy_indices_xb_inv] (one of the
    two oracles accepts), [mvp_copy_capb_gx_l_entry],
    [mvp_born_okb_guex_copy].

    Nothing here is wired into the gate.  The soundness hypothesis on
    [icv] is [mvp_cv_sound] (NestedMvpConv.v); for [mvp_copy_dv8] it is
    [mvp_cv_d8_sound] (NestedMvpConvRup.v).  The consumers are in
    NestedMvpBornGxS.v. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5 NestedMvpBornN12.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section GX.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).
Context (icv : context -> Sort.t -> term -> term -> bool).

Definition mvp_copy_indices_xb (ue : option LevelSet.t) (k : mvp_key) (cmd : mutual_inductive_body) : bool :=
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then true
  else mvp_copy_indices_wb mvp_wx icv ue Σ k cmd.

Lemma mvp_copy_indices_xb_inv ue k cmd : mvp_copy_indices_xb ue k cmd ->
  {mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd} + {mvp_copy_indices_wb mvp_wx icv ue Σ k cmd}.
Proof.
  rw /mvp_copy_indices_xb. destruct (mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd).
  - intros _. now left.
  - intros h. now right.
Qed.

Definition mvp_container_capb_atl_gx (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if acb ue mt caps k cmd then
  if mvp_rec_ctors_okb_n3 sb Σ target md T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_xb ue k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_gx_inv T ue k cmd mt caps : mvp_container_capb_atl_gx T ue k cmd mt caps ->
  closedu_instance 0 k.1.2 /\ acb ue mt caps k cmd /\ mvp_copy_indices_xb ue k cmd.
Proof.
  rw /mvp_container_capb_atl_gx.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. by case: mvp_copy_indices_xb.
Qed.

Lemma mvp_container_capb_atl_gx_of_g T ue k cmd mt caps :
  mvp_container_capb_atl_g sb Σ target md acb T ue k cmd mt caps -> mvp_container_capb_atl_gx T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_g /mvp_container_capb_atl_gx /mvp_copy_indices_xb.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. by case: mvp_copy_indices_wb.
Qed.

Definition mvp_container_capb_gx_l (L : LevelSet.t) (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_gx T None k cmd mt caps then true
  else mvp_container_capb_atl_gx T (Some L) k cmd mt caps.

Lemma mvp_container_capb_gx_l_ue L T k cmd mt caps : mvp_container_capb_gx_l L T k cmd mt caps ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_gx T ue k cmd mt caps }.
Proof.
  rw /mvp_container_capb_gx_l.
  destruct (mvp_container_capb_atl_gx T None k cmd mt caps) eqn:e.
  - intros _. exists None. split; [now left|exact e].
  - intros h. exists (Some L). split; [now right|exact h].
Qed.

Lemma mvp_container_capb_gx_l_of_g L T k cmd mt caps :
  mvp_container_capb_g_l sb Σ target md acb L T k cmd mt caps -> mvp_container_capb_gx_l L T k cmd mt caps.
Proof.
  rw /mvp_container_capb_g_l /mvp_container_capb_gx_l.
  destruct (mvp_container_capb_atl_g sb Σ target md acb T None k cmd mt caps) eqn:e.
  - by rw (mvp_container_capb_atl_gx_of_g _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_atl_gx_of_g _ _ _ _ _ _ h). by case: mvp_container_capb_atl_gx.
Qed.

Definition mvp_copy_capb_gx_l (L : LevelSet.t) (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_gx_l L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Lemma mvp_copy_capb_gx_l_entry L b e cmd : mvp_copy_capb_gx_l L b -> In e b.(bsh_T) -> mvp_container Σ e.1 = Some cmd ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_gx b.(bsh_T) ue e.1 cmd b.(bsh_mt) e.2 }.
Proof.
  rw /mvp_copy_capb_gx_l => /andP [/andP [/forallb_forall h _] _] he hc.
  move: (h e he). rw hc. exact (mvp_container_capb_gx_l_ue _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_gx_l_of_g L b :
  mvp_copy_capb_g_l sb Σ kn target md acb L b -> mvp_copy_capb_gx_l L b.
Proof.
  rw /mvp_copy_capb_g_l /mvp_copy_capb_gx_l => /andP [/andP [/forallb_forall h h2] h3]. rw h2 h3 !andbT.
  apply/forallb_forall => e he. move: (h e he). destruct mvp_container; [|done].
  exact (mvp_container_capb_gx_l_of_g _ _ _ _ _ _).
Qed.

(** The twin acceptance [mvp_born_okb_gue] (NestedMvpBornN12.v) with the
    parametric per-entry cap. *)
Definition mvp_born_okb_guex (Lf : mvp_btab -> LevelSet.t) lk oki cv (b : mvp_bshared) : bool :=
  let L := Lf b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_gx_l L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_guex_of_gue Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf acb lk oki cv b -> mvp_born_okb_guex Lf lk oki cv b.
Proof.
  rw /mvp_born_okb_gue /mvp_born_okb_guex. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3 => //.
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  destruct (mvp_copy_capb_g_l sb Σ kn target md acb _ b) eqn:e; [|done].
  by rw (mvp_copy_capb_gx_l_of_g _ _ e).
Qed.

Lemma mvp_born_okb_guex_copy Lf lk oki cv b :
  mvp_born_okb_guex Lf lk oki cv b -> mvp_copy_capb_gx_l (Lf b.(bsh_T)) b.
Proof.
  rw /mvp_born_okb_guex. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3 => //.
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  by case: mvp_copy_capb_gx_l.
Qed.

End GX.
