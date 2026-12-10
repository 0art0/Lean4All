(** * Run 101 (D100-1): the per-entry capture check on a pluggable argument check (n5, n6)

    [mvp_container_capb_atl_g acb] is [mvp_container_capb_atl_n3]
    (NestedMvpBornChecksN3.v) with its argument conjunct
    [mvp_args_capb_mt ue Σ target md mt caps k cmd] replaced by
    [acb ue mt caps k cmd]; every other conjunct (closed instance,
    recursive constructors, sorts, lead, indices, beta) is unchanged.  On
    top of it: the [None]-then-[Some L] capture check
    [mvp_container_capb_g_l], the copy check [mvp_copy_capb_g_l] and the
    born acceptance [mvp_born_okb_gu] (= [mvp_born_okb_n3u] with the copy
    check replaced).  Each one has an old-implies-new lemma ([_of]) under
    [acb_of : args_capb_mt -> acb].

    Instances:
    - n5: [acb := mvp_args_capb_n5 ue Σ kn target md] (run 100 arm,
      NestedMvpArgSOpen.v): [mvp_container_capb_atl_n5],
      [mvp_copy_capb_n5_l], [mvp_born_okb_n5u];
    - n6: [acb := mvp_args_capb_n6 ue Σ kn target md] (run 101 let-aware
      arm, NestedMvpArgSOpenZ.v): [..._n6...].
    Chain: [mvp_born_okb_n3u -> mvp_born_okb_n5u -> mvp_born_okb_n6u].

    Soundness: [copy_subslet_tgt_atl_n5] / [_n6]: in the context of
    [copy_subslet_tgt_n5] (section [SoundN5] of NestedMvpArgSOpen.v) with
    the argument hypothesis replaced by the acceptance of the entry
    ([hatl]), the arguments form a substitution of the container
    parameters.  [mvp_copy_capb_g_l_entry] extracts, from the copy check,
    the per-entry acceptance at [ue = None] or [ue = Some L]. *)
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
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
From Stdlib Require Import ssreflect ssrbool.

Section G.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Definition mvp_container_capb_atl_g (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if acb ue mt caps k cmd then
  if mvp_rec_ctors_okb_n3 sb Σ target md T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_yb mvp_yx Σ k.1.1 cmd then
  if mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_g_inv T ue k cmd mt caps : mvp_container_capb_atl_g T ue k cmd mt caps ->
  closedu_instance 0 k.1.2 /\ acb ue mt caps k cmd /\ mvp_copy_indices_wb mvp_wx (mvp_copy_cv Σ) ue Σ k cmd.
Proof.
  rw /mvp_container_capb_atl_g.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. by case: mvp_copy_indices_wb.
Qed.

Definition mvp_container_capb_g_l (L : LevelSet.t) (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_g T None k cmd mt caps then true
  else mvp_container_capb_atl_g T (Some L) k cmd mt caps.

Lemma mvp_container_capb_g_l_ue L T k cmd mt caps : mvp_container_capb_g_l L T k cmd mt caps ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_g T ue k cmd mt caps }.
Proof.
  rw /mvp_container_capb_g_l.
  destruct (mvp_container_capb_atl_g T None k cmd mt caps) eqn:e.
  - intros _. exists None. split; [now left|exact e].
  - intros h. exists (Some L). split; [now right|exact h].
Qed.

Definition mvp_copy_capb_g_l (L : LevelSet.t) (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_g_l L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

(** The per-entry acceptance read off the copy check. *)
Lemma mvp_copy_capb_g_l_entry L b e cmd : mvp_copy_capb_g_l L b -> In e b.(bsh_T) -> mvp_container Σ e.1 = Some cmd ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_g b.(bsh_T) ue e.1 cmd b.(bsh_mt) e.2 }.
Proof.
  rw /mvp_copy_capb_g_l => /andP [/andP [/forallb_forall h _] _] he hc.
  move: (h e he). rw hc. exact (mvp_container_capb_g_l_ue _ _ _ _ _ _).
Qed.

Definition mvp_born_okb_gu lk oki cv (b : mvp_bshared) : bool :=
  let L := mvp_tab_levels Σ md b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3 sb Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_keyb_n3 sb Σ kn target md b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_g_l L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

End G.

(** Old implies new, under an argument check that accepts more. *)
Section Of.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb0 acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool)
  (acb_of : forall ue mt caps k cmd, acb0 ue mt caps k cmd -> acb ue mt caps k cmd).

Lemma mvp_container_capb_atl_g_of T ue k cmd mt caps :
  mvp_container_capb_atl_g sb Σ target md acb0 T ue k cmd mt caps -> mvp_container_capb_atl_g sb Σ target md acb T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_g.
  case: closedu_instance => //. destruct (acb0 ue mt caps k cmd) eqn:e; [|done].
  by rw (acb_of _ _ _ _ _ e).
Qed.

Lemma mvp_container_capb_g_l_of L T k cmd mt caps :
  mvp_container_capb_g_l sb Σ target md acb0 L T k cmd mt caps -> mvp_container_capb_g_l sb Σ target md acb L T k cmd mt caps.
Proof.
  rw /mvp_container_capb_g_l.
  destruct (mvp_container_capb_atl_g sb Σ target md acb0 T None k cmd mt caps) eqn:e.
  - by rw (mvp_container_capb_atl_g_of _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_atl_g_of _ _ _ _ _ _ h). by case: mvp_container_capb_atl_g.
Qed.

Lemma mvp_copy_capb_g_l_of L b :
  mvp_copy_capb_g_l sb Σ kn target md acb0 L b -> mvp_copy_capb_g_l sb Σ kn target md acb L b.
Proof.
  rw /mvp_copy_capb_g_l => /andP [/andP [/forallb_forall h h2] h3]. rw h2 h3 !andbT.
  apply/forallb_forall => e he. move: (h e he). destruct mvp_container; [|done].
  exact (mvp_container_capb_g_l_of _ _ _ _ _ _).
Qed.

Lemma mvp_born_okb_gu_of lk oki cv b :
  mvp_born_okb_gu sb Σ kn target md acb0 lk oki cv b -> mvp_born_okb_gu sb Σ kn target md acb lk oki cv b.
Proof.
  rw /mvp_born_okb_gu. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3 => //.
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  destruct (mvp_copy_capb_g_l sb Σ kn target md acb0 _ b) eqn:e; [|done].
  by rw (mvp_copy_capb_g_l_of _ _ e).
Qed.
End Of.

(** The n3 checks are the generic ones at [mvp_args_capb_mt]. *)
Section N3.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_mt (ue : option LevelSet.t) (mt : mutual_inductive_body) (caps : list nested_binder) (k : mvp_key)
  (cmd : mutual_inductive_body) : bool := mvp_args_capb_mt ue Σ target md mt caps k cmd.

Lemma mvp_born_okb_n3u_g lk oki cv b :
  mvp_born_okb_n3u sb Σ kn target md lk oki cv b = mvp_born_okb_gu sb Σ kn target md mvp_acb_mt lk oki cv b.
Proof. reflexivity. Qed.

Lemma mvp_copy_capb_n3_l_g L b :
  mvp_copy_capb_n3_l sb Σ kn target md L b = mvp_copy_capb_g_l sb Σ kn target md mvp_acb_mt L b.
Proof. reflexivity. Qed.
End N3.

(** ** Instances n5 and n6 *)
Section Inst.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_n5 ue mt caps k cmd : bool := mvp_args_capb_n5 ue Σ kn target md mt caps k cmd.
Definition mvp_acb_n6 ue mt caps k cmd : bool := mvp_args_capb_n6 ue Σ kn target md mt caps k cmd.

Definition mvp_container_capb_atl_n5 := mvp_container_capb_atl_g sb Σ target md mvp_acb_n5.
Definition mvp_container_capb_n5_l := mvp_container_capb_g_l sb Σ target md mvp_acb_n5.
Definition mvp_copy_capb_n5_l := mvp_copy_capb_g_l sb Σ kn target md mvp_acb_n5.
Definition mvp_born_okb_n5u := mvp_born_okb_gu sb Σ kn target md mvp_acb_n5.
Definition mvp_container_capb_atl_n6 := mvp_container_capb_atl_g sb Σ target md mvp_acb_n6.
Definition mvp_container_capb_n6_l := mvp_container_capb_g_l sb Σ target md mvp_acb_n6.
Definition mvp_copy_capb_n6_l := mvp_copy_capb_g_l sb Σ kn target md mvp_acb_n6.
Definition mvp_born_okb_n6u := mvp_born_okb_gu sb Σ kn target md mvp_acb_n6.

Lemma mvp_acb_n5_of ue mt caps k cmd : mvp_acb_mt Σ target md ue mt caps k cmd -> mvp_acb_n5 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n5_of_mt ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_acb_n6_of_n5 ue mt caps k cmd : mvp_acb_n5 ue mt caps k cmd -> mvp_acb_n6 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n6_of_n5 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_container_capb_atl_n5_of T ue k cmd mt caps :
  mvp_container_capb_atl_n3 sb Σ target md T ue k cmd mt caps -> mvp_container_capb_atl_n5 T ue k cmd mt caps.
Proof. exact (mvp_container_capb_atl_g_of sb Σ target md _ _ mvp_acb_n5_of T ue k cmd mt caps). Qed.

Lemma mvp_copy_capb_n5_l_of L b : mvp_copy_capb_n3_l sb Σ kn target md L b -> mvp_copy_capb_n5_l L b.
Proof. rw mvp_copy_capb_n3_l_g. exact (mvp_copy_capb_g_l_of sb Σ kn target md _ _ mvp_acb_n5_of L b). Qed.

Lemma mvp_born_okb_n5u_of lk oki cv b : mvp_born_okb_n3u sb Σ kn target md lk oki cv b -> mvp_born_okb_n5u lk oki cv b.
Proof. rw mvp_born_okb_n3u_g. exact (mvp_born_okb_gu_of sb Σ kn target md _ _ mvp_acb_n5_of lk oki cv b). Qed.

Lemma mvp_copy_capb_n6_l_of_n5 L b : mvp_copy_capb_n5_l L b -> mvp_copy_capb_n6_l L b.
Proof. exact (mvp_copy_capb_g_l_of sb Σ kn target md _ _ mvp_acb_n6_of_n5 L b). Qed.

Lemma mvp_born_okb_n6u_of_n5 lk oki cv b : mvp_born_okb_n5u lk oki cv b -> mvp_born_okb_n6u lk oki cv b.
Proof. exact (mvp_born_okb_gu_of sb Σ kn target md _ _ mvp_acb_n6_of_n5 lk oki cv b). Qed.

Lemma mvp_container_capb_atl_n5_args T ue k cmd mt caps : mvp_container_capb_atl_n5 T ue k cmd mt caps ->
  mvp_args_capb_n5 ue Σ kn target md mt caps k cmd.
Proof. move/mvp_container_capb_atl_g_inv => [_ [h _]]. exact h. Qed.

Lemma mvp_container_capb_atl_n6_args T ue k cmd mt caps : mvp_container_capb_atl_n6 T ue k cmd mt caps ->
  mvp_args_capb_n6 ue Σ kn target md mt caps k cmd.
Proof. move/mvp_container_capb_atl_g_inv => [_ [h _]]. exact h. Qed.
End Inst.

(** ** Soundness: an accepted entry gives the parameter substitution *)
Section WithOrcS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Section SoundAtlN5.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let Σs := arities_env Σ kn md.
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
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (sb : bool) (T : mvp_btab)
  (hatl : mvp_container_capb_atl_n5 sb D kn target md T ue k cmd mt0 kc = true).

Lemma copy_subslet_tgt_atl_n5 (wfΣt : wf (arities_env (Σ0, md.(ind_universes)) target
    (nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) cps)).1) :
  subslet (arities_env (Σ0, md.(ind_universes)) target
    (nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) cps))
    (md.(ind_params) ,,, nested_binders_context kc) (List.rev k.2) cmd.(ind_params)@[k.1.2].
Proof.
  have hargs := mvp_container_capb_atl_n5_args sb D kn target md T ue k cmd mt0 kc hatl.
  eapply (copy_subslet_tgt_n5 (orc := orc) (hxf := hxf)); eassumption.
Qed.
End SoundAtlN5.

Section SoundAtlN6.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let Σs := arities_env Σ kn md.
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
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (sb : bool) (T : mvp_btab)
  (hatl : mvp_container_capb_atl_n6 sb D kn target md T ue k cmd mt0 kc = true).

Lemma copy_subslet_tgt_atl_n6 (wfΣt : wf (arities_env (Σ0, md.(ind_universes)) target
    (nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) cps)).1) :
  subslet (arities_env (Σ0, md.(ind_universes)) target
    (nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) cps))
    (md.(ind_params) ,,, nested_binders_context kc) (List.rev k.2) cmd.(ind_params)@[k.1.2].
Proof.
  have hargs := mvp_container_capb_atl_n6_args sb D kn target md T ue k cmd mt0 kc hatl.
  have hidxa := mvp_indexed_capb_asmb _ _ _ _ hidx.
  eapply (copy_subslet_tgt_n6 (orc := orc) (hxf := hxf)); eassumption.
Qed.
End SoundAtlN6.
End WithOrcS.
