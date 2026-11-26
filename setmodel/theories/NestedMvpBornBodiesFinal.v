(** * Run 127 (T4): the body checks of the final born block

    From the final acceptance [mvp_born_okb_final] (and the old decidable
    source checks), every body of the emitted block -- originals and
    copies -- passes [nested_body_check]: [mvp_born_final_bodies].
    This file holds the structural layer: the inversion of the emitted
    copy list, the key consistency and the arity checks (hence the
    well-formedness of the arity environment). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section InvN2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.

Lemma mvp_bixk_nodup_n2 sb D target md T : mvp_bixk_closedb_n2 sb D target md T -> NoDup (mvp_bkeys T).
Proof.
  rewrite /mvp_bixk_closedb_n2 => /andP [/Nat.eqb_eq hd _].
  apply mvp_dedup_length_nodup. rewrite hd /mvp_bkeys length_map //.
Qed.

Lemma mvp_copies_T_bixk_n2_in_inv sb D (kn : kername) target md ik keys T r v : NoDup (mvp_bkeys T) ->
  nth_error (mvp_copies_T_bixk_n2 sb D target md ik keys T) r = Some v ->
  { k & { cmd & { b & { bc & [× In k (mvp_bkeys T), mvp_container D k = Some cmd, nth_error cmd.(ind_bodies) b = Some bc,
     r = mvp_base_in D (mvp_bkeys T) k + b &
     v = mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc] } } } }.
Proof.
  rewrite /mvp_copies_T_bixk_n2. move: r. generalize (mvp_bkeys T) as l.
  induction l as [|k' l IH]; intros r; cbn [map concat].
  { intros _ h. exfalso. destruct r; discriminate. }
  intros hnd h. have hnd' : NoDup l by (inversion hnd; assumption).
  have hk' : ~ In k' l by (inversion hnd; assumption).
  destruct (lt_dec r #|mvp_copies_of_bixk_n2 sb D target md ik keys T k'|) as [lt|ge].
  - rewrite nth_error_app_lt // in h. move: h lt. rewrite /mvp_copies_of_bixk_n2.
    destruct (mvp_container D k') as [cmd|] eqn:hc; [|cbn; lia].
    intros h _. rewrite nth_error_map in h. destruct (nth_error _ r) as [bc|] eqn:hb; [|discriminate].
    injection h as <-. exists k', cmd, r, bc. split; [now left|exact hc|exact hb| |reflexivity].
    cbn. now rewrite eqb_refl.
  - rewrite nth_error_app_ge in h; [lia|].
    destruct (IH _ hnd' h) as (k & cmd & b & bc & [hin hc hb er ev]).
    exists k, cmd, b, bc. split; [now right|exact hc|exact hb| |exact ev].
    cbn. destruct (eqb_spec k k') as [->|]; [contradiction|].
    rewrite mvp_copies_of_bixk_n2_length in ge er. lia.
Qed.
End InvN2.

(** The old-key check of the originals (L2e, two cap lists): every key of
    the source block is a key of the final table, at the same base, with the
    same captures, accepted by the oracle cap-sort check, over
    non-propositional bodies. *)
Section OldKeys.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}.

Definition mvp_born_oldkeyb (D : global_declarations) kn target md (T : mvp_btab) : bool :=
  forallb (fun k => match mvp_container D k with
    | Some cmd => existsb (fun k0 => k == k0) (mvp_bkeys T) &&
        (mvp_base D kn target md k =? mvp_base_in D (mvp_bkeys T) k) &&
        forallb2 mvp_binder_eqb (mvp_key_caps D kn target md k) (mvp_bcaps T k) &&
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &&
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)
    | None => true end) (mvp_keys D kn target md).

Lemma mvp_binders_eqb_eq l l' : forallb2 mvp_binder_eqb l l' -> l = l'.
Proof.
  induction l as [|x l IH] in l' |- *; destruct l' as [|y l']; cbn [forallb2]; try discriminate; [reflexivity|].
  move/andP => [h1 h2]. rewrite (mvp_binder_eqb_eq _ _ h1) (IH _ h2). reflexivity.
Qed.

Lemma mvp_born_oldkeyb_at D kn target md T k cmd : mvp_born_oldkeyb D kn target md T ->
  In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps D kn target md k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  move=> /forallb_forall h hk hc. move: (h k hk). rewrite hc.
  move=> /andP [/andP [/andP [/andP [he /Nat.eqb_eq hb] hcp] hs] hn]. split; [|exact hb| |exact hs|exact hn].
  - apply existsb_exists in he as [k0 [hin e]]. apply eqb_eq in e. by subst k0.
  - exact (mvp_binders_eqb_eq _ _ hcp).
Qed.

(** [hcps0] at the emitted copies, as a check. *)
Definition mvp_born_cps0b (md : mutual_inductive_body) (cps : list nested_body_view) : bool :=
  match md.(ind_bodies) with [] => match cps with [] => true | _ => false end | _ => true end.

Lemma mvp_born_cps0b_spec md cps : mvp_born_cps0b md cps -> md.(ind_bodies) = [] -> cps = [].
Proof. rewrite /mvp_born_cps0b => + e. rewrite e. by destruct cps. Qed.
End OldKeys.

(** The constructor and key checks added by the final body layer: the
    constructor check bundles the pi-capture list check, the lead check at
    the n2 lead, the n2 fix check of the non-born fixed fields, the index
    lead check and the [mvp_fix_leqb] check of every field; the key check
    adds the source container shape, the order check at [None] when the
    entry uses [None], the base of old keys and [mvp_copy_orderb]. *)
Section FinalChecks.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}.

Definition mvp_born_ctor_chkb sb D target md (T : mvp_btab) k cmd bc c : bool :=
  let A := List.rev c.(cstr_args) in
  let kc := mvp_bcaps T k in
  let bat := mvp_bixk_at_n2 sb D target md T k.1.1 cmd k kc A in
  let fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k kc A in
  let fxt := mvp_red_sw_b2 D target sb in
  let fxs := mvp_src_sw_b2 D target sb in
  let lic := mvp_lic_p (mvp_copy_cvy10 D) D in
  let lsc := mvp_lsc_p (mvp_copy_cvy10 D) D in
  let gs := mvp_slead target mvp_ssw k 0 A in
  let gn := mvp_born_first_n2 k bat fxt fxs 0 A in
  let g := Nat.min gs gn in
  mvp_pi_capb_n2_l mvp_cap_sort_okb_u k.1.1 cmd k kc 0
    (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) &&
  ((Nat.min gs gn =? Nat.min gs (mvp_born_first_g bat 0 A)) || mvp_born_leadb_n2 lic lsc target k.1.1 cmd k A bat fxt fxs bc c) &&
  alli (fun i d => negb (no_ind_occ k.1.1 d.(decl_type)) || isSome (fb i d.(decl_type)) ||
     mvp_fix_n2b sb D target g i (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 A &&
  mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g A)) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc) &&
  alli (fun i d => mvp_fix_leqb sb D target (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 A.

Definition mvp_born_key_chkb sb D target md (b : mvp_bshared) k cmd : bool :=
  let T := b.(bsh_T) in
  mvp_icontainer cmd && (ind_npars cmd =? #|k.2|) &&
  (mvp_container_capb_atl_n3 sb D target md T None k cmd b.(bsh_mt) (mvp_bcaps T k) ||
   mvp_order_gb (mvp_lsc_p (mvp_copy_cvy10 D) D) None D target k.1.1 k cmd) &&
  (negb (existsb (fun k0 => k == k0) b.(bsh_sh).(msh_keys)) ||
   (mvp_base_in D b.(bsh_sh).(msh_keys) k =? mvp_base_in D (mvp_bkeys T) k)) &&
  mvp_copy_orderb D k.1.1 cmd &&
  forallb (fun bc => forallb (fun c => mvp_born_ctor_chkb sb D target md T k cmd bc c) bc.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_born_keys_chkb sb D target md (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container D k with Some cmd => mvp_born_key_chkb sb D target md b k cmd | None => true end)
    (mvp_bkeys b.(bsh_T)).
End FinalChecks.

Section BodiesFinal.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Notation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).
Let b := mvp_bshare_bixk_n3 sb D kn target md.
Let T := b.(bsh_T).
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let cps := b.(bsh_cps).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hue : mvp_ue_ok (Some (Lf T)) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).

Lemma mvp_bixk_final_nodup : NoDup (mvp_bkeys T).
Proof. have [[h _ _ _ _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok. exact (mvp_bixk_nodup_n2 _ _ _ _ _ h). Qed.

(** The instance of every key of the final table is consistent. *)
Lemma mvp_bixk_final_key_consistent k cmd : In k (mvp_bkeys T) -> mvp_container D k = Some cmd ->
  consistent_instance_ext Σ cmd.(ind_universes) k.1.2.
Proof.
  intros hk hcm. have [[_ _ _ hcs _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  destruct (existsb (fun k0 => k == k0) keys) eqn:he.
  - have hin' : In k (mvp_keys D kn target md).
    { apply existsb_exists in he as [k0 [hin he]]. apply eqb_eq in he. subst k0. move: hin.
      rewrite /keys /b /mvp_bshare_bixk_n3. cbn [bsh_sh]. by rewrite mvp_share_keys. }
    exact (mvp_key_consistent Σ0 kn target md wfΣ0 onI hsrc k cmd hin' hcm).
  - have hn : ~ In k keys.
    { intros hin. have : existsb (fun k0 => k == k0) keys.
      { apply existsb_exists. exists k. split; [exact hin|exact (eqb_refl k)]. }
      by rewrite he. }
    exact (mvp_born_consb_t_consistent Σ0 kn md wfΣ0 hud fkn onI keys T k cmd hcs hk hn hcm).
Qed.

Lemma mvp_born_final_arities_check : Alli (nested_arity_check Σ target mt o (mvp_params md)) 0
  (mvp_originals D kn target md ++ cps).
Proof.
  have hnd := mvp_bixk_final_nodup.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_original_arity_check Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite /o mvp_originals_length. lia. }
    exact (mvp_born_final_arity_check Σ0 kn target md wfΣ0 onI hpa sb Lf b hue hok ik keys wfp mt o _ k cmd hin hc
      (mvp_bixk_final_key_consistent k cmd hin hc) b0 bc hb).
Qed.

Lemma mvp_born_final_target_arities_wf : wf (positivity_criterion := pcuic_positivity_criterion) (arities_env Σ target mt).1.
Proof.
  have h := mvp_born_final_arities_check. have ht := mvp_params_typed_ext Σ0 kn md onI hpa.
  rewrite /Σ /mt /o in h ht |- *. move: wfp ftg hud h ht. clear.
  destruct Σ0 as [u r rt]. cbn. intros wfΣ0' ftg' hud' h ht.
  exact (nested_arities_env_wf_of_arities u rt r target md.(ind_universes) (mvp_params md) _ _ wfΣ0' ftg' hud' ht h).
Qed.

Lemma mvp_born_final_target_arities_wf_pc : wf Σt.1.
Proof. exact (wf_production_transfer acc _ mvp_born_final_target_arities_wf). Qed.

Section Originals.
Context {wd : bool} (hord : mvp_orig_orderb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps).

Let hcps0 := mvp_born_cps0b_spec md cps hcps0b.
Let wfΣt := mvp_born_final_target_arities_wf_pc.

Lemma mvp_born_final_hkx k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
     mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
     mvp_copy_indices_wb mvp_wx (mvp_copy_cv10 D) ue D k cmd = true} *
  [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
      mvp_key_caps D kn target md k = mvp_bcaps T k,
      mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
      forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)].
Proof.
  intros hk hcm. have hx := mvp_born_oldkeyb_at D kn target md T k cmd hokk hk hcm.
  split; [|exact hx]. destruct hx as [hkb _ _ _ _].
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hkb) hcm)
    as [ue [hue' [[_ hargs _ _] [_ hix _]]]].
  exists ue. split; [destruct hue' as [->| ->]; [exact I|exact hue]|split].
  - exact (mvp_args_capb_n15_telescope ue D kn target md _ _ _ _ hargs).
  - exact (mvp_copy_indices_xb_or D _ ue k cmd hix).
Qed.

Lemma mvp_born_final_original_body_check i bo : nth_error md.(ind_bodies) i = Some bo ->
  nested_body_check Σ kn target mt o (mvp_params md) i (mvp_original_body D kn target md bo).
Proof.
  intros hb.
  have hor : nth_error (mvp_originals D kn target md) i = Some (mvp_original_body D kn target md bo).
  { rewrite /mvp_originals nth_error_map hb. reflexivity. }
  have hr : nth_error (mvp_originals D kn target md ++ cps) i = Some (mvp_original_body D kn target md bo).
  { rewrite nth_error_app_lt; [rewrite mvp_originals_length; now apply nth_error_Some_length in hb|]. exact hor. }
  have hnd : forallb (fun c => forallb is_assumption (List.rev c.(cstr_args))) bo.(ind_ctors).
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [_ h].
    apply forallb_forall. intros c hc. move: (proj1 (forallb_forall _ _) h c hc) => /andP [? _]. done. }
  have hnp : Sort.is_propositional bo.(ind_sort) = false.
  { move: (proj1 (forallb_forall _ _) hsrc bo (nth_error_In _ _ hb)) => /andP [h _].
    destruct (Sort.is_propositional _); [discriminate|reflexivity]. }
  have ob := mvp_source_body Σ0 kn md onI i bo hb.
  have har : nested_arity_check Σ target mt o (mvp_params md) i (mvp_original_body D kn target md bo)
    := mvp_original_arity_check (ft := ft) (mvp_pst := pst) (gcc := gcc) Σ0 kn target md wfp acc fkn onI hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb.
  apply (nested_mvp_body_check_of Σ kn target univs (mvp_params md) _ _ i _ hr).
  - exact (fst har).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_originals_valid sb D kn target md Lf hok) hor).
  - exact (All_nth_error _ _ _ _ _ (mvp_born_final_parameters sb D kn target md) hr).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (mvp_original_ncc_typed_bx (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
  - cbn [mvp_original_body nbv_constructors nbv_sort nbv_elimination].
    apply (mvp_check_ind_sorts_gen Σ Σ _ _ _ _ _ _ _ _ _ hnp hnp (ind_sorts ob)).
    have hsm : Forall (Forall (fun a => constructor_arg_smaller (PCUICLookup.global_ext_constraints Σ) a bo.(ind_sort)))
      (ind_cunivs ob).
    { destruct (ind_sorts ob) as [_ [hs]]. move: hs hnp. destruct (ind_sort bo); try discriminate. intros hs _. exact hs. }
    rewrite (on_ind_body_cunivs _ _ _ _ _ ob hnd) in hsm.
    move: hsm hnp. destruct (ind_sort bo) as [| |l]; try discriminate. intros hsm _.
    rewrite map_map. apply Forall_map. apply Forall_forall. intros c hc.
    apply (mvp_original_universes_smaller _ D kn target md bo c l hcaps (nth_error_In _ _ hb) hc).
    exact (proj1 (Forall_forall _ _) hsm _ (in_map (fun c => map decl_sort (cstr_args c)) _ _ hc)).
  - exact (snd har).
  - apply forall_nth_error_All. intros j c hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bo.(ind_ctors) j) as [c'|] eqn:hc; [|discriminate]. injection hj as <-.
    have hpl : #|mvp_params md| = #|md.(ind_params)| by rewrite /mvp_params List.length_rev length_map.
    rewrite (mvp_original_body_indices Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb_asmb _ _ _ _ hidx) i bo hb) (mvp_params_context md hpa) hpl.
    exact (mvp_original_ncc_indices_bx (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
      (hup := hup) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) wfΣ0 hud fkn ftg ne onI hsrc hblk hpa hidx hcps0
      wfΣt hord hsorts hccl mvp_born_final_hkx hcaps hdeps i bo j c' hb hc).
Qed.
End Originals.

Section Copies.
Context {hpxs : mvp_px_sound hxf} (hcps0b : mvp_born_cps0b md cps)
  (hkeys : mvp_born_keys_chkb sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).

Let hcps0 := mvp_born_cps0b_spec md cps hcps0b.
Let wfΣt := mvp_born_final_target_arities_wf_pc.
Local Notation lic10 := (mvp_lic_p (mvp_copy_cvy10 D) D).
Local Notation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

Lemma mvp_born_final_copy_ctor k cmd b0 bc j c (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  let c' := mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) c in
  nested_constructor_typed Σt target (abstract_ind_instance mt) o
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md)) c'.2 ×
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target (abstract_ind_instance mt) o c'.2))
     (skipn #|mvp_params md| (nested_constructor_result c'.2))
     (List.rev (lift_context #|nested_constructor_fields target (abstract_ind_instance mt) o c'.2| 0
       (nested_body_indices (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)))).
Proof.
  cbv zeta.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rewrite hcm in hkc.
  move: hkc => /andP [/andP [/andP [/andP [/andP [hic /Nat.eqb_eq hnp] hord0] hbase0] _] hctors].
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := mvp_bixk_final_key_consistent k cmd hk hcm.
  have [_ _ hrok hs2k _] := mvp_born_okb_final_key sb D kn target md Lf b k cmd hok hk hcm.
  have [[_ _ hctorsb _ _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hk) hcm)
    as [ua [hua [[_ hargs hrec hrs] [hlx hix hbk]]]].
  have emt : b.(bsh_mt) = mt := mvp_bshare_bixk_n3_mt orc sb D kn target md.
  cbn [fst snd] in hargs, hrec, hrs, hlx, hix, hbk. rewrite emt in hargs hbk.
  have hueA : mvp_ue_ok ua (global_ext_levels Σ) by destruct hua as [->| ->]; [exact I|exact hue].
  have hro : mvp_order_gb lsc10 ua D target k.1.1 k cmd.
  { destruct hua as [->| ->].
    - move: hrok hord0. cbv zeta. case: mvp_container_capb_atl_n3 => /= h1 h2; [exact h1|exact h2].
    - move: hrok. cbv zeta. apply mvp_order_gb_shape. by case: mvp_container_capb_atl_n3. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc1 c1 hb1 hc1.
    move: (proj1 hico). rewrite /mvp_icontainer => /andP [_ /forallb_forall /(_ bc1 hb1)] /andP [_ /forallb_forall /(_ c1 hc1) h].
    exact h. }
  move: (hctors) => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI).
  rewrite /mvp_born_ctor_chkb. cbv zeta.
  move=> /andP [/andP [/andP [/andP [hpi hld] hn2] hlr] _].
  have hlg := mvp_born_leadb_at_n2 lic10 lsc10 target k.1.1 cmd k _ _ _ _ bc c
    (proj1 (mvp_born_ctorsb_n3x2_at sb lic10 lsc10 D target md (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) (mvp_lsc_le_p _ _)
      keys T k cmd bc c hctorsb hk hcm hbI hcI)) hld.
  set (vc := mvp_born_tyck_vc D md b k).
  have hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v.
  { intros u v. rewrite /vc /mvp_born_tyck_vc. case: existsb.
    - exact (mvp_view_c_sh_target Σ0 kn target md _ _ T u v).
    - exact (mvp_view_ccK_target _ _ _ _ _ u v). }
  have hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md mvp_cap_sort_okb_u (mvp_red_sw_b2 D target sb) (mvp_bcaps T k)
       (mvp_base_in D (mvp_bkeys T) k) vc (mvp_born_fb_n3 sb D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)))
       k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F.
  { intros F. rewrite /vc /mvp_born_tyck_vc. destruct (existsb _ (msh_keys (bsh_sh b))) eqn:he.
    - move: hbase0. rewrite he /= => /Nat.eqb_eq hbase.
      exact (mvp_fields_bixk_n2_gbft_old_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hbase hpi).
    - exact (mvp_fields_bixk_n2_gbft_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hpi). }
  have hL : LevelSet.Subset (mvp_tab_levels_e D md md T) (global_ext_levels Σt).
  { exact (mvp_tab_levels_e_ue_ok Σ0 kn kn md md wfΣ0 hud fkn onI hud fkn onI T _ Σt.1 eq_refl). }
  have eo : #|msh_origs (bsh_sh b)| = o.
  { rewrite /b /mvp_bshare_bixk_n3. cbn [bsh_sh]. by rewrite mvp_share_origs. }
  have hty := mvp_born_tyck_allb_at sb D target md _ b k cmd bc c htyall hk hcm hbI hcI.
  cbv zeta in hty. rewrite emt eo in hty.
  pose proof (born_ctor_typed_n15_x (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
    (hup := hup) (hpxs := hpxs) (cvx := mvp_copy_cv10 D) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := lic10) (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D))
    (lsc := lsc10) (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0)) (hlsc_of := mvp_lsc_le_p _ _)
    wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 wfΣt
    (cv := mvp_copy_dv10 Σt.1.(declarations)) (mvp_copy_dv10_sound (pst := pst) (gcc := gcc) (hup := hup) Σt.1 wfΣt Σt.2)
    ua hueA k cmd hico hcm hcons ua (or_intror eq_refl) hargs hk vc hvc hrs hro
    (mvp_lead_xb_inv D _ (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) _ _ hlx)
    (mvp_copy_indices_xb_or D _ ua k cmd hix) hs2k hassum hrec hbk b0 bc j c hb hj hF hlg hn2
    (fun Ξ1 d Ξ2 v eA hfb => mvp_born_tyck_c_spec Σ0 kn target md cps k cmd _ _ _ _ _ _ _ _ _ hL _ _ hty Ξ1 d Ξ2 v eA hfb)) as hct.
  split; [exact hct|].
  exact (born_ctor_idx_n15_l (pst := pst) (gcc := gcc) sb Σ0 kn target md ik keys T
    (hup := hup) (hpxs := hpxs) (cvx := mvp_copy_cv10 D) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := lic10) (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (lsc := lsc10)
    wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 wfΣt
    ua hueA k cmd hico hcm hcons ua (or_intror eq_refl) hargs vc hvc
    (mvp_copy_indices_xb_or D _ ua k cmd hix) hassum b0 bc j c hb hj hF hlr hct).
Qed.
End Copies.

Section All.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps)
  (hkeys : mvp_born_keys_chkb sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).

Lemma mvp_born_final_copy_body k cmd b0 bc (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) :
  nested_body_check Σ kn target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rewrite hcm in hkc.
  move: hkc => /andP [/andP [/andP [/andP [/andP [hic /Nat.eqb_eq hnp] _] _] hcor] hctors].
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := mvp_bixk_final_key_consistent k cmd hk hcm.
  have hcc := mvp_born_final_copy_ctor (hpxs := hpxs) hcps0b hkeys htyall k cmd b0 bc _ _ hk hcm hb.
  apply (mvp_born_final_copy_body_check (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfΣ0 wfp onI hpa sb Lf hue hok
    k cmd b0 bc hk hcm hico hcons hb hcor).
  - intros c hc i d hd.
    move: (hctors) => /forallb_forall /(_ bc (nth_error_In _ _ hb)) /forallb_forall /(_ c hc).
    rewrite /mvp_born_ctor_chkb. cbv zeta. move=> /andP [_ hfl].
    have h := alli_nth_spec _ _ _ _ _ hfl hd. rewrite Nat.add_0_l in h. exact h.
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (fst (hcc j c hc)).
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rewrite nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (snd (hcc j c hc)).
Qed.

(** T4: every body of the final born block passes [nested_body_check]. *)
Theorem mvp_born_final_bodies_of : mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  rewrite /mvp_born_final_bodies. fold b cps.
  have hnd := mvp_bixk_final_nodup.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rewrite nth_error_app_lt // in hr. rewrite /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_final_original_body_check hord hsorts hccl hcaps hdeps hokk hcps0b r bo hb).
  - rewrite nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rewrite -er. move: ge. rewrite /o mvp_originals_length. lia. }
    exact (mvp_born_final_copy_body k cmd b0 bc hin hc hb).
Qed.
End All.

End BodiesFinal.
