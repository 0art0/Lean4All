(** * Run 128: the body checks of the final born block from weaker key checks.

    [mvp_born_keys_chkb2] is [mvp_born_keys_chkb] (NestedMvpBornBodiesFinal.v)
    without the [mvp_copy_orderb] conjunct (the body sorts only need the
    pi-domain fact, which the key order [mvp_order_gb] already gives), with
    [mvp_fix_leqb2] instead of [mvp_fix_leqb] in the constructor check, and
    with the container-shape conjunct [mvp_icontainer] moved to the separate
    check [mvp_born_keys_icontb].  Old implies new
    ([mvp_born_keys_chkb2_of]).  [mvp_born_final_bodies_of_u2] is
    [mvp_born_final_bodies_of] from the new checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import NestedMvpIContainer.
Import MetaRocq.SetModel.Nested.NestedMvpIContainer.NestedMvpIContainerNpr.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornGxS NestedMvpBornL11
  NestedMvpBornFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornCtorAsm NestedMvpBornBodiesFinal NestedMvpBornFieldCkC NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpBornN2Bridge NestedMvpBornLeadGx2 NestedMvpBornLx NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor NestedMvpBornBodyFinalU2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornArityFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFinal.NestedMvpBornValidN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornBodyFinal MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpBornTyckAll MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodiesFinal.NestedMvpEnvLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN2Bridge.NestedMvpFixLeq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBodyFinalU2.NestedMvpFixLeq2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section FinalChecksU2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}.

Definition mvp_born_ctor_chkb2 sb D target md (T : mvp_btab) k cmd bc c : bool :=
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
  alli (fun i d => mvp_fix_leqb2 sb D target (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 A.

Definition mvp_born_key_chkb2 sb D target md (b : mvp_bshared) k cmd : bool :=
  let T := b.(bsh_T) in
  (ind_npars cmd =? #|k.2|) &&
  (mvp_container_capb_atl_n3 sb D target md T None k cmd b.(bsh_mt) (mvp_bcaps T k) ||
   mvp_order_gb (mvp_lsc_p (mvp_copy_cvy10 D) D) None D target k.1.1 k cmd) &&
  (negb (existsb (fun k0 => k == k0) b.(bsh_sh).(msh_keys)) ||
   (mvp_base_in D b.(bsh_sh).(msh_keys) k =? mvp_base_in D (mvp_bkeys T) k)) &&
  forallb (fun bc => forallb (fun c => mvp_born_ctor_chkb2 sb D target md T k cmd bc c) bc.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_born_keys_chkb2 sb D target md (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container D k with Some cmd => mvp_born_key_chkb2 sb D target md b k cmd | None => true end)
    (mvp_bkeys b.(bsh_T)).

(** The container-shape conjunct of the key check, kept apart (it is the
    part that fails on the non-uniform-parameter keys). *)
Definition mvp_born_keys_icontb (D : global_declarations) (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container D k with Some cmd => mvp_icontainer (mvp_npr_full cmd) | None => true end)
    (mvp_bkeys b.(bsh_T)).

Lemma mvp_alli_impl (p q : nat -> context_decl -> bool) : forall l n, (forall i d, p i d -> q i d) -> alli p n l -> alli q n l.
Proof.
  induction l as [|d l IH]; intros n h; cbn; [done|]. move=> /andP [h1 h2]. rw (h _ _ h1). exact (IH _ h h2).
Qed.

Lemma mvp_born_ctor_chkb2_of sb D target md T k cmd bc c :
  mvp_born_ctor_chkb sb D target md T k cmd bc c -> mvp_born_ctor_chkb2 sb D target md T k cmd bc c.
Proof.
  rw /mvp_born_ctor_chkb /mvp_born_ctor_chkb2. cbv zeta. move=> /andP [-> h]. rw andTb.
  exact (mvp_alli_impl _ _ _ _ (fun i d => mvp_fix_leqb2_of sb D target _ _) h).
Qed.

Lemma mvp_born_key_chkb2_of sb D target md b k cmd :
  mvp_born_key_chkb sb D target md b k cmd -> mvp_icontainer cmd && mvp_born_key_chkb2 sb D target md b k cmd.
Proof.
  rw /mvp_born_key_chkb /mvp_born_key_chkb2. cbv zeta.
  move=> /andP [/andP [/andP [/andP [/andP [-> ->] ->] ->] _] h] /=.
  apply forallb_forall. intros bc hbc. apply forallb_forall. intros c hc.
  apply mvp_born_ctor_chkb2_of. exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) h bc hbc) c hc).
Qed.

(** Old implies new: the new key checks follow from [mvp_born_keys_chkb]. *)
Lemma mvp_born_keys_chkb2_of sb D target md b :
  mvp_born_keys_chkb sb D target md b -> mvp_born_keys_icontb D b && mvp_born_keys_chkb2 sb D target md b.
Proof.
  rw /mvp_born_keys_chkb /mvp_born_keys_icontb /mvp_born_keys_chkb2 => h.
  apply/andP; split; apply forallb_forall; intros k hk; have := proj1 (forallb_forall _ _) h k hk;
    destruct (mvp_container D k) as [cmd|]; try done; move=> /mvp_born_key_chkb2_of /andP [h1 h2]; first [exact (mvp_icontainer_npr_full _ h1)|exact h2].
Qed.
End FinalChecksU2.

Section BodiesFinalU2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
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

Let kcons := mvp_bixk_final_key_consistent (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf wfp acc hud fkn onI hsrc hok.

Section CopiesU2.
Context {hpxs : mvp_px_sound hxf} (hcps0b : mvp_born_cps0b md cps)
  (hicb : mvp_born_keys_icontb D b) (hkeys : mvp_born_keys_chkb2 sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).

Let hcps0 := mvp_born_cps0b_spec md cps hcps0b.
Let wfΣt := mvp_born_final_target_arities_wf_pc (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc hud fkn ftg onI hsrc hpa hidx hue hok.
Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 D) D).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

Lemma mvp_born_final_copy_ctor_u2 k cmd b0 bc j c (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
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
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rw hcm in hkc.
  move: hkc => /andP [/andP [/andP [/Nat.eqb_eq hnp hord0] hbase0] hctors].
  have hic : mvp_icontainer (mvp_npr_full cmd) by (have := proj1 (forallb_forall _ _) hicb k hk; rw hcm).
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := kcons k cmd hk hcm.
  have [_ _ hrok hs2k _] := mvp_born_okb_final_key sb D kn target md Lf b k cmd hok hk hcm.
  have [[_ _ hctorsb _ _] _] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hk) hcm)
    as [ua [hua [[_ hargs hrec hrs] [hlx hix hbk]]]].
  have emt : b.(bsh_mt) = mt := mvp_bshare_bixk_n3_mt orc sb D kn target md.
  cbn [fst snd] in hargs, hrec, hrs, hlx, hix, hbk. rw emt in hargs hbk.
  have hueA : mvp_ue_ok ua (global_ext_levels Σ) by destruct hua as [->| ->]; [exact I|exact hue].
  have hro : mvp_order_gb lsc10 ua D target k.1.1 k cmd.
  { destruct hua as [->| ->].
    - move: hrok hord0. cbv zeta. case: mvp_container_capb_atl_n3 => /= h1 h2; [exact h1|exact h2].
    - move: hrok. cbv zeta. apply mvp_order_gb_shape. by case: mvp_container_capb_atl_n3. }
  have hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  { intros bc1 c1 hb1 hc1.
    move: (proj1 hico). rw /mvp_icontainer => /andP [_ /forallb_forall /(_ bc1 hb1)] /andP [_ /forallb_forall /(_ c1 hc1) h].
    exact h. }
  move: (hctors) => /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI).
  rw /mvp_born_ctor_chkb2. cbv zeta.
  move=> /andP [/andP [/andP [/andP [hpi hld] hn2] hlr] _].
  have hlg := mvp_born_leadb_at_n2 lic10 lsc10 target k.1.1 cmd k _ _ _ _ bc c
    (proj1 (mvp_born_ctorsb_n3x2_at sb lic10 lsc10 D target md (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) (mvp_lsc_le_p _ _)
      keys T k cmd bc c hctorsb hk hcm hbI hcI)) hld.
  set (vc := mvp_born_tyck_vc D md b k).
  have hvc : forall u v, nested_field_target target u o (vc v) = nested_field_target target u o v.
  { intros u v. rw /vc /mvp_born_tyck_vc. case: existsb.
    - exact (mvp_view_c_sh_target Σ0 kn target md _ _ T u v).
    - exact (mvp_view_ccK_target _ _ _ _ _ u v). }
  have hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md mvp_cap_sort_okb_u (mvp_red_sw_b2 D target sb) (mvp_bcaps T k)
       (mvp_base_in D (mvp_bkeys T) k) vc (mvp_born_fb_n3 sb D target md T k.1.1 cmd k (mvp_bcaps T k) (List.rev c.(cstr_args)))
       k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (mvp_bcaps T k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F.
  { intros F. rw /vc /mvp_born_tyck_vc. destruct (existsb _ (msh_keys (bsh_sh b))) eqn:he.
    - move: hbase0. rw he /= => /Nat.eqb_eq hbase.
      exact (mvp_fields_bixk_n2_gbft_old_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hbase hpi).
    - exact (mvp_fields_bixk_n2_gbft_l sb D target md ik keys T _ _ _ _ _ _ _ _ F he hpi). }
  have hL : LevelSet.Subset (mvp_tab_levels_e D md md T) (global_ext_levels Σt).
  { exact (mvp_tab_levels_e_ue_ok Σ0 kn kn md md wfΣ0 hud fkn onI hud fkn onI T _ Σt.1 eq_refl). }
  have eo : #|msh_origs (bsh_sh b)| = o.
  { rw /b /mvp_bshare_bixk_n3. cbn [bsh_sh]. by rw mvp_share_origs. }
  have hty := mvp_born_tyck_allb_at sb D target md _ b k cmd bc c htyall hk hcm hbI hcI.
  cbv zeta in hty. rw emt eo in hty.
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
End CopiesU2.

Section AllU2.
Context {hpxs : mvp_px_sound hxf} {wd : bool} (hord : mvp_orig_orderb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md)
  (hokk : mvp_born_oldkeyb D kn target md T) (hcps0b : mvp_born_cps0b md cps)
  (hicb : mvp_born_keys_icontb D b) (hkeys : mvp_born_keys_chkb2 sb D target md b)
  (htyall : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md T) b).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 D) D).

Lemma mvp_born_final_copy_body_u2 k cmd b0 bc (hk : In k (mvp_bkeys T)) (hcm : mvp_container D k = Some cmd)
  (hb : nth_error cmd.(ind_bodies) b0 = Some bc) :
  nested_body_check Σ kn target mt o (mvp_params md) (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  have hkc := proj1 (forallb_forall _ _) hkeys k hk. rw hcm in hkc.
  move: hkc => /andP [/andP [/andP [/Nat.eqb_eq hnp hord0] _] hctors].
  have hic : mvp_icontainer (mvp_npr_full cmd) by (have := proj1 (forallb_forall _ _) hicb k hk; rw hcm).
  have hico : mvp_ico cmd k := conj hic hnp.
  have hcons := kcons k cmd hk hcm.
  have [_ _ hrok _ _] := mvp_born_okb_final_key sb D kn target md Lf b k cmd hok hk hcm.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps T k) cmd hok (mvp_bcaps_in T k hk) hcm)
    as [ua [hua _]].
  have hro : mvp_order_gb lsc10 ua D target k.1.1 k cmd.
  { destruct hua as [->| ->].
    - move: hrok hord0. cbv zeta. case: mvp_container_capb_atl_n3 => /= h1 h2; [exact h1|exact h2].
    - move: hrok. cbv zeta. apply mvp_order_gb_shape. by case: mvp_container_capb_atl_n3. }
  have hcc := mvp_born_final_copy_ctor_u2 (hpxs := hpxs) hcps0b hicb hkeys htyall k cmd b0 bc _ _ hk hcm hb.
  apply (mvp_born_final_copy_body_check_u2 (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfΣ0 wfp onI hpa sb Lf hue hok
    k cmd b0 bc hk hcm hico hcons hb (mvp_copy_pi_prop_of_order_gb _ _ _ _ _ _ _ hro)).
  - intros c hc i d hd.
    move: (hctors) => /forallb_forall /(_ bc (nth_error_In _ _ hb)) /forallb_forall /(_ c hc).
    rw /mvp_born_ctor_chkb2. cbv zeta. move=> /andP [_ hfl].
    have h := alli_nth_spec _ _ _ _ _ hfl hd. rw Nat.add_0_l in h. exact h.
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (fst (hcc j c hc)).
  - apply forall_nth_error_All. intros j c' hj. cbn in hj. rw nth_error_map in hj.
    destruct (nth_error bc.(ind_ctors) j) as [c|] eqn:hc; [|discriminate]. injection hj as <-.
    exact (snd (hcc j c hc)).
Qed.

(** T4 from the weaker key checks: every body of the final born block
    passes [nested_body_check]. *)
Theorem mvp_born_final_bodies_of_u2 : mvp_born_final_bodies orc sb Σ0 kn target md.
Proof.
  rw /mvp_born_final_bodies. fold b cps.
  have hnd := mvp_bixk_final_nodup Σ0 kn target md sb Lf hok.
  apply forall_nth_error_Alli. intros r view hr. cbn [Nat.add].
  destruct (lt_dec r o) as [lt|ge].
  - rw nth_error_app_lt // in hr. rw /mvp_originals nth_error_map in hr.
    destruct (nth_error md.(ind_bodies) r) as [bo|] eqn:hb; [|discriminate]. injection hr as <-.
    exact (mvp_born_final_original_body_check (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf (hup := hup) wfp acc
      hud fkn ftg ne onI hsrc hblk hpa hidx hue hok hord hsorts hccl hcaps hdeps hokk hcps0b r bo hb).
  - rw nth_error_app_ge in hr; [lia|].
    destruct (mvp_copies_T_bixk_n2_in_inv sb D kn target md ik keys T _ _ hnd hr) as (k & cmd & b0 & bc & [hin hc hb er ev]).
    subst view.
    have -> : r = #|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0).
    { rw -er. move: ge. rw /o mvp_originals_length. lia. }
    exact (mvp_born_final_copy_body_u2 k cmd b0 bc hin hc hb).
Qed.
End AllU2.

End BodiesFinalU2.
