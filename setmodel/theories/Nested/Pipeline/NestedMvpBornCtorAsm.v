(** * Run 127 (task 3): the n15 constructor theorems from the checks

    [born_ctor_typed_n15_x]: the typing of an emitted copy constructor
    from the entry/key checks of the acceptance ([hrec], [hbk], [hro],
    [hlead], [hcix], [hs2k], [hrs]) plus per-constructor decidable checks:
    the lead check at the n2 lead ([mvp_born_leadb_at], obtained from the
    acceptance's [mvp_born_leadb_gx2] or from [mvp_born_leadb_n2]), the
    fixed-field check [mvp_fix_n2b] on the non-born fixed fields, the field
    equation [hF] at the constructor's own fields and the born field checks
    [hty].  The lead is [min slead first_n2], as in [born_ctor_idx_n15]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedMutualChecking NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer NestedMvpConv
  NestedMvpLateG NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT
  NestedMvpCtorTyping NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpBornCtorN2 NestedMvpBornN2Bridge
  NestedMvpBornFieldCk NestedMvpILead NestedMvpCvLead NestedMvpBornOld
  NestedMvpArgSOpenD15 NestedMvpBornCtorN15 NestedMvpBornLeadGx2 NestedMvpBornL12 NestedMvpXOracleS NestedMvpBornFields NestedMvpBetaX
  NestedMvpBornChecks NestedMvpBornCtor.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN2.NestedMvpBornLeadN2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtorN15.NestedMvpUeMono.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.NestedMvpXOracleSTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Local Abbreviation bres := (option (mvp_btab * inductive * mvp_key * list term)).

Section LeadAt.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
Context (target : kername) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (Tc : context).
Context (bat : nat -> term -> bres).

(** The lead part of [mvp_born_leadb_gx2] at an arbitrary lead [gl]. *)
Definition mvp_born_leadb_at (gl : nat) (bc : one_inductive_body) (c : constructor_body) : bool :=
  let g := mvp_slead target mvp_ssw k 0 Tc in
  let g1 := Nat.min (mvp_slead target true k 0 Tc) gl in
  if g <=? gl then true else
   (mvp_cmd_index_freeb cmd || mvp_lead_ctorb_at_g lic C cmd gl bc c) &&
   alli (fun i d => (i <=? gl) || negb (no_ind_occ C d.(decl_type)) || mvp_born_betaf target k i d ||
      isSome (bat i d.(decl_type)) ||
      mvp_late_fieldb_g lsc cmd i d || mvp_late_field1b_g lsc cmd (List.rev (firstn g1 Tc)) g1 i d) 0 Tc.

Lemma mvp_born_leadb_at_gx2 bc c :
  mvp_born_leadb_gx2 lic lsc target C cmd k Tc bat bc c = mvp_born_leadb_at (mvp_born_first_g bat 0 Tc) bc c.
Proof. reflexivity. Qed.

Lemma mvp_born_leadb_at_gy gl bc c : mvp_born_leadb_gy lic lsc target C cmd k Tc bat gl bc c -> mvp_born_leadb_at gl bc c.
Proof. rw /mvp_born_leadb_gy /mvp_born_leadb_at. cbv zeta. by move/andP => [_ h]. Qed.

(** The lead check at the n2 lead: the acceptance's check at the born lead
    when both leads cut the same prefix, or the n2 lead check. *)
Lemma mvp_born_leadb_at_n2 (fxt : term -> term) (fxs : term -> sort -> sort) bc c :
  mvp_born_leadb_gx2 lic lsc target C cmd k Tc bat bc c ->
  (Nat.min (mvp_slead target mvp_ssw k 0 Tc) (mvp_born_first_n2 k bat fxt fxs 0 Tc) =?
   Nat.min (mvp_slead target mvp_ssw k 0 Tc) (mvp_born_first_g bat 0 Tc)) ||
  mvp_born_leadb_n2 lic lsc target C cmd k Tc bat fxt fxs bc c ->
  mvp_born_leadb_at (mvp_born_first_n2 k bat fxt fxs 0 Tc) bc c.
Proof.
  rw mvp_born_leadb_at_gx2. move=> hx /orP [/Nat.eqb_spec e|h]; [|exact (mvp_born_leadb_at_gy _ _ _ h)].
  rw /mvp_born_leadb_at. cbv zeta.
  destruct (Nat.leb_spec (mvp_slead target mvp_ssw k 0 Tc) (mvp_born_first_n2 k bat fxt fxs 0 Tc)) as [|hlt]; [done|].
  have eg : mvp_born_first_g bat 0 Tc = mvp_born_first_n2 k bat fxt fxs 0 Tc by lia.
  move: hx. rw /mvp_born_leadb_at. cbv zeta. rw eg (proj2 (Nat.leb_gt _ _) hlt). exact.
Qed.
End LeadAt.

Section BornCtorAsm.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (sb : bool) (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_asmb orc hxf md)
  (hcps0 : md.(ind_bodies) = [] -> cps = []).

Local Abbreviation kcT k := (mvp_bcaps T k).
Local Abbreviation cso := mvp_cap_sort_okb_u.
Local Abbreviation fxt := (mvp_red_sw_b2 D target sb).
Local Abbreviation fxs := (mvp_src_sw_b2 D target sb).

Theorem born_ctor_typed_n15_gl (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb_l lsc target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F)
  (g : nat) (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (fb #|Ξ1| d.(decl_type) = None) × (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hglead : g < mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)) ->
    (forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic k.1.1 cmd (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args)))) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hrf : forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> no_ind_occ k.1.1 d.(decl_type) = false ->
     fb q d.(decl_type) = None ->
     mvp_classify k.1.1 (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) <> mk_fixed)
  (hbg : copy_born_lead (List.rev c.(cstr_args)) fb g)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1)
  (hfix0 : copy_fix_ok Σ0 kn target md cps k (kcT k) (fxt:=mvp_beta_or_b target mvp_ssw) (fxs:=mvp_fix_sort_beta target)
     (List.rev c.(cstr_args)) g L G fb)
  (hn2 : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) = true ->
     fb #|Ξ1| d.(decl_type) = None ->
     mvp_fix_n2b sb D target g #|Ξ1| (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2])
  (hty : forall Ξ1 d Ξ2 v, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  rw /mvp_copy_constructor_bixk_n2 /=.
  rw hF.
  rw mvp_cap_sort_u_t.
  exact (copy_ncc_typed_genlx_f_ag Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue
    k cmd hcm hcons (kcT k) mt (mvp_cap_tel_wb_below ue ua D mvp_wx (kcT k) hua (mvp_args_capb_n15_telescope ua D kn target md mt (kcT k) k cmd hargs))
    (mvp_agbx (copy_subslet_tgt_n15 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ua (mvp_ue_ok_below ue ua _ hua hue)
       k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, eq_refl)) hargs)) (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc
    hvc
    (fun b0 bc hb => mvp_block_T_bixk_n2_body sb D kn target md ik keys univs T k cmd b0 bc hk hcm hb)
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj g fb (fun _ => True) L G hLlen hGL
    hgs hglead hrf hbg hGb
    (copy_fix_ok_n2 Σ0 kn target md cps ftg k (kcT k) sb wfΣt _ g L G fb hfix0 hn2)
    _ (mvp_copy_ctxf_step Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs fb)
    eq_refl
    (copy_born_ok_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs (lookup_env Σt.1) cv wfΣt (fun _ => eq_refl) hcv
       _ fb (fun _ => True) hty)).
Qed.

(** The typing of an emitted copy constructor from the checks. *)
Theorem born_ctor_typed_n15_x (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hs2k : mvp_s2_key_okb_l lsc target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  (hrec : mvp_rec_ctors_okb_n3 sb D target md T k (kcT k) cmd)
  (hbk : mvp_beta_key_okb_n3b sb D target md lic lsc (mvp_xoko_x D) T ue k cmd mt (kcT k))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (bat := mvp_bixk_at_n2 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (gn := mvp_born_first_n2 k bat fxt fxs 0 (List.rev c.(cstr_args)))
  (g := Nat.min (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) gn)
  (hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F)
  (hlg : mvp_born_leadb_at lic lsc target k.1.1 cmd k (List.rev c.(cstr_args)) bat gn bc c)
  (hn2 : alli (fun i d => negb (no_ind_occ k.1.1 d.(decl_type)) || isSome (fb i d.(decl_type)) ||
     mvp_fix_n2b sb D target g i (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2]) 0 (List.rev c.(cstr_args)))
  (hty : forall Ξ1 d Ξ2 v, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 -> fb #|Ξ1| d.(decl_type) = Some v ->
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  move: hbk. rw /mvp_beta_key_okb_n3b => /mvp_beta_key_okb_gbx_hbc [hbfree0 hbc0].
  have hbc := hbc0 bc c hbI hcI. clear hbc0.
  set (A := List.rev c.(cstr_args)) in *.
  set (gs := mvp_slead target mvp_ssw k 0 A) in *.
  have hfbN : forall q t, fb q t = None <-> bat q t = None.
  { intros q t. rw /fb /bat /mvp_born_fb_n3. destruct mvp_bixk_at_n2 as [[[[? ?] ?] ?]|]; split; intros h; try discriminate; reflexivity. }
  have hne : cmd.(ind_bodies) <> [] by intros e; rw e nth_error_nil in hb; discriminate.
  (* the lead facts at [g] *)
  have hgn : g < gs -> g = gn /\ gn < gs by rw /g; lia.
  move: hlg. rw /mvp_born_leadb_at. cbv zeta. rw -/gs. move=> hlg.
  have hglead : g < gs ->
    (forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 ->
      mvp_lead_fieldb_g lic k.1.1 cmd (cmd.(ind_params) ,,, List.rev (firstn g A)) g #|Ξ1| d.(decl_type)) ×
    mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g A)) (#|A| - g) c.(cstr_indices) (mvp_index_tele g bc).
  { intros hlt. destruct (hgn hlt) as [eg hlt']. rw eg.
    rw (proj2 (Nat.leb_gt _ _) hlt') in hlg. move/andP: hlg => [hfr _].
    move/orP: hfr => [hfr|hbl].
    + have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
      { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
      have hfree : mvp_index_free cmd.
      { apply mvp_index_free_of. apply forallb_forall => cb hcb. by rw (hind cb hcb). }
      have hci : c.(cstr_indices) = [].
      { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
      split; [intros; apply mvp_lead_fieldb_g_free; [intros; apply (mvp_lic_le_nil D lic hlic_of)|exact hfree|exact hind]|].
      rw hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
    + have [h1 h2] := mvp_lead_ctorb_at_g_spec _ k.1.1 cmd gn bc c hbl. split; [exact h1|exact h2]. }
  have hglate : g < gs -> forall Ξ1 d Ξ2, A = Ξ1 ++ d :: Ξ2 -> no_ind_occ k.1.1 d.(decl_type) ->
     fb #|Ξ1| d.(decl_type) = None -> mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = None ->
     g < #|Ξ1| ->
     mvp_late_fieldb_g lsc cmd #|Ξ1| d ||
     mvp_late_field1b_g lsc cmd (List.rev (firstn (Nat.min (mvp_slead target true k 0 A) g) A))
       (Nat.min (mvp_slead target true k 0 A) g) #|Ξ1| d.
  { intros hlt Ξ1 d Ξ2 eA hno hfb hnb hgt. destruct (hgn hlt) as [eg hlt']. rw eg in hgt |- *.
    rw (proj2 (Nat.leb_gt _ _) hlt') in hlg. move/andP: hlg => [_ hl2].
    have hn : nth_error A #|Ξ1| = Some d by move: (eA); rw /A => ->; rw nth_error_app2 // Nat.sub_diag.
    have := alli_nth_spec _ _ _ _ _ hl2 hn. rw Nat.add_0_l. cbv beta.
    rw (proj2 (Nat.leb_gt _ _) hgt) hno /mvp_born_betaf hnb (proj1 (hfbN _ _) hfb) /=. exact. }
  refine (born_ctor_typed_n15_gl wfΣt hcv ue hue k cmd hico hcm hcons ua hua hargs hk vc hvc hrs hro hlead hcix hbfree0 hs2k hassum
    b0 bc j c hb hj hF g (fun Ξ1 => mvp_beta_fdl_b target k fb 0 Ξ1 []) (fun _ => True) _ _ (Nat.le_min_l _ _) hglead _ _
    (fun _ _ _ _ _ _ => I) _ _ hty).
  - intros Ξ1. exact (@mvp_beta_fdl_b_len0 orc hxf Σ0 kn target md ue k cmd (kcT k) mt 0 _ Ξ1).
  - apply mvp_beta_fdl_b_gl.
  - (* the recursive fields that are not born *)
    intros q d hn hno hfb hfx.
    have hr1 := proj1 (mvp_ctors_allb_spec cmd _) hrec bc c hbI hcI. cbn beta in hr1.
    have := mvp_rec_fields_okb_g_nth _ _ _ 0 A q d hr1 hn.
    rw Nat.add_0_l /mvp_rec_field_oldb hno /=.
    destruct mvp_classify; try (by case: hfx); move=> /(_ eq_refl).
    move: hfb => /hfbN. rw /bat. by move=> ->.
  - (* the born fields are after the lead *)
    intros Ξ1 d Ξ2 v eA hv.
    have hn : nth_error A #|Ξ1| = Some d by move: (eA); rw /A => ->; rw nth_error_app2 // Nat.sub_diag.
    destruct (Nat.lt_ge_cases #|Ξ1| g) as [hlt|hge]; [|exact hge].
    have [hn0 _] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ _ d hn (Nat.lt_le_trans _ _ _ hlt (Nat.le_min_r _ _)).
    rw Nat.add_0_l in hn0. move: hv. rw /fb /mvp_born_fb_n3. rw -/A. rw /bat in hn0. by rw hn0.
  - (* the β fixed fields: [copy_fix_ok_beta_ag] at the lead [g] *)
    destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (Alli_nth_error _ _ _ _ _ _
      (onInductives (copy_onI (pst := pst) (gcc := gcc) Σ0 wfΣ0 k cmd hcm)) hb))) as [cu [_ oc]].
    have hcargs := on_cargs oc.
    have hbody : forall d, In d A -> d.(decl_body) = None.
    { intros d hd. apply in_rev in hd. have := proj1 (forallb_forall _ _) (hassum bc c hbI hcI) d hd.
      destruct d as [na [bd|] ty sd]; cbn; [discriminate|reflexivity]. }
    have [hs2g hs2f] := mvp_s2_key_okb_l_spec lsc target mvp_ssw k cmd hs2k bc c hbI hcI.
    have hgs : g <= gs by apply Nat.le_min_l.
    have hxo := mvp_xoko_x_sound (pst := pst) (gcc := gcc) Σ0 kn target md cps (hup := hup) wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue.
    refine (copy_fix_ok_beta_ag Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k cmd hcm hcons (kcT k) mt mt
      (fun i b h => existT _ b (h, (eq_refl, eq_refl)))
      (mvp_cap_tel_wb_below ue ua D mvp_wx (kcT k) hua (mvp_args_capb_n15_telescope ua D kn target md mt (kcT k) k cmd hargs))
      (mvp_agbx (copy_subslet_tgt_n15 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ua (mvp_ue_ok_below ue ua _ hua hue)
         k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, eq_refl)) hargs))
      (lsc := lsc) (hlsc := hlsc) (xo := mvp_xoko_x D ue) hxo wfΣt A g (Nat.min (mvp_slead target true k 0 A) g) (Nat.le_min_r _ _)
      fb _ _ _ (fun _ _ _ _ _ _ => I) hne _ _ _ _ _ _ _).
    + intros Ξ1. exact (@mvp_beta_fdl_b_len0 orc hxf Σ0 kn target md ue k cmd (kcT k) mt 0 _ Ξ1).
    + intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. move: (e) => e'. rw /A in e' |- *. rw e'.
      apply in_or_app. right. now left.
    + exact (Nat.le_trans _ _ _ hgs (mvp_slead_lead target mvp_ssw k 0 _)).
    + intros i d hn hi. have [hno [hib _]] := mvp_slead_spec target mvp_ssw k _ 0 i d hn (Nat.lt_le_trans _ _ _ hi hgs).
      move: hib. rw /mvp_is_betab hno /= /mvp_beta_spec. by destruct mvp_beta.
    + intros i d hn hi. have [hno [_ hs]] := mvp_slead_spec target mvp_ssw k _ 0 i d hn (Nat.lt_le_trans _ _ _ hi hgs).
      rw (mvp_s2_fb_eq target mvp_ssw k (0 + i) d hno) in hs. exact hs.
    + intros Ξ1 d Ξ2 eA hd hs. refine (proj1 (hs2f Ξ1 d Ξ2 eA) _).
      rw (mvp_s2_fb_eq target mvp_ssw k #|Ξ1| d hd). exact hs.
    + intros Ξ1 d Ξ2 eA hd hfb hnb hgt.
      destruct (Nat.lt_ge_cases g gs) as [hlt|hge]; [exact (hglate hlt Ξ1 d Ξ2 eA hd hfb hnb hgt)|].
      have eg : g = gs by lia.
      have -> : Nat.min (mvp_slead target true k 0 A) g = mvp_slead target true k 0 A.
      { rw eg. apply Nat.min_l, mvp_slead_true_le. }
      rw eg in hgt.
      have hib : mvp_is_betab target k (0 + #|Ξ1|) d = false by rw /mvp_is_betab hd /mvp_beta_spec /= hnb.
      have hgt' : mvp_slead target mvp_ssw k 0 (Ξ1 ++ d :: Ξ2) < #|Ξ1| by rw -eA; exact hgt.
      have hge' : mvp_slead target mvp_ssw k 0 (Ξ1 ++ d :: Ξ2) <= #|Ξ1| by exact (Nat.lt_le_incl _ _ hgt').
      destruct (mvp_slead_stop target mvp_ssw k 0 Ξ1 d Ξ2 hge' hd hib (or_intror hgt')) as [h|[h|h]].
      * destruct (mvp_order_gb_spec lsc ue D hlsc_of target k.1.1 k cmd hro bc c hbI hcI Ξ1 d Ξ2 eA hd h) as [hl|hl];
          apply/orP; [left|right]; exact hl.
      * have := proj2 (hbc Ξ1 d Ξ2 eA) hd hib ltac:(by rw h).
        move/(mvp_late_lt_g_spec lsc ue D hlsc_of target cmd k _ _ _) => [hl|hl]; apply/orP; [left|right]; exact hl.
      * apply/orP; left. exact (proj2 (hs2f Ξ1 d Ξ2 eA) hd hib h).
    + intros Ξ1 d Ξ2 t' eA hd hbt.
      have hf := proj1 (hbc Ξ1 d Ξ2 eA).
      exact (mvp_beta_fieldb_x_some (mvp_xoko_x D ue) ue D target md _ _ _ _ k _ d t' hf hbt).
  - (* the n2 fixed fields *)
    intros Ξ1 d Ξ2 eA hno hfb.
    have hn : nth_error A #|Ξ1| = Some d by move: (eA); rw /A => ->; rw nth_error_app2 // Nat.sub_diag.
    have h := alli_nth_spec _ _ _ _ _ hn2 hn. rw Nat.add_0_l in h. cbv beta in h.
    move: h hfb. rw /fb /A hno. move=> h hf. rw hf /= in h. exact h.
Qed.
(** The index theorems with the field equation at the constructor's own fields. *)
Theorem born_ctor_idx_n15_gl (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F)
  (g : nat)
  (hgs : g <= mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args)))
  (hfbn : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d -> fb i d.(decl_type) = None)
  (hfx : forall i d, i < g -> nth_error (List.rev c.(cstr_args)) i = Some d ->
     fxt (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) = subst (List.rev k.2) i d.(decl_type)@[k.1.2] /\
     fxs (subst (List.rev k.2) i d.(decl_type)@[k.1.2]) d.(decl_sort)@[k.1.2] = d.(decl_sort)@[k.1.2])
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (skipn #|mvp_params md| (nested_constructor_result
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2| 0
       (nested_binders_context (kcT k ++ mvp_copy_indices k bc)))).
Proof.
  move: hnct. rw /mvp_copy_constructor_bixk_n2 /= !hF mvp_cap_sort_u_t => hnct.
  exact (copy_ncc_indices_gen_f_ag Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue
    k cmd hcm hcons (kcT k) mt (mvp_cap_tel_wb_below ue ua D mvp_wx (kcT k) hua (mvp_args_capb_n15_telescope ua D kn target md mt (kcT k) k cmd hargs))
    (mvp_agbx (copy_subslet_tgt_n15 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ua (mvp_ue_ok_below ue ua _ hua hue)
       k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, eq_refl)) hargs)) (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc hvc
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hcix hassum b0 bc j c hb hj g fb hgs hfbn hfx hlr' hnct).
Qed.


(** The same at the n2 lead [min slead first_n2]: only the lead instance
    check remains. *)
Corollary born_ctor_idx_n15_l (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0
       (mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) F)
  (gn := mvp_born_first_n2 k (mvp_bixk_at_n2 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) fxt fxs
     0 (List.rev c.(cstr_args)))
  (g := Nat.min (mvp_slead target mvp_ssw k 0 (List.rev c.(cstr_args))) gn)
  (hlr' : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn g (List.rev c.(cstr_args))))
      (#|List.rev c.(cstr_args)| - g) c.(cstr_indices) (mvp_index_tele g bc))
  (hnct : nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2) :
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
     (nested_binders_context (mvp_params md) ,,,
       List.rev (nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (skipn #|mvp_params md| (nested_constructor_result
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2))
     (List.rev (lift_context #|nested_constructor_fields target uabs #|mvp_originals D kn target md|
         (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2| 0
       (nested_binders_context (kcT k ++ mvp_copy_indices k bc)))).
Proof.
  apply (born_ctor_idx_n15_gl wfΣt ue hue k cmd hico hcm hcons ua hua hargs vc hvc hcix hassum b0 bc j c hb hj hF g); [lia| | |exact hlr'|exact hnct].
  - intros i d hi hd.
    have [hn _] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    rw /fb /mvp_born_fb_n3. rw Nat.add_0_l in hn. by rw hn.
  - intros i d hi hd.
    have [_ hx] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    exact hx.
Qed.
End BornCtorAsm.

(** The field equation of [born_ctor_typed_n15_x] from a decidable
    product-field check on the constructor's own fields. *)
Section PiL.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key) (T : mvp_btab).

Definition mvp_pi_capb_n2_l cso C cmd (k : mvp_key) kc (q : nat) (L : context) : bool :=
  alli (fun i d => mvp_pi_capb_n2 cso C cmd k kc i d.(decl_type)) q L.

Lemma mvp_fields_bixk_n2_gbft_l cso C cmd k kc Tc q L F
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : mvp_pi_capb_n2_l cso C cmd k kc q L) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_ccK Σ md (mvp_bkeys T)) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q, hpi |- *; cbn; [reflexivity|].
  move: hpi. rw /mvp_pi_capb_n2_l /= => /andP [h1 h2].
  rw (mvp_copy_field_bixk_n2_gbft sb Σ target md ik keys T cso C cmd k kc Tc q d.(decl_type) hnew h1).
  f_equal. exact (IH (S q) h2).
Qed.

Lemma mvp_fields_bixk_n2_gbft_old_l cso C cmd k kc Tc q L F
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys T) k)
  (hpi : mvp_pi_capb_n2_l cso C cmd k kc q L) :
  mvp_fields (mvp_copy_field_bixk_n2 sb Σ target md ik keys T C cmd k kc Tc) q L F =
  mvp_fields (mvp_copy_field_gbft target md cso (mvp_red_sw_b2 Σ target sb) kc (mvp_base_in Σ (mvp_bkeys T) k)
    (mvp_view_c_sh Σ md ik keys) (mvp_born_fb_n3 sb Σ target md T C cmd k kc Tc) C cmd k) q L F.
Proof.
  induction L as [|d L IH] in q, hpi |- *; cbn; [reflexivity|].
  move: hpi. rw /mvp_pi_capb_n2_l /= => /andP [h1 h2].
  rw (mvp_copy_field_bixk_n2_gbft_old sb Σ target md ik keys T cso C cmd k kc Tc q d.(decl_type) hold hbase h1).
  f_equal. exact (IH (S q) h2).
Qed.
End PiL.
