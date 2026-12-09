(** * Run 125 (L2d): the emitted copy constructor of a new key is typed

    The emitted born block ([mvp_bshare_bixk_n3]) compiles the copies of
    the table keys with [mvp_copies_T_bixk_n2].  For a NEW key (not in the
    share keys) the copy constructor [mvp_copy_constructor_bixk_n2] is the
    generic constructor of Section CopyF (NestedMvpCtorTyping.v) at
    - the oracle capture test [cso := mvp_cap_sort_okb_u],
    - the reduct [fxt := mvp_red_sw_b2] and its source [fxs := mvp_src_sw_b2],
    - the born override [mvp_born_fb_n3]
    (NestedMvpBornN2Bridge.v).  [born_ctor_typed_n2] types it with
    [copy_ncc_typed_genlx_f]:
    - the fixed arm is the β-form [copy_fix_ok] ([hfix0], given by
      [copy_fix_ok_beta] on the old route) moved to the n2 reduct by the
      per-field check [mvp_fix_n2b] ([copy_fix_ok_n2], NestedMvpFixN2.v);
    - the born fields are discharged by the decidable typing check
      [mvp_born_tyck] in the exact copy context ([copy_born_ok_tyck],
      NestedMvpBornFieldCk.v), whose context relation is carried by the chain
      ([mvp_copy_ctxf_step]);
    - the block body equation is [mvp_block_T_bixk_n2_body] below.
    The lead [g] is a parameter with its obligations; their decidable form
    is the business of the final assembly (T4). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedMutualTyping NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer NestedMvpConv
  NestedMvpLateG NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT
  NestedMvpCtorTyping NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpFixN2 NestedMvpBornN2Bridge
  NestedMvpBornFieldCk NestedMvpILead NestedMvpCvLead NestedMvpBornOld NestedMvpBornLeadN2.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import MetaRocq.SetModel.Nested.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Set Default Goal Selector "!".

Import PCUICEnvironment.

(** ** The bodies of the emitted copies *)
Section BixN2Body.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (ik keys : list mvp_key).

Lemma mvp_copies_of_bixk_n2_length T k : #|mvp_copies_of_bixk_n2 sb Σ target md ik keys T k| = mvp_width Σ k.
Proof. rw /mvp_copies_of_bixk_n2 mvp_width_container. destruct (mvp_container Σ k); [apply length_map|reflexivity]. Qed.

Lemma mvp_copies_T_bixk_n2_nth T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  nth_error (mvp_copies_T_bixk_n2 sb Σ target md ik keys T) (mvp_base_in Σ (mvp_bkeys T) k + b) =
  Some (mvp_copy_body_bixk_n2 sb Σ target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc).
Proof.
  intros hin hc hb.
  have hw : b < mvp_width Σ k by rw mvp_width_container hc; apply nth_error_Some_length in hb.
  have e : nth_error (mvp_copies_of_bixk_n2 sb Σ target md ik keys T k) b =
    Some (mvp_copy_body_bixk_n2 sb Σ target md ik keys T k.1.1 cmd k (mvp_bcaps T k) bc)
    by rw /mvp_copies_of_bixk_n2 hc nth_error_map hb.
  rw -e /mvp_copies_T_bixk_n2. clear e hc hb. generalize (mvp_bkeys T) hin. intros K hK.
  induction K as [|k' K IH]; [destruct hK|]. cbn [map concat mvp_base_in].
  destruct (eqb_spec k k') as [<-|ne].
  - rw nth_error_app_lt //. now rw mvp_copies_of_bixk_n2_length.
  - destruct hK as [->|hK]; [congruence|].
    rw nth_error_app_ge; rw mvp_copies_of_bixk_n2_length; [lia|].
    rw -(IH hK). f_equal. lia.
Qed.

Lemma mvp_block_T_bixk_n2_body univs T k cmd b bc : In k (mvp_bkeys T) -> mvp_container Σ k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc ->
  ∑ bt, (nth_error (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ kn target md)
           (mvp_copies_T_bixk_n2 sb Σ target md ik keys T)).(ind_bodies)
           (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys T) k + b)) = Some bt) ×
    (bt.(ind_sort) = mvp_cap_sort_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd bc.(ind_sort)@[k.1.2]) ×
    (bt.(ind_indices) = nested_binders_context (mvp_bcaps T k ++ mvp_copy_indices k bc)).
Proof.
  intros hin hc hb. cbn [nested_declaration_block ind_bodies]. rw nth_error_mapi.
  have lo : #|mvp_originals Σ kn target md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
  rw nth_error_app_ge; [lia|]. rw lo.
  replace (#|md.(ind_bodies)| + _ - #|md.(ind_bodies)|) with (mvp_base_in Σ (mvp_bkeys T) k + b) by lia.
  rw (mvp_copies_T_bixk_n2_nth T k cmd b bc hin hc hb). cbn.
  eexists; split; [reflexivity|split; [apply mvp_cap_sort_u_t|reflexivity]].
Qed.

End BixN2Body.

(** ** The emitted copy constructor of a new key *)
Section BornCtorN2.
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
  (hidx : mvp_indexed_capb D kn target md)
  (hcps0 : md.(ind_bodies) = [] -> cps = []).

Local Abbreviation kcT k := (mvp_bcaps T k).
Local Abbreviation cso := mvp_cap_sort_okb_u.
Local Abbreviation fxt := (mvp_red_sw_b2 D target sb).
Local Abbreviation fxs := (mvp_src_sw_b2 D target sb).

Theorem born_ctor_typed_n2_g (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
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
  exact (copy_ncc_typed_genlx_f Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc
    hvc
    (fun b0 bc hb => mvp_block_T_bixk_n2_body sb D kn target md ik keys univs T k cmd b0 bc hk hcm hb)
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hrs hro hlead hcix hbfree0 (mvp_s2_key_okb_l_of lsc target D hlsc_of _ _ _ hs2k) hassum b0 bc j c hb hj g fb (fun _ => True) L G hLlen hGL
    hgs hglead hrf hbg hGb
    (copy_fix_ok_n2 Σ0 kn target md cps ftg k (kcT k) sb wfΣt _ g L G fb hfix0 hn2)
    _ (mvp_copy_ctxf_step Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs fb)
    eq_refl
    (copy_born_ok_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) vc fxt fxs (lookup_env Σt.1) cv wfΣt (fun _ => eq_refl) hcv
       _ fb (fun _ => True) hty)).
Qed.


(** The emitted copy constructor of a NEW key. *)
Corollary born_ctor_typed_n2 (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hpi : forall q tc, mvp_pi_capb_n2 cso k.1.1 cmd k (kcT k) q tc)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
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
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  exact (born_ctor_typed_n2_g wfΣt hcv ue hue k cmd hico hcm hcons hargs hk
    (mvp_view_ccK D md (mvp_bkeys T)) (mvp_view_ccK_target Σ0 kn target md (mvp_bkeys T))
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hnew hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.

(** The emitted copy constructor of an OLD key ([mvp_copy_field_m_sh_n2],
    shared view [mvp_view_c_sh]), when its old base is the table base. *)
Corollary born_ctor_typed_n2_old (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k)
  (hpi : forall q tc, mvp_pi_capb_n2 cso k.1.1 cmd k (kcT k) q tc)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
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
     mvp_born_tyck Σ0 kn target md cps k cmd (kcT k) cso (mvp_base_in D (mvp_bkeys T) k) (mvp_view_c_sh D md ik keys)
       fxt fxs (lookup_env Σt.1) cv fb Ξ1 d v) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort_u (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  exact (born_ctor_typed_n2_g wfΣt hcv ue hue k cmd hico hcm hcons hargs hk
    (mvp_view_c_sh D md ik keys) (mvp_view_c_sh_target (ft:=ft) Σ0 kn target md ik keys T)
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft_old sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hold hbase hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.


(** Run 125 (L2a): the index obligation of the emitted copy constructor
    ([copy_ncc_indices_gen_f] at the emitted fixed arm), from its typing
    [hnct] (e.g. [born_ctor_typed_n2_g]) and the lead instance check at a
    lead [g] below which the fixed arm is the identity ([hfx]). *)
Theorem born_ctor_idx_n2_g (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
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
  exact (copy_ncc_indices_gen_f Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc hvc
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hcix hassum b0 bc j c hb hj g fb hgs hfbn hfx hlr' hnct).
Qed.


(** The same at the n2 lead [min slead first_n2]: only the lead instance
    check remains. *)
Corollary born_ctor_idx_n2 (wfΣt : wf Σt.1)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (vc : nested_field_view -> nested_field_view)
  (hvc : forall u v, nested_field_target target u #|mvp_originals D kn target md| (vc v) =
     nested_field_target target u #|mvp_originals D kn target md| v)
  (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (fb := mvp_born_fb_n3 sb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)))
  (hF : forall L F, mvp_fields (mvp_copy_field_bixk_n2 sb D target md ik keys T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 L F =
     mvp_fields (mvp_copy_field_gbft target md cso fxt (kcT k) (mvp_base_in D (mvp_bkeys T) k) vc fb k.1.1 cmd k) 0 L F)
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
  apply (born_ctor_idx_n2_g wfΣt ue hue k cmd hico hcm hcons hargs vc hvc hcix hassum b0 bc j c hb hj hF g); [lia| | |exact hlr'|exact hnct].
  - intros i d hi hd.
    have [hn _] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    rw /fb /mvp_born_fb_n3. rw Nat.add_0_l in hn. by rw hn.
  - intros i d hi hd.
    have [_ hx] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    exact hx.
Qed.

End BornCtorN2.
