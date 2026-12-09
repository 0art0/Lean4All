(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile.
Require MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpLateG.

(* ---- run 212: merged from NestedMvpUeMono.v ---- *)
Module NestedMvpUeMono.
(** * Run 127 (D126-2): universe-option monotonicity of the key checks

    The final acceptance gives the order check [mvp_order_gb] at the key
    universe option ([None] or [Some (mvp_levels md cmd)],
    [mvp_born_okb_final_key]) and the argument and index checks at the
    entry universe option ([None] or [Some (Lf T)],
    [mvp_born_okb_final_entry]), while the constructor theorems take one
    option.  The smallest bridge, without any level-set inclusion:
    - [mvp_order_gb] reads the option only through its shape
      ([mvp_copy_late_lt]: [Some _] adds an alternative, the level set is
      not read), so it is monotone along [mvp_ue_shape_le];
    - the capture telescope [mvp_cap_tel_wb] and the index check
      [mvp_copy_indices_wb] at [None] hold at every option (at [None] they
      are their old, level-free tests; [mvp_ufreeb] only grows).
    The common option is then the entry one when it is [Some _], the key
    one otherwise ([mvp_ue_join]). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpLateG.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Definition mvp_ue_shape_le (ue1 ue2 : option LevelSet.t) : Prop :=
  match ue1, ue2 with
  | None, _ => True
  | Some _, Some _ => True
  | Some _, None => False
  end.

(** The common option of an entry option [ue] and a key option [uk]. *)
Definition mvp_ue_join (ue uk : option LevelSet.t) : option LevelSet.t :=
  match ue with Some L => Some L | None => uk end.

Lemma mvp_ue_join_ok ue uk G : mvp_ue_ok ue G -> mvp_ue_ok uk G -> mvp_ue_ok (mvp_ue_join ue uk) G.
Proof. by destruct ue. Qed.

Lemma mvp_ue_join_shape ue uk : mvp_ue_shape_le uk (mvp_ue_join ue uk).
Proof. by destruct ue, uk. Qed.

(** An argument option below the theorem option: [None] or itself. *)
Lemma mvp_ue_ok_below ue ua G : ua = None \/ ua = ue -> mvp_ue_ok ue G -> mvp_ue_ok ua G.
Proof. move=> hua h. case: hua => ->; [exact I|exact h]. Qed.

Lemma mvp_ufreeb_none ue t : mvp_ufreeb None t -> mvp_ufreeb ue t.
Proof. destruct ue as [L|]; cbn; [by move=> ->|exact id]. Qed.

Section Mono.
Context {cf : checker_flags} {orc : mvp_orc} {hxf : mvp_hxf}.

Lemma mvp_cap_telescope_okb_none ue D caps :
  mvp_cap_telescope_okb None D caps -> mvp_cap_telescope_okb ue D caps.
Proof.
  rw /mvp_cap_telescope_okb. move=> /forallb_forall h. apply/forallb_forall => nb hnb.
  move: (h nb hnb). rw /mvp_cap_binder_okb.
  move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  by rw h1 (mvp_ufreeb_none ue _ h2) h3 h4 h5.
Qed.

Lemma mvp_cap_tel_wb_none ue D w caps : mvp_cap_tel_wb None D w caps -> mvp_cap_tel_wb ue D w caps.
Proof.
  move=> h. apply mvp_cap_tel_wb_of_okb. apply mvp_cap_telescope_okb_none.
  move: h. rw /mvp_cap_tel_wb. case e: (mvp_cap_telescope_okb None D caps) => //.
  case: w => //=. rw /mvp_cap_telescope_wb. move=> /forallb_forall h.
  move: e. rw /mvp_cap_telescope_okb. move=> /negbT /negP; elim. apply/forallb_forall => nb hnb.
  move: (h nb hnb). rw /mvp_cap_binder_wb.
  by case: (mvp_cap_binder_okb None D nb).
Qed.

Lemma mvp_cap_tel_wb_below ue ua D w caps : ua = None \/ ua = ue ->
  mvp_cap_tel_wb ua D w caps -> mvp_cap_tel_wb ue D w caps.
Proof. move=> hua. case: hua => ->; [apply mvp_cap_tel_wb_none|exact id]. Qed.

Lemma mvp_copy_ixb_none ue Σ k bc : mvp_copy_ixb None Σ k bc -> mvp_copy_ixb ue Σ k bc.
Proof.
  rw /mvp_copy_ixb. move=> /orP [->|/andP [h1 /forallb_forall h2]] //.
  apply/orP; right. rw h1 /=. apply/forallb_forall => d hd. exact (mvp_ufreeb_none ue _ (h2 d hd)).
Qed.

Lemma mvp_copy_ix_cvb_none cv ue Σ k bc : mvp_copy_ix_cvb cv None Σ k bc -> mvp_copy_ix_cvb cv ue Σ k bc.
Proof.
  rw /mvp_copy_ix_cvb. move=> /orP [/orP [h|->]|/andP [h1 /forallb_forall h2]].
  - by rw (mvp_copy_ixb_none ue _ _ _ h).
  - by rw orbT.
  - rw h1 /=. apply/orP; right. apply/forallb_forall => d hd. exact (mvp_ufreeb_none ue _ (h2 d hd)).
Qed.

Lemma mvp_copy_ix_wb_none w cv ue Σ k bc : mvp_copy_ix_wb w cv None Σ k bc -> mvp_copy_ix_wb w cv ue Σ k bc.
Proof.
  rw /mvp_copy_ix_wb. case e: (mvp_copy_ix_cvb cv None Σ k bc).
  - by rw (mvp_copy_ix_cvb_none cv ue Σ k bc e).
  - by case: w.
Qed.

Lemma mvp_copy_indices_wb_none w cv ue Σ k cmd :
  mvp_copy_indices_wb w cv None Σ k cmd -> mvp_copy_indices_wb w cv ue Σ k cmd.
Proof.
  rw /mvp_copy_indices_wb. move=> /forallb_forall h. apply/forallb_forall => bc hbc.
  exact (mvp_copy_ix_wb_none w cv ue Σ k bc (h bc hbc)).
Qed.

Lemma mvp_copy_late_lt_shape ue1 ue2 Σ target cmd k A q d : mvp_ue_shape_le ue1 ue2 ->
  mvp_copy_late_lt ue1 Σ target cmd k A q d -> mvp_copy_late_lt ue2 Σ target cmd k A q d.
Proof.
  rw /mvp_copy_late_lt. case: mvp_fx => //.
  destruct ue1, ue2; cbn => // _ h. by rw h.
Qed.

Lemma mvp_order_gb_shape lsc ue1 ue2 Σ target C k cmd : mvp_ue_shape_le ue1 ue2 ->
  mvp_order_gb lsc ue1 Σ target C k cmd -> mvp_order_gb lsc ue2 Σ target C k cmd.
Proof.
  move=> hs. rw /mvp_order_gb. move=> h0. apply/forallb_forall => b hb. apply/forallb_forall => c hc.
  move/forallb_forall: h0 => /(_ b hb) /forallb_forall /(_ c hc). cbv zeta. move/andP => [h1 h2].
  apply/andP; split; [|exact h2]. move: h1. case: mvp_copy_late_fieldsb => //.
  apply mvp_late_fieldsb_g_mono. intros q d. rw /mvp_late_lt_g.
  case e: (mvp_copy_late_lt ue1 Σ target cmd k _ q d).
  - by rw (mvp_copy_late_lt_shape ue1 ue2 Σ target cmd k _ q d hs e).
  - by case: (mvp_copy_late_lt ue2 Σ target cmd k _ q d).
Qed.

End Mono.
End NestedMvpUeMono.

(* ---- run 212: host file NestedMvpBornCtorN15.v ---- *)
(** * Run 127 (D126-1 (c)): the n2 constructor theorems at the n15 argument check

    Twins of [born_ctor_typed_n2_g]/[born_ctor_typed_n2]/[born_ctor_typed_n2_old]
    and [born_ctor_idx_n2_g]/[born_ctor_idx_n2] (NestedMvpBornCtorN2.v) whose
    argument hypothesis is the n15 check [mvp_args_capb_n15] (true on every
    key of the final acceptance, [mvp_acb_n15]) instead of
    [mvp_args_capb_mt], taken at an option [ua] that is [None] or the
    theorem option [ue] (D126-2, NestedMvpUeMono.v).  Section CopyA of NestedMvpCtorTyping.v is
    parametrised by the two facts the Copy section drew from the argument
    check: the capture telescope ([mvp_args_capb_n15_telescope]) and the
    parameter substitution ([copy_subslet_tgt_n15]); the proofs are those of
    the n2 theorems at the [_ag] lemmas. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations
  NestedMutualChecking NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpInfer NestedMvpConv
  NestedMvpLateG NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpCapT
  NestedMvpCtorTyping NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpBornCtorN2 NestedMvpBornN2Bridge
  NestedMvpBornFieldCk NestedMvpILead NestedMvpCvLead NestedMvpBornOld
  NestedMvpArgSOpenD15.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMvpBornCtorN2.NestedMvpFixN2 MetaRocq.SetModel.Nested.NestedMvpBornCtorN2.NestedMvpBornLeadN2 NestedMvpBornCtorN15.NestedMvpUeMono.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
Import MetaRocq.SetModel.Nested.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Set Default Goal Selector "!".


Section BornCtorN15.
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

Theorem born_ctor_typed_n15_g (wfΣt : wf Σt.1)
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
  exact (copy_ncc_typed_genlx_f_ag Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hcm hcons (kcT k) mt (mvp_cap_tel_wb_below ue ua D mvp_wx (kcT k) hua (mvp_args_capb_n15_telescope ua D kn target md mt (kcT k) k cmd hargs))
    (mvp_agbx (copy_subslet_tgt_n15 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ua (mvp_ue_ok_below ue ua _ hua hue)
       k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, eq_refl)) hargs)) (cso:=cso)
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
Corollary born_ctor_typed_n15 (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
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
  exact (born_ctor_typed_n15_g wfΣt hcv ue hue k cmd hico hcm hcons ua hua hargs hk
    (mvp_view_ccK D md (mvp_bkeys T)) (mvp_view_ccK_target Σ0 kn target md (mvp_bkeys T))
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hnew hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.

(** The emitted copy constructor of an OLD key ([mvp_copy_field_m_sh_n2],
    shared view [mvp_view_c_sh]), when its old base is the table base. *)
Corollary born_ctor_typed_n15_old (wfΣt : wf Σt.1)
  {cv : context -> Sort.t -> term -> term -> bool} (hcv : mvp_cv_sound Σt cv)
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  ua (hua : ua = None \/ ua = ue) (hargs : mvp_args_capb_n15 ua D kn target md mt (kcT k) k cmd = true)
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
  exact (born_ctor_typed_n15_g wfΣt hcv ue hue k cmd hico hcm hcons ua hua hargs hk
    (mvp_view_c_sh D md ik keys) (mvp_view_c_sh_target (ft:=ft) Σ0 kn target md ik keys T)
    hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj
    (fun L F => mvp_fields_bixk_n2_gbft_old sb D target md ik keys T cso k.1.1 cmd k (kcT k) _ 0 L F hold hbase hpi)
    g L G hLlen hGL hgs hglead hrf hbg hGb hfix0 hn2 hty).
Qed.


(** Run 125 (L2a): the index obligation of the emitted copy constructor
    ([copy_ncc_indices_gen_f] at the emitted fixed arm), from its typing
    [hnct] (e.g. [born_ctor_typed_n15_g]) and the lead instance check at a
    lead [g] below which the fixed arm is the identity ([hfx]). *)
Theorem born_ctor_idx_n15_g (wfΣt : wf Σt.1)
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
  exact (copy_ncc_indices_gen_f_ag Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hcm hcons (kcT k) mt (mvp_cap_tel_wb_below ue ua D mvp_wx (kcT k) hua (mvp_args_capb_n15_telescope ua D kn target md mt (kcT k) k cmd hargs))
    (mvp_agbx (copy_subslet_tgt_n15 Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ua (mvp_ue_ok_below ue ua _ hua hue)
       k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, eq_refl)) hargs)) (cso:=cso)
    (mvp_base_in D (mvp_bkeys T) k) vc hvc
    (fxt:=fxt) (fxs:=fxs) (csf:=mvp_copy_sorts_sh_n2 sb D target k.1.1 cmd k (kcT k))
    (hcf0:=mvp_copy_sorts_sh_n2_nil sb D target k.1.1 cmd k (kcT k))
    (hcfS:=mvp_copy_sorts_sh_n2_cons sb D target k.1.1 cmd k (kcT k))
    wfΣt hcix hassum b0 bc j c hb hj g fb hgs hfbn hfx hlr' hnct).
Qed.


(** The same at the n2 lead [min slead first_n2]: only the lead instance
    check remains. *)
Corollary born_ctor_idx_n15 (wfΣt : wf Σt.1)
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
  apply (born_ctor_idx_n15_g wfΣt ue hue k cmd hico hcm hcons ua hua hargs vc hvc hcix hassum b0 bc j c hb hj hF g); [lia| | |exact hlr'|exact hnct].
  - intros i d hi hd.
    have [hn _] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    rw /fb /mvp_born_fb_n3. rw Nat.add_0_l in hn. by rw hn.
  - intros i d hi hd.
    have [_ hx] := mvp_born_first_n2_lt lic lsc k _ fxt fxs 0 _ i d hd (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)).
    exact hx.
Qed.

End BornCtorN15.
