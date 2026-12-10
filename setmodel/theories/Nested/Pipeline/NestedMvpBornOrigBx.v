(** * Run 127 (L2e): typing of the originals of the final born block with
    two cap lists.

    The originals of the final (born, bixk_n2) block reference the copies
    of their old keys.  The original field is typed at the key sort
    [mvp_cap_sort (mvp_key_caps k)], the copy at the oracle sort
    [mvp_cap_sort_t mvp_cap_sort_okb_u (mvp_bcaps T k)].  The twins below of
    [mvp_original_ncc_typed_gb] / [mvp_original_ncc_indices_gb] (run 60;
    those need [hcpsa], the arity of every old copy kept, false for the
    born block) take, per old key, the abstract telescope fact of
    Section CopyA at the born caps, the old-key/born-key correspondence
    (membership, base, cap equality: decidable, checked by the final
    bundle), and the oracle cap-sort acceptance; the sort change goes
    through [orig_occ_resort] (run 124). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICClosed PCUICClosedTyp PCUICCtxInst PCUICInductiveRenaming
  PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICUnivSubstitutionTyp PCUICCompletion PCUICWeakeningTyp PCUICSubstitution PCUICSubslet PCUICInductiveRenamingFacts.
From MetaRocq.PCUIC Require Import PCUICAbstractUniverseIdentity.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICAlphaCase.
From MetaRocq.PCUIC Require PCUICUnivSubst.
From MetaRocq.PCUIC Require PCUICTelescopeWf.
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICInstConv.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpBetaX NestedMvpShare.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import NestedMvpBetaChain NestedMvpLateG NestedMvpBetaMt.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.NestedMvpCapSort.
From MetaRocq.SetModel Require Import NestedMvpCapT.
Import MetaRocq.SetModel.Nested.NestedMvpCapT.NestedMvpFixT.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBornIxW NestedMvpOrigSortU NestedMvpBornBeta2 NestedMvpBornNu NestedMvpBornCtorN2 NestedMvpBorn NestedMvpBornTyping.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.NestedMvpCapTSound.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The two conjuncts of [mvp_order_capb] that the originals use (the late
    check and the lead check); the container-order conjunct
    [mvp_containers_orderb] is not needed (it is false on [typing]). *)
Definition mvp_orig_orderb {orc : mvp_orc} {hxf : mvp_hxf} (Σ : global_declarations) kn target md : bool :=
  mvp_late_okb_d mvp_dx (mvp_late_cve mvp_ex Σ kn md) Σ kn target md &&
  mvp_orig_lead_dvb mvp_dx (mvp_late_cve mvp_ex Σ kn md) (mvp_gate_cv Σ kn md) Σ kn target md.

Lemma mvp_orig_orderb_of {orc : mvp_orc} {hxf : mvp_hxf} Σ kn target md :
  mvp_order_capb Σ kn target md -> mvp_orig_orderb Σ kn target md.
Proof.
  rw /mvp_order_capb /mvp_order_dvb /mvp_orig_orderb. move=> /andP [/andP [h1 _] h3]. by rw h1 h3.
Qed.

Section OrigBx.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (sb : bool) (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : list (mvp_key * list nested_binder)).
Let cps := mvp_copies_T_bixk_n2 sb D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σs := arities_env Σ kn md.
Let Σt := arities_env Σ target mt.
Local Abbreviation sw := (mvp_swap kn target).
Local Abbreviation rn := (nested_map_names sw).
Local Abbreviation uabs := (abstract_ind_instance mt).
Local Abbreviation o := #|mvp_originals D kn target md|.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = []).

Let mvp_params_context := @mvp_params_context md hpa.
Let mvp_params_len := @mvp_params_len md.
Let mvp_swap_kn := @mvp_swap_kn kn target.
Let mvp_wf_sort_source := @mvp_wf_sort_source cf gc pc pst gcc Σ0 kn md wfΣ0 hud fkn onI.
Let copy_nct_wf := @copy_nct_wf hxf cf gc Σ0 kn target md cps.
Let mvp_body_sort_wf := @mvp_body_sort_wf cf gc pc pst gcc Σ0 kn md wfΣ0 onI.
Let mvp_cindices_rename := @mvp_cindices_rename hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI.
Let mvp_concl_typed := @mvp_concl_typed hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn onI.
Let mvp_fields_typed := @mvp_fields_typed orc hxf cf gc pc pst gcc Σ0 kn target md cps hup wfΣ0 hud fkn ftg ne onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0.
Let mvp_indices_closed := @mvp_indices_closed cf gc pc Σ0 kn md wfΣ0 onI.
Let mvp_indices_fixed := @mvp_indices_fixed cf gc pc Σ0 kn target md wfΣ0 fkn ftg onI.
Let mvp_indices_inst := @mvp_indices_inst hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI.
Let mvp_key_consistent := @mvp_key_consistent hxf cf gc pc Σ0 kn target md wfΣ0 onI hsrc.
Let mvp_lead_wf_src := @mvp_lead_wf_src hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud fkn onI.
Let mvp_lift_typing_swap := @mvp_lift_typing_swap orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0.
Let mvp_mt_original_body := @mvp_mt_original_body hxf Σ0 kn target md cps.
Let mvp_original_body_indices := @mvp_original_body_indices orc hxf cf gc pc Σ0 kn target md wfΣ0 fkn onI (mvp_indexed_capb_asmb _ _ _ _ hidx).
Let mvp_original_fields_length := @mvp_original_fields_length hxf Σ0 kn target md cps.
Let mvp_original_fields_prefix := @mvp_original_fields_prefix hxf cf gc pc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc.
Let mvp_original_fields_swap := @mvp_original_fields_swap hxf cf gc pc Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hsrc.
Let mvp_params_app := @mvp_params_app cf gc pc Σ0 kn target md wfΣ0 fkn ftg onI.
Let mvp_params_wf_target := @mvp_params_wf_target orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0.
Let mvp_source_body := @mvp_source_body cf gc pc Σ0 kn md onI.
Let mvp_type_iind := @mvp_type_iind hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI hpa.
Let mvp_type_ind := @mvp_type_ind hxf cf gc pc pst gcc Σ0 kn target md cps wfΣ0 hud onI hpa.
Let mvp_typing_swap := @mvp_typing_swap orc hxf cf gc pc gcc Σ0 kn target md cps wfΣ0 fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0.
Let mvp_wf_source := @mvp_wf_source cf gc pc Σ0 kn md wfΣ0 hud fkn onI.
Let orig_res_inst := @orig_res_inst orc hxf cf gc pc pst gcc Σ0 kn target md cps hup wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0.

Theorem mvp_original_ncc_typed_bx {wd : bool} (wfΣt : wf Σt.1) (hord : mvp_orig_orderb D kn target md) (hsorts : mvp_copy_sorts_okb D kn target md)
  (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
       mvp_copy_indices_wb mvp_wx cvx ue D k cmd = true} *
     [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
        mvp_key_caps D kn target md k = mvp_bcaps T k,
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)])
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c :
  nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i b.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  intros hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hcargs := on_cargs oc.
  move: hsrc => /forallb_forall /(_ b hbI) /andP [_ /forallb_forall /(_ c hcI) /andP [hnd _]].
  have hbody := assumption_fields_none _ hnd.
  rw mvp_params_context. cbn [snd mvp_original_constructor].
  change (md.(ind_params)) with (md.(ind_params) ,,, []).
  refine (mvp_fields_typed wfΣt (List.rev c.(cstr_args)) (mvp_first_occ D kn (List.rev c.(cstr_args))) _ i b.(ind_sort)
    _ _ _ _ _ _ _ (List.rev c.(cstr_args)) [] []
    eq_refl eq_refl _ _ _).
  - exact hbody.
  - intros Ξ1 d Ξ2 e. apply (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 e). apply hbody. rw e.
    apply in_or_app. right. now left.
  - intros Ξ1 d Ξ2 eA hle hn.
    apply (mvp_late_okb_d_spec _ _ D kn target md (proj1 (andb_prop _ _ hord)) b c hbI hcI #|Ξ1| d); [|exact hle|exact hn].
    rw eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - intros Ξ1 d Ξ2 ind k eA ho. apply (mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI); [|exact ho].
    rw eA nth_error_app2 // Nat.sub_diag. reflexivity.
  - move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI). exact.
  - intros Ξ1 d Ξ2 ind k Ξc eA ho hl hw [Ξr eΞ] hfx.
    have hn : nth_error (List.rev c.(cstr_args)) #|Ξ1| = Some d by rw eA nth_error_app2 // Nat.sub_diag.
    have hk := mvp_keys_complete D kn target md b c #|Ξ1| d ind k hbI hcI hn ho.
    have hsort1 : mvp_occ_sorts_okb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))
      by move: hsorts => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
    destruct (mvp_occ_sorts_nth D kn target (md:=md) _ 0 Ξ1 d Ξ2 ind k
      (eq_ind _ (fun A0 => is_true (mvp_occ_sorts_okb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) 0 A0)) hsort1 _ eA) ho)
      as (cmd & bc & hcm & hbc & hs).
    have hcons := mvp_key_consistent k cmd hk hcm.
    destruct (hkx k cmd hk hcm) as [[ue [hue [hcapsA hcix]]] [hkb heb hkc hokt hnp]].
    have hcixb := mvp_copy_indices_wb_spec _ _ _ D k cmd hcix _ _ hbc.
    have hbd : d.(decl_body) = None. { apply hbody. rw eA. apply in_or_app. right. now left. }
    pose proof (sorts_local_ctx_nth _ _ _ _ _ hcargs Ξ1 d Ξ2 eA hbd) as [_ [s' [hty [[es _]]]]]. cbn in es, hty. subst s'.
    have hinst := mvp_orig_lead_cvb_spec _ D kn target md
      (mvp_orig_lead_dvb_late _ _ _ (mvp_gate_cv_late_e _ D kn md) _ _ _ _ (proj2 (andb_prop _ _ hord))) b c hbI hcI #|Ξ1| d (ind, k) hn ho.
    have hceq := proj2 (mvp_caps_okb_spec D kn target md b c #|Ξ1| d ind k hcaps hbI hcI hn ho).
    rw hkc in hceq.
    have hcap : forall j0, In j0 (mvp_occ_captures D #|Ξ1| d.(decl_type)) -> j0 < #|Ξ1| /\
      exists e, nth_error Ξ1 (#|Ξ1| - S j0) = Some e /\
        mvp_occurrence D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type) = None /\
        closedn 0 e.(decl_type).
    { intros j0 hj0.
      have hdp : mvp_depsgb wd D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) [] 0 (List.rev c.(cstr_args))
        by move: hdeps => /forallb_forall /(_ b hbI) /forallb_forall /(_ c hcI).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdp #|Ξ1| d (ind, k) hn ho j0 hj0) as (hlt & hfxd & _).
      have hlt' : j0 < #|Ξ1| := hlt. split; [exact hlt'|].
      destruct (hfxd hlt') as (e & he & hfe).
      have hfe' : is_true (mvp_fixedb D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) (#|Ξ1| - S j0) e.(decl_type)) := hfe.
      destruct (mvp_caps_closedb_spec _ _ _ _ b c #|Ξ1| d (ind, k) hccl hbI hcI hn ho j0 hj0) as (e' & he' & hcl).
      rw he in he'. injection he' as <-.
      exists e. split; [|split; [|exact hcl]].
      - move: he. rw eA nth_error_app1; [lia|]. exact.
      - move: hfe'. rw /mvp_fixedb. move/andP => [_].
        case: (mvp_occurrence _ _ _ _ _ _ (decl_type e)) => //. }
    have eos : mvp_orig_sort D kn target md (mvp_first_occ D kn (List.rev c.(cstr_args))) #|Ξ1| d =
      mvp_key_sort D kn target md k cmd d.(decl_sort) by rw /mvp_orig_sort ho hcm.
    rw eos /mvp_key_sort hkc -hs.
    have hbcI := nth_error_In _ _ hbc.
    have hnp1 : Sort.is_propositional bc.(ind_sort)@[k.1.2] = false.
    { move: hnp => /forallb_forall /(_ bc hbcI). by case: Sort.is_propositional. }
    have hws : wf_sort Σ bc.(ind_sort)@[k.1.2] by rw hs; exact (mvp_wf_sort_source _ _ _ hty).
    have ht := orig_occ_typed_g_t_ag (pst:=pst) (gcc:=gcc) (hup:=hup) (hpxs:=hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg ne onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0
      ue hue k cmd hcm hcons (mvp_bcaps T k) mt hcapsA (cso:=mvp_cap_sort_okb_u) (cvx:=cvx) (hcvx:=hcvx)
      (mvp_base_in D (mvp_bkeys T) k)
      (fun b0 bc0 h => mvp_block_T_bixk_n2_body sb D kn target md ik keys univs T k cmd b0 bc0 hkb hcm h)
      (eq_sym heb) wfΣt _ _ Ξ1 d Ξ2 ind bc Ξc Ξr hfx hcap hceq eA hty ho hbc hs hcixb hinst hl eΞ hw.
    rw -hs in ht.
    refine (orig_occ_resort (hup := mvp_up_sound_ext Σt hup)
      (hc := mvp_cso_sound_u _ (hup := mvp_up_sound_ext Σt hup)) Σt wfΣt mvp_cap_sort_okb_u _ _
      (mvp_bcaps T k) k.1.2 cmd bc _ hokt hbcI hnp1 _ _ ht).
    + unfold NestedMvpBetaChain.mvp_seqb. apply/orP. left. by apply/eqb_spec.
    + exact (copy_key_sort_wf_g_ag Σ0 md wfΣ0 ue hue k cmd (mvp_bcaps T k) hcapsA _ hws).
  - intros Ξ hl hw hinv hpre. have hc := mvp_mt_original_body _ _ hb.
    have [_ [_ hor]] := mvp_indexed_capb_spec _ _ _ _ hidx b hbI.
    destruct (ind_indices b) as [|d0 ids] eqn:hi0.
    + (* index-free body: [type_Ind] on the parameters *)
      have hi : ind_indices b = [] by exact hi0.
      destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu' [_ oc']].
      have hl0 := ctx_inst_length (cf := config.default_checker_flags) (on_cindices oc'). rw hi /= in hl0.
      destruct (cstr_indices c); [|discriminate]. rw app_nil_r. constructor.
      rw -hl. apply (mvp_type_ind Ξ i _ hc); [| exact (mvp_body_sort_wf _ _ hb) |exact hw].
      transitivity (ind_indices b); [exact (mvp_original_body_indices _ _ hb)|exact hi].
    + destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
      { (* G7a: indexed body with a genuine occurrence: the result indices
           are checked in the leading prefix *)
        have hri : mvp_res_inst_cvib (mvp_late_cve mvp_ex D kn md) D kn md b c.
        { destruct hor as [h|h]; [discriminate|]. destruct (h c hcI) as [h'|h']; [lia|exact h']. }
        have [hlow hck] := andb_prop _ _ hri.
        constructor. rw (mvp_cindices_rename _ _ _ _ hb hj) -hl.
        apply (mvp_type_iind Ξ i _ _ hc); [exact (mvp_body_sort_wf _ _ hb)|exact hw|].
        change (ind_indices (nested_declaration_body _ _ _ _ _ _)) with
          (nested_body_indices (mvp_original_body D kn target md b)).
        rw (mvp_original_body_indices _ _ hb) (mvp_indices_inst _ _ hb)
          (params_tele_lift _ _ _ (mvp_indices_closed _ _ hb)).
        destruct hpre as [Ξr eΞ]. subst Ξ.
        have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
          mvp_first_occ D kn (List.rev (cstr_args c)).
        { rw List.length_rev List.length_firstn List.length_rev. lia. }
        have hlr : #|Ξr| = #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)).
        { move: hl. rw length_app /nested_map_context /map_context length_map hg. lia. }
        have hu : forallb (wf_universes Σs) c.(cstr_indices).
        { refine (ctx_inst_forallb _ _ _ _ _ _ (on_cindices oc)). intros t T0 ht.
          exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
        have ci := orig_res_inst wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hw.
        have e : #|Ξr ++ nested_map_context sw
            (List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c))))| =
          #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) + mvp_first_occ D kn (List.rev (cstr_args c)).
        { rw length_app /nested_map_context /map_context length_map hg hlr. reflexivity. }
        rw e. exact (ctx_inst_impl _ _ _ _ _ ci (fun t T h => unlift_TermTyp h)). }
      (* indexed body, no genuine occurrence: swap the source conclusion *)
      rw List.length_rev in hl.
      have eΞ := hinv ltac:(rw List.length_rev; exact hle). rw List.rev_involutive in eΞ. subst Ξ.
      constructor.
      have ht := mvp_typing_swap _ _ _ (mvp_concl_typed _ _ _ _ hb hj).
      rw mvp_params_app in ht. unfold cstr_concl in ht. cbn [nested_map_names] in ht. rw map_app in ht.
      change (nested_map_inductive sw (mkInd kn i)) with (mkInd (sw kn) i) in ht. rw mvp_swap_kn in ht.
      rw List.length_rev (mvp_cindices_rename _ _ _ _ hb hj).
      have e := nested_binders_extended (mvp_params md) #|cstr_args c|. rw mvp_params_context mvp_params_len in e.
      have hpars : map rn (mvp_params_at #|md.(ind_params)| #|cstr_args c|) = mvp_params_at #|md.(ind_params)| #|cstr_args c|.
      { rw /mvp_params_at map_map. reflexivity. }
      rw e hpars in ht. exact ht.
  - exact mvp_params_wf_target.
  - exists []. rw List.firstn_nil. reflexivity.
  - intros p d hp. destruct p; discriminate.
Qed.


Lemma mvp_original_ncc_indices_bx {wd : bool} (wfΣt : wf Σt.1) (hord : mvp_orig_orderb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hccl : mvp_caps_closedb D kn target md = true)
  (hkx : forall k cmd, In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
     {ue : option LevelSet.t & mvp_ue_ok ue (global_ext_levels Σ) /\
       mvp_cap_tel_wb ue D mvp_wx (mvp_bcaps T k) = true /\
       mvp_copy_indices_wb mvp_wx cvx ue D k cmd = true} *
     [/\ In k (mvp_bkeys T), mvp_base D kn target md k = mvp_base_in D (mvp_bkeys T) k,
        mvp_key_caps D kn target md k = mvp_bcaps T k,
        mvp_cap_sorts_okb_t mvp_cap_sort_okb_u (mvp_bcaps T k) k.1.2 cmd &
        forallb (fun bc => negb (Sort.is_propositional bc.(ind_sort)@[k.1.2])) cmd.(ind_bodies)])
  (hcaps : mvp_caps_okb D kn target md) (hdeps : mvp_deps_gokb wd D kn target md)
  i b j c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      b.(ind_indices))).
Proof.
  intros hb hj.
  destruct (All2_nth_sig _ _ _ _ _ hj (onConstructors (mvp_source_body _ _ hb))) as [cu [_ oc]].
  have hci := on_cindices oc.
  have eres : skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2) =
    map rn c.(cstr_indices).
  { cbn [snd mvp_original_constructor]. rw mvp_fields_result.
    rw skipn_all_app_eq; [by rw mvp_params_at_length|]. exact (mvp_cindices_rename _ _ _ _ hb hj). }
  rw eres.
  have [_ [_ hor]] := mvp_indexed_capb_spec _ _ _ _ hidx b (nth_error_In _ _ hb).
  destruct (ind_indices b) as [|d0 ids] eqn:hi.
  - cbn. cbn in hci. have hl := ctx_inst_length (cf := config.default_checker_flags) hci. cbn in hl.
    destruct (cstr_indices c); [apply ctx_inst_nil|discriminate].
  - rw -hi. rw -hi in hci.
    destruct (le_lt_dec #|cstr_args c| (mvp_first_occ D kn (List.rev (cstr_args c)))) as [hle|hgt]; cycle 1.
    { (* G7a: genuine occurrence in an indexed body *)
      have hri : mvp_res_inst_cvib (mvp_late_cve mvp_ex D kn md) D kn md b c.
      { destruct hor as [h|h]; [discriminate|]. destruct (h c (nth_error_In _ _ hj)) as [h'|h']; [lia|exact h']. }
      have [hlow hck] := andb_prop _ _ hri.
      have hnct := mvp_original_ncc_typed_bx wfΣt hord hsorts hccl hkx hcaps hdeps i b j c hb hj.
      have hwF := copy_nct_wf _ _ _ _ hnct ltac:(rw mvp_params_context; exact mvp_params_wf_target).
      rw mvp_params_context in hwF.
      destruct (mvp_original_fields_prefix _ _ _ _ hb hj ltac:(lia)) as [Ξr [eF hlr]].
      rw mvp_original_fields_length. rw eF in hwF |- *.
      have hg : #|List.rev (firstn (mvp_first_occ D kn (List.rev (cstr_args c))) (List.rev (cstr_args c)))| =
        mvp_first_occ D kn (List.rev (cstr_args c)).
      { rw List.length_rev List.length_firstn List.length_rev. lia. }
      rw -(List.length_rev (cstr_args c)) in hlr.
      have hu : forallb (wf_universes Σs) c.(cstr_indices).
      { refine (ctx_inst_forallb _ _ _ _ _ _ hci). intros t T0 ht.
        exact (proj1 (andb_prop _ _ (typing_wf_universes (Σ := Σs) mvp_wf_source (unlift_TermTyp ht)))). }
      have ci := orig_res_inst wfΣt _ Ξr _ _ _ i b hb hg hlr hlow hck (mvp_lead_wf_src _ _ _ _ _ hb hj) hu hwF.
      have e : #|List.rev (cstr_args c)| - mvp_first_occ D kn (List.rev (cstr_args c)) +
        mvp_first_occ D kn (List.rev (cstr_args c)) = #|cstr_args c| by rw List.length_rev; lia.
      rw e in ci. exact ci. }
    have ef := mvp_original_fields_swap _ _ _ _ hb hj hle.
    have elen : #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| = #|cstr_args c|.
    { rw -List.length_rev ef /nested_map_context. apply map_context_length. }
    rw ef elen.
    rw -(mvp_indices_fixed _ _ hb) -rn_lift_context -map_rev.
    change (map (map_decl rn) ?Γ) with (map_context rn Γ). rw -/(nested_map_context sw _).
    rw -mvp_params_app.
    refine (rename_ctx_inst sw (fun Γ t T => lift_typing typing Σs Γ (TermTyp t T))
      (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T)) _ _ _ _ _ hci).
    intros t T0 h. exact (mvp_lift_typing_swap _ _ h).
Qed.


End OrigBx.
