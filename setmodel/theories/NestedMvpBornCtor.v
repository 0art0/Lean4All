(* Distributed under the terms of the MIT license. *)
(** * Decision F stage 3 (run 64): typing of a born copy constructor

    The copy constructor [mvp_copy_constructor_b] of a NEW key [k] of the
    born table [T] (not an old key) is typed in the generic block at
    [cps := mvp_copies_T ik keys T], from [copy_ncc_typed_gen]
    ([NestedMvpCtorTyping]) with
    - the born override [fb := mvp_born_fb] (born fields are references to
      born copies, typed by [born_field_typed]);
    - the SHORTENED lead [min (mvp_slead ..) (mvp_born_first ..)]
      (coordinator decision (a), checked by [mvp_born_leadb]);
    - the born reduct check [mvp_born_redb] (coordinator decision (b)),
      which turns the born copy field into the generic one
      ([mvp_copy_field_b_gb']);
    - the born recursive-field check [mvp_rec_ctors_okb_b]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpLateG NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornLeadX NestedMvpBornTyping NestedMvpBornFields
  NestedMvpXOracle NestedMvpBetaX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma alli_nth_spec {A} (p : nat -> A -> bool) n l i x :
  alli p n l -> nth_error l i = Some x -> p (n + i) x.
Proof.
  induction l as [|y l IH] in n, i |- *; cbn; [by destruct i|].
  move/andP => [hy hl]. destruct i as [|i]; cbn.
  - intros [= <-]. by rewrite Nat.add_0_r.
  - intros h. rewrite -Nat.add_succ_comm. exact (IH _ _ hl h).
Qed.

Section First.
Context {ft : mvp_ftab} {hxf : mvp_hxf}.
Context (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (T : mvp_btab)
  (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context).
Local Notation bat := (mvp_born_at Σ target md T C cmd k kc Tc).

Lemma mvp_born_first_lt q F i d : nth_error F i = Some d ->
  i < mvp_born_first Σ target md T C cmd k kc Tc q F -> bat (q + i) d.(decl_type) = None.
Proof.
  induction F as [|d0 F IH] in q, i |- *; cbn; [by destruct i|].
  destruct (bat q d0.(decl_type)) eqn:e; [intros _ h; lia|].
  destruct i as [|i]; cbn.
  - intros [= <-] _. by rewrite Nat.add_0_r.
  - intros h hl. rewrite -Nat.add_succ_comm. apply (IH (S q) i h). lia.
Qed.

Lemma mvp_born_fields_okb_nth q F i d v : mvp_born_fields_okb Σ target md T C cmd k kc Tc q F ->
  nth_error F i = Some d -> bat (q + i) d.(decl_type) = Some v ->
  mvp_born_fieldb Σ target md T C cmd k kc Tc (q + i) d.
Proof.
  induction F as [|d0 F IH] in q, i |- *; cbn; [by destruct i|].
  move/andP => [h0 hF]. destruct i as [|i]; cbn.
  - intros [= <-]. rewrite Nat.add_0_r => e. by rewrite e in h0.
  - intros h e. rewrite -Nat.add_succ_comm. apply (IH (S q) i hF h). by rewrite Nat.add_succ_comm.
Qed.

Lemma mvp_rec_fields_okb_b_nth q F i d : mvp_rec_fields_okb_b Σ target md T C cmd k kc Tc q F ->
  nth_error F i = Some d ->
  (if mvp_rec_field_oldb C cmd (q + i) d.(decl_type) then true
   else mvp_born_fieldb Σ target md T C cmd k kc Tc (q + i) d).
Proof.
  induction F as [|d0 F IH] in q, i |- *; cbn; [by destruct i|].
  move/andP => [h0 hF]. destruct i as [|i]; cbn.
  - intros [= <-]. by rewrite Nat.add_0_r.
  - intros h. rewrite -Nat.add_succ_comm. exact (IH (S q) i hF h).
Qed.
End First.

Section BornCtor.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Context (ik keys : list mvp_key) (T : mvp_btab).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
(* Run 117 (T3 / D116-3): the conversion oracle of the index test is a
   parameter, with its soundness [mvp_cvx_sound] (NestedMvpCtorTyping.v);
   both implicit, the instance [mvp_copy_cv D] being found by a hint. *)
Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.
(* Run 118 (D117-2), run 119: likewise the instance check of the lead
   check, sound ([hlic]) and at least as strong as the gate's
   [mvp_lead_cvic (mvp_copy_cvy D) D] ([hlic_of]); implicit, the instances
   at [mvp_lead_cvic cvl D] being found by hints. *)
Context {lic : context -> list term -> context -> bool} {hlic : mvp_lic_sound Σ0 lic}
  {hlic_of : mvp_lic_le D lic}.
(* Run 119 (D118-4, D118-6): the lead check is an abstract instance check
   [lic] and the late-field check an abstract sort check [lsc]
   (NestedMvpLateG.v), each sound and at least as strong as the gate's;
   the born lead check is read in the form [mvp_born_ctorsb_x lic lsc]
   (NestedMvpBornLeadX.v), implied by the gate's [mvp_born_ctorsb]. *)
Context {lsc : context -> term -> Sort.t -> bool} {hlsc : mvp_lsc_sound Σ0 lsc}
  {hlsc_of : mvp_lsc_le D lsc}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies D kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).

(** The copy field of a new key over the table is the generic copy field
    with the born override, when the born reduct of a fixed NON-born field
    is the generic one (the born fields do not read it). *)
Lemma mvp_copy_field_b_gb' C cmd k kc Tc q tc
  (hnew : existsb (fun k0 => k == k0) keys = false)
  (hred : mvp_born_at D target md T C cmd k kc Tc q tc = None ->
     mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc = mk_fixed ->
     mvp_born_red D target k q tc = mvp_beta_or_b target mvp_ssw (subst (List.rev k.2) q (subst_instance k.1.2 tc))) :
  mvp_copy_field_b D target md ik keys T C cmd k kc Tc q tc =
  mvp_copy_field_gb target md kc (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
    (mvp_born_fb Σ0 target md T C cmd k kc Tc) C cmd k q tc.
Proof.
  rewrite /mvp_copy_field_b /mvp_copy_field_gb /mvp_born_fb.
  destruct (mvp_born_at _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|] eqn:e; [reflexivity|].
  rewrite hnew. exact (mvp_copy_field_K_g Σ0 target md T C cmd k kc q tc (hred eq_refl)).
Qed.

Lemma mvp_copy_sorts_sh_types C cmd k kc q (L : context) :
  map decl_type (mvp_copy_sorts_sh target C cmd k kc q L) = map decl_type L.
Proof. induction L as [|d L IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Local Notation kcT k := (mvp_bcaps T k).

(** Run 65: the born constructor typing in the generic-field form (the
    copy field over the table is the generic copy field with the born
    override), for ANY key of the table, old or new: the lead, the
    born fields and the recursive fields are checked for every key. *)
(** Run 119 (T3 / D118-2, first half): the same theorem with the β
    alternatives of the key check read in a REFERENCE block [mtb] whose
    bodies agree with the bodies of the generated block [mt] on sorts and
    indices ([hmtb]); [born_ctor_typed_gb] below is the instance at the
    old compiled block ([mvp_beta_alt_mt_eq] is a conversion), and the
    instance [mtb := mt] (trivial agreement) reads the born block. *)
(** Run 121 (T3, D120-3, step b): the theorem over an abstract field-domain
    list [L] with its invariant [G] (as [copy_ncc_typed_genl],
    NestedMvpCtorTyping.v), the key check read as its two consequences
    [hbfree0], [hbc] and the born lead check without its first conjunct
    ([mvp_born_leadb_x2], NestedMvpBornFields.v).  [born_ctor_typed_gb_mt]
    below, statement unchanged, is the instance at the former list with
    [G := copy_nb fb]; the instance at the born-aware list
    [mvp_beta_fdl_b], where a β-field may follow a born field, is
    [born_ctor_typed_gb_mtb] (NestedMvpBornCtorB.v). *)
(** Run 122 (T2, class c6): the theorem reads the β-field test over an
    abstract open-argument oracle [xo] ([mvp_beta_fieldb_x],
    NestedMvpBetaX.v) with its soundness [mvp_xo_sound]
    (NestedMvpCtorTyping.v); [born_ctor_typed_gb_mtl], statement
    unchanged, is the instance at the gate's oracle. *)
Theorem born_ctor_typed_gb_mtlx {xo : list term -> term -> term -> bool}
  (hxo : mvp_xo_sound Σ0 kn target md cps xo) (wfΣt : wf Σt.1)
  (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
     ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) ×
       (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hcl : mvp_born_closedb D target md T) (hall : mvp_born_allb D target md T)
  (hrfb : mvp_rec_ctors_okb_b D target md T k (kcT k) cmd)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c)
  (L : context -> list term) (G : context -> Prop)
  (hLlen : forall Ξ1 : context, #|L Ξ1| = #|Ξ1|)
  (hGL : forall (Ξ1 : context) d, G (Ξ1 ++ [d]) -> G Ξ1 × ∑ e, (L (Ξ1 ++ [d]) = e :: L Ξ1) ×
     (closedn 0 e -> (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) #|Ξ1| d.(decl_type) = None) ×
        (e = mvp_beta_fdom target k #|Ξ1| d)))
  (hbfree0 : mvp_beta_idx_okb_y D target true (Some []) k cmd = true \/ mvp_blead_gb lic target k cmd = true)
  (hbc : forall Ξ1 d Ξ2, List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta_fieldb_x xo ue D target md (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some (L Ξ1)) #|kcT k|
       (mvp_cap_doms (kcT k)) k #|Ξ1| d /\
     (no_ind_occ k.1.1 d.(decl_type) -> mvp_is_betab target k #|Ξ1| d = false ->
      negb (mvp_no_betab target k 0 Ξ1) -> mvp_late_lt_g lsc ue D target cmd k (List.rev c.(cstr_args)) #|Ξ1| d))
  (hb2 : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c)
  (hGb : forall (Ξ1 : context) d Ξ2 t', List.rev c.(cstr_args) = Ξ1 ++ d :: Ξ2 ->
     mvp_beta target (subst (List.rev k.2) #|Ξ1| d.(decl_type)@[k.1.2]) = Some t' -> G Ξ1) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend (kcT k)
       (mvp_fields (mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
          (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) k.1.1 cmd k) 0
       (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kcT k| + q) ++ mvp_cap_args #|kcT k| q ++ mvp_copy_cindices k c q))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hfo : mvp_born_fields_okb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) 0 (List.rev c.(cstr_args)).
  { move: hall => /forallb_forall /(_ k hk). rewrite hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  have hrf1 := proj1 (mvp_ctors_allb_spec cmd _) hrfb bc c hbI hcI. cbn beta in hrf1.
  rewrite /mvp_born_leadb_x2 in hb2. cbv zeta in hb2.
  set (A := List.rev c.(cstr_args)) in *.
  set (fb := mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A).
  have hfbN : forall q t, fb q t = None <-> mvp_born_at D target md T k.1.1 cmd k (kcT k) A q t = None.
  { intros q t. rewrite /fb /mvp_born_fb. destruct mvp_born_at as [[[[? ?] ?] ?]|]; split; intros h; try discriminate; reflexivity. }
  set (gs := mvp_slead target mvp_ssw k 0 A) in *.
  set (gb := mvp_born_first D target md T k.1.1 cmd k (kcT k) A 0 A) in *.
  refine (copy_ncc_typed_genlx Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs
    mtb hmtb (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
    (mvp_view_ccK_target Σ0 kn target md (mvp_bkeys T))
    (fun b0 bc hb => mvp_block_T_body D kn target md univs ik keys T k cmd b0 bc hk hcm hb)
    hxo wfΣt hrs hro hlead hcix hbfree0 hs2k hassum b0 bc j c hb hj (Nat.min gs gb) fb (fun _ => True) L G hLlen hGL hbc
    (Nat.le_min_l _ _) _ _ _ _ hGb _).
  - (* the lead checks at the shortened lead *)
    intros hlt. change (Nat.min gs gb < gs) in hlt. have hgb : gb < gs by lia.
    have -> : Nat.min gs gb = gb by lia.
    rewrite (proj2 (Nat.leb_gt _ _) hgb) in hb2. move/andP: hb2 => [hfr _].
    move/orP: hfr => [hfr|hbl].
    + have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
      { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
      have hfree : mvp_index_free cmd.
      { apply mvp_index_free_of. apply forallb_forall => cb hcb. by rewrite (hind cb hcb). }
      have hci : c.(cstr_indices) = [].
      { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
      split; [intros; apply mvp_lead_fieldb_g_free; [intros; apply (mvp_lic_le_nil D lic hlic_of)|exact hfree|exact hind]|].
      rewrite hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
    + have [h1 h2] := mvp_lead_ctorb_at_g_spec _ k.1.1 cmd gb bc c
          hbl. split; [exact h1|exact h2].
  - (* the late fields after the shortened lead *)
    intros hlt Ξ1 d Ξ2 eA hno hfb hnb hgt. rewrite -/A in eA. change (Nat.min gs gb < gs) in hlt. have hgb : gb < gs by lia.
    have eg : Nat.min gs gb = gb by lia.
    rewrite eg in hgt |- *. cbv zeta.
    rewrite (proj2 (Nat.leb_gt _ _) hgb) in hb2. move/andP: hb2 => [_ hl2].
    have hn : nth_error A #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    have := alli_nth_spec _ _ _ _ _ hl2 hn. rewrite Nat.add_0_l. cbv beta.
    rewrite (proj2 (Nat.leb_gt _ _) hgt) hno /mvp_born_betaf hnb (proj1 (hfbN _ _) hfb) /=. exact.
  - (* the recursive fields that are not born *)
    intros q d hn hno hfb hfx.
    have := mvp_rec_fields_okb_b_nth _ _ _ _ _ _ _ _ _ 0 A q d hrf1 hn. rewrite Nat.add_0_l /mvp_rec_field_oldb hno hfx /=.
    move/andP => [/andP [hix _] _]. move: hix => /mvp_born_ixb_some. by rewrite (proj1 (hfbN _ _) hfb).
  - (* the born fields are after the lead *)
    intros Ξ1 d Ξ2 v eA hv. rewrite -/A in eA.
    have hn : nth_error A #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    destruct (Nat.lt_ge_cases #|Ξ1| gb) as [hlt|hge]; [|lia].
    have := mvp_born_first_lt _ _ _ _ _ _ _ _ _ 0 A _ d hn hlt. rewrite Nat.add_0_l.
    move/(proj2 (hfbN _ _)). congruence.
  - (* the born fields are typed *)
    intros Ξ1 d Ξ2 v Ξc eA hv hl hw hinv. rewrite -/A in eA.
    have hn : nth_error A #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    move: hv. rewrite {1}/fb /mvp_born_fb.
    destruct (mvp_born_at _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|] eqn:hat; [|discriminate].
    intros [= <-].
    have hfd := mvp_born_fields_okb_nth _ _ _ _ _ _ _ _ _ 0 A #|Ξ1| d _ hfo hn hat.
    exact (born_field_typed Σ0 kn target md ik keys T wfΣ0 hud onI hpa ue hue hkey k cmd bc c #|Ξ1| d T' ind' k' idx
      hcl hk hcm hbI hcI hn hat hfd fb (fun _ => True) Ξ1 Ξc eq_refl hl
      (fun j0 hj0 => ltac:(change (nth_error A j0 = nth_error Ξ1 j0); rewrite eA nth_error_app1 //)) (fun _ _ => I)
      (fun j0 dj _ hN => proj2 (hfbN _ _) hN) hw hinv).
Qed.

(** The instance at the gate's open-argument oracle: the statement of
    runs 121 and before. *)
Definition born_ctor_typed_gb_mtl (wfΣt : wf Σt.1) mtb hmtb ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) :=
  born_ctor_typed_gb_mtlx (xo := mvp_xoko D ue)
    (mvp_xoko_sound Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue) wfΣt mtb hmtb ue hue.


Theorem born_ctor_typed_gb_mt (wfΣt : wf Σt.1)
  (mtb : mutual_inductive_body)
  (hmtb : forall i b, nth_error mtb.(ind_bodies) i = Some b ->
     ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) ×
       (b'.(ind_indices) = b.(ind_indices)))
  ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hcl : mvp_born_closedb D target md T) (hall : mvp_born_allb D target md T)
  (hctors : mvp_born_ctorsb_x lic lsc D target md keys T)
  (hrfb : mvp_rec_ctors_okb_b D target md T k (kcT k) cmd)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some []) #|kcT k|
     (mvp_cap_doms (kcT k)) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend (kcT k)
       (mvp_fields (mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
          (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) k.1.1 cmd k) 0
       (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kcT k| + q) ++ mvp_cap_args #|kcT k| q ++ mvp_copy_cindices k c q))).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hck : mvp_born_leadb_x lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
    (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  { move: hctors => /forallb_forall /(_ k hk). rewrite hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  move/andP: hck => [hlb _].
  have [hbf hbfree0] := mvp_beta_key_okb_wylx_g_inv _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  have hbc0 := proj1 (mvp_ctors_allb_spec cmd _) hbf bc c hbI hcI.
  move: hlb. rewrite mvp_born_leadb_x_eq => /andP [hb1 hb2].
  set (A := List.rev c.(cstr_args)) in *.
  set (fb := mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A).
  have hfbN : forall q t, fb q t = None <-> mvp_born_at D target md T k.1.1 cmd k (kcT k) A q t = None.
  { intros q t. rewrite /fb /mvp_born_fb. destruct mvp_born_at as [[[[? ?] ?] ?]|]; split; intros h; try discriminate; reflexivity. }
  set (gb := mvp_born_first D target md T k.1.1 cmd k (kcT k) A 0 A) in *.
  refine (born_ctor_typed_gb_mtl wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hrfb hrs hro hlead hcix
    hs2k hassum b0 bc j c hb hj (fun Ξ1 => mvp_beta_fdl target k 0 Ξ1 []) (copy_nb fb) _ _ hbfree0 _ hb2 _).
  - intros Ξ1. rewrite mvp_beta_fdl_length /=. lia.
  - intros Ξ1 d h. destruct (copy_nb_snoc fb Ξ1 d h) as [h1 h2]. split; [exact h1|].
    exists (mvp_beta_fdom target k #|Ξ1| d). split; [by rewrite mvp_beta_fdl_snoc|]. intros _. split; [exact h2|reflexivity].
  - intros Ξ1 d Ξ2 eA.
    exact (mvp_beta_fieldsb_wl_spec ue D target md _ (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) #|kcT k|
      (mvp_cap_doms (kcT k)) k _ (Some []) false 0 hbc0 Ξ1 d Ξ2 eA).
  - (* no born field before a β-field *)
    intros Ξ1 d Ξ2 t' eA hbt j0 dj hj0. rewrite -/A in eA.
    have hn : nth_error A #|Ξ1| = Some d by rewrite eA nth_error_app2 // Nat.sub_diag.
    have := alli_nth_spec _ _ _ _ _ hb1 hn. rewrite Nat.add_0_l. cbv beta.
    rewrite /mvp_born_betaf hbt /= orbF. move/Nat.leb_le => hle.
    have hjl := nth_error_Some_length hj0.
    have hjA : nth_error A j0 = Some dj by rewrite eA nth_error_app1 //.
    have hjgb : j0 < gb by lia.
    apply (proj2 (hfbN _ _)). have := mvp_born_first_lt _ _ _ _ _ _ _ _ _ 0 A j0 dj hjA hjgb. by rewrite Nat.add_0_l.
Qed.

(** Run 65 statement, unchanged: the instance at the old compiled block. *)
Theorem born_ctor_typed_gb (wfΣt : wf Σt.1) ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T))
  (hcl : mvp_born_closedb D target md T) (hall : mvp_born_allb D target md T)
  (hctors : mvp_born_ctorsb_x lic lsc D target md keys T)
  (hrfb : mvp_rec_ctors_okb_b D target md T k (kcT k) cmd)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt ue D target md kn (kcT k) k cmd) (Some []) #|kcT k|
     (mvp_cap_doms (kcT k)) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (nested_parameters_prepend (kcT k)
       (mvp_fields (mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
          (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) k.1.1 cmd k) 0
       (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
       (fun q => mvp_params_at (mvp_npars md) (#|kcT k| + q) ++ mvp_cap_args #|kcT k| q ++ mvp_copy_cindices k c q))).
Proof.
  exact (born_ctor_typed_gb_mt wfΣt (mvp_compile D kn target md) (mvp_mt_old_body Σ0 kn target md cps hcpsa)
    ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk hs2k hassum
    b0 bc j c hb hj).
Qed.

(** The born constructor lemma. *)
Theorem born_ctor_typed (wfΣt : wf Σt.1) ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T)) (hnew : existsb (fun k0 => k == k0) keys = false)
  (hcl : mvp_born_closedb D target md T) (hall : mvp_born_allb D target md T)
  (hctors : mvp_born_ctorsb_x lic lsc D target md keys T)
  (hrfb : mvp_rec_ctors_okb_b D target md T k (kcT k) cmd)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_wylx_g lic lsc ue D target md (mvp_beta_alt ue D target md kn (kcT k) k cmd) (Some []) #|kcT k|
     (mvp_cap_doms (kcT k)) k cmd = true)
  (hs2k : mvp_s2_key_okb D target mvp_ssw k cmd = true)
  (hassum : forall bc c, In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) -> forallb is_assumption c.(cstr_args))
  b0 bc j c (hb : nth_error cmd.(ind_bodies) b0 = Some bc) (hj : nth_error bc.(ind_ctors) j = Some c) :
  nested_constructor_typed Σt target uabs #|mvp_originals D kn target md|
    (#|md.(ind_bodies)| + (mvp_base_in D (mvp_bkeys T) k + b0))
    (mvp_cap_sort (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2])
    (nested_binders_context (mvp_params md))
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hck : mvp_born_leadb_x lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
    (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  { move: hctors => /forallb_forall /(_ k hk). rewrite hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  rewrite hnew /= in hck. move/andP: hck => [_ hred].
  set (A := List.rev c.(cstr_args)) in *.
  have ety : map decl_type (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) =
    map decl_type A.
  { rewrite mvp_copy_sorts_sh_types. rewrite /mvp_inst_sorts map_rev map_map /=. by rewrite map_rev. }
  have hfe : forall i d, nth_error A i = Some d ->
    mvp_copy_field_b D target md ik keys T k.1.1 cmd k (kcT k) A (0 + i) d.(decl_type) =
    mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
      (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A) k.1.1 cmd k (0 + i) d.(decl_type).
  { intros i d hd. apply mvp_copy_field_b_gb'; [exact hnew|]. intros hn hfx.
    have := alli_nth_spec _ _ _ _ _ hred hd. rewrite /mvp_born_redb hfx hn. intros h. exact (eqb_eq _ _ h). }
  cbn [snd mvp_copy_constructor_b].
  rewrite (mvp_fields_ext_types _ _ _ A _ 0 ety hfe).
  exact (born_ctor_typed_gb wfΣt ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk
    hs2k hassum b0 bc j c hb hj).
Qed.

End BornCtor.
