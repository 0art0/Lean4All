(* Distributed under the terms of the MIT license. *)
(** * Decision F stage 3 (run 65): OLD keys of the born table

    The copy field of an OLD key [k] (one of the share's [keys]) over the
    born table is [mvp_copy_field_m_sh] (base [mvp_base_in keys], view
    [mvp_view_c_sh], a fixed field read at its [mvp_fix_red_b] reduct).
    It is related ([nfv_conv]) to the generic copy field at the table base
    with the key-view ([mvp_copy_field_g], β-reduct [mvp_beta_or_b]), as
    the frozen run 15 field is to [mvp_copy_field_m] ([copy_field_conv]):
    - the bases agree when the table keys extend the share's keys;
    - [mvp_view_c_sh] and [mvp_view_ccK] keep the field target;
    - a certificate reduct is convertible ([mvp_nred_sound]).
    So the born constructor of an old key is typed by [nct_conv] from the
    generic-field form [born_ctor_typed_gb] ([born_ctor_old_typed]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnv PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpCompile NestedMvpConv NestedMvpCvLead
  NestedMvpTarget NestedMvpArgsMt NestedMvpTyping NestedMutualSyntax NestedMvpInfer NestedMvpILead NestedMvpIContainer
  NestedMvpNorm NestedMvpNctConv NestedMvpXOracle NestedMvpLateG NestedMvpBornChecks NestedMvpShare
  NestedMvpCtorTyping NestedMvpBorn NestedMvpBornTyping NestedMvpBornCtor.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_view_cc_sh_ccK Σ md K v : mvp_view_cc_sh Σ md K v = mvp_view_ccK Σ md K v.
Proof.
  induction v as [t|i args|ind ui0 ps cs ix cp|na sA sB A body IH]; cbn [mvp_view_cc_sh mvp_view_ccK];
    [reflexivity|reflexivity|reflexivity|by rw IH].
Qed.

Section BornOld.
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
Let o := #|mvp_originals D kn target md|.

Lemma mvp_view_c_sh_target u v :
  nested_field_target target u o (mvp_view_c_sh D md ik keys v) = nested_field_target target u o v.
Proof.
  rw /mvp_view_c_sh. destruct ik; [reflexivity|].
  rw mvp_view_cc_sh_ccK. exact (mvp_view_ccK_target Σ0 kn target md keys u v).
Qed.

(** The copy field of an old key, not born, is convertible to the generic
    copy field at the table base with the key-view. *)
Lemma mvp_copy_field_m_sh_conv (wfΣt : wf Σt.1) C cmd k kc q tc
  (hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k) :
  nfv_conv Σt target uabs o
    (mvp_copy_field_g target md kc (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T)) C cmd k q tc)
    (mvp_copy_field_m_sh D target md ik keys C cmd k kc #|kc| q tc).
Proof.
  rw /mvp_copy_field_g /mvp_copy_field_m_sh hbase.
  destruct (mvp_classify _ _ _ _ _ _); try exact (nfv_conv_refl _ _ _ _ _).
  intros Γ s. rw mvp_view_c_sh_target (mvp_view_ccK_target Σ0 kn target md) !mvp_view_of_term_target /mvp_fix_red_b /mvp_beta_or_b.
  destruct mvp_ssw; [destruct (mvp_up_ref target _); [exact (fun ht => mvp_nc_refl Σt ht)|]|].
  all: rw /mvp_fix_red /mvp_beta_or.
  all: destruct (mvp_beta target _); [exact (fun ht => mvp_nc_refl Σt ht)|].
  all: destruct (mvp_ftcert _) as [cc|]; [|exact (fun ht => mvp_nc_refl Σt ht)].
  all: destruct (mvp_nred (nfl := mvp_ft_nfl) _ cc _) as [t'|] eqn:e; [|exact (fun ht => mvp_nc_refl Σt ht)].
  all: intros ht; refine (mvp_nred_sound _ Σt wfΣt _ cc Γ _ _ _ ht e).
  all: intros kk d hl; exact (extends_lookup _ _ _ _ wfΣt (nested_arities_extends Σ target mt) hl).
Qed.

(** The same with the born override: a born field is the same reference. *)
Lemma mvp_copy_field_b_old_conv (wfΣt : wf Σt.1) C cmd k kc Tc q tc
  (hold : existsb (fun k0 => k == k0) keys = true)
  (hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k) :
  nfv_conv Σt target uabs o
    (mvp_copy_field_gb target md kc (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
       (mvp_born_fb Σ0 target md T C cmd k kc Tc) C cmd k q tc)
    (mvp_copy_field_b D target md ik keys T C cmd k kc Tc q tc).
Proof.
  rw /mvp_copy_field_b /mvp_copy_field_gb /mvp_born_fb.
  destruct (mvp_born_at _ _ _ _ _ _ _ _ _ _ _) as [[[[T' ind'] k'] idx]|]; [exact (nfv_conv_refl _ _ _ _ _)|].
  rw hold. exact (mvp_copy_field_m_sh_conv wfΣt C cmd k kc q tc hbase).
Qed.

Lemma mvp_existsb_key_in k (K : list mvp_key) : existsb (fun k0 => k == k0) K = true -> In k K.
Proof.
  move/existsb_exists => [k0 [hin he]]. apply eqb_eq in he. by subst k0.
Qed.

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

Local Abbreviation kcT k := (mvp_bcaps T k).

(** The born constructor of an OLD key (the table keys extend the share's
    keys). *)
Theorem born_ctor_old_typed (wfΣt : wf Σt.1) ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  (hpre : exists E, mvp_bkeys T = keys ++ E)
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T)) (hold : existsb (fun k0 => k == k0) keys = true)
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
  have hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k.
  { destruct hpre as [E ->]. symmetry. exact (mvp_base_in_app D keys E k (mvp_existsb_key_in k keys hold)). }
  have hg := born_ctor_typed_gb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0
    hcpsa wfΣt ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj.
  refine (nct_conv Σt wfΣt _ _ _ _ _ _ _ hg _ _ _ _ _).
  - cbn [snd mvp_copy_constructor_b]. apply ncv_rel_prepend, ncv_rel_mvp_fields. intros q t.
    exact (mvp_copy_field_b_old_conv wfΣt k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) q t hold hbase).
  - rw (mvp_params_context md hpa). exact (mvp_params_wf_target Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0).
  - apply PCUICContextConversionTyp.conv_ctx_refl. rw (mvp_params_context md hpa).
    exact (mvp_params_wf_target Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0).
Qed.

(** Every key of the table, old or new. *)
Theorem born_ctor_any_typed (wfΣt : wf Σt.1) ue (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (hkey : forall k' cmd' b0 bc', In k' (mvp_bkeys T) -> mvp_container D k' = Some cmd' ->
     nth_error cmd'.(ind_bodies) b0 = Some bc' ->
     {ue' : option LevelSet.t & mvp_ue_ok ue' (global_ext_levels Σ) /\
     consistent_instance_ext Σ cmd'.(ind_universes) k'.1.2 /\
     mvp_args_capb_mt ue' D target md mt (kcT k') k' cmd' = true /\
     mvp_copy_ix_wb mvp_wx cvx ue' D k' bc' /\ wf_sort Σ bc'.(ind_sort)@[k'.1.2]})
  (hpre : exists E, mvp_bkeys T = keys ++ E)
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
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  destruct (existsb (fun k0 => k == k0) keys) eqn:hold.
  - exact (born_ctor_old_typed wfΣt ue hue hkey hpre k cmd hico hcm hcons hargs hk hold hcl hall hctors hrfb hrs hro hlead
      hcix hbk hs2k hassum b0 bc j c hb hj).
  - exact (born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI
      hblk hpa hidx hcps0 hcpsa wfΣt ue hue hkey k cmd hico hcm hcons hargs hk hold hcl hall hctors hrfb hrs hro hlead
      hcix hbk hs2k hassum b0 bc j c hb hj).
Qed.

End BornOld.
