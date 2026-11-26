(* Distributed under the terms of the MIT license. *)
(** * Run 121 (T3, D120-3, step b): typing of a born copy constructor whose
    β-fields may follow born fields

    [born_ctor_typed_gb_mtb] is [born_ctor_typed_gb_mt]
    (NestedMvpBornCtor.v) with
    - the key check [mvp_beta_key_okb_gb] (NestedMvpBornFields.v): the
      β-field test over the born-aware field-domain list [mvp_beta_fdl_b],
      at the born view [mvp_born_fb] of each constructor;
    - the lead check [mvp_born_ctorsb_xb]: [mvp_born_ctorsb_x] without its
      first conjunct "no born field before a β-field".
    It is the instance of [born_ctor_typed_gb_mtl] at the born-aware list
    with the trivial invariant.  The section context is that of
    NestedMvpBornCtor.v.  Nothing here is called by a gate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpLateG NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornLeadX NestedMvpBornTyping NestedMvpBornFields NestedMvpBornCtor
  NestedMvpXOracle NestedMvpBetaX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornCtorB.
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

Local Notation kcT k := (mvp_bcaps T k).

(** Run 122 (T2, class c6): the theorem over an abstract open-argument
    oracle [xo] with its soundness [mvp_xo_sound]; the key check is
    [mvp_beta_key_okb_gbx xo].  [born_ctor_typed_gb_mtb] below, statement
    unchanged, is the instance at the gate's oracle. *)
Theorem born_ctor_typed_gb_mtbx {xo : list term -> term -> term -> bool}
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
  (hctors : mvp_born_ctorsb_xb lic lsc D target md keys T)
  (hrfb : mvp_rec_ctors_okb_b D target md T k (kcT k) cmd)
  (hrs : mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) = true) (hro : mvp_order_gb lsc ue D target k.1.1 k cmd = true)
  (hlead : mvp_copy_lead_gb lic k.1.1 cmd) (hcix : mvp_copy_indices_wb mvp_wx cvx ue D k cmd)
  (hbk : mvp_beta_key_okb_gbx ue D target md xo lic lsc (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k))
     (mvp_beta_alt_mt ue D target md mtb (kcT k) k cmd) (Some []) #|kcT k| (mvp_cap_doms (kcT k)) k cmd = true)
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
  have hck : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
    (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  { move: hctors => /forallb_forall /(_ k hk). rewrite hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  move/andP: hck => [hb2 _].
  have [hbfree0 hbc] := mvp_beta_key_okb_gbx_hbc _ _ _ _ _ _ _ _ _ _ _ _ _ hbk.
  refine (born_ctor_typed_gb_mtlx (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of)
    (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hxo wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hrfb hrs hro hlead hcix
    hs2k hassum b0 bc j c hb hj
    (fun Ξ1 => mvp_beta_fdl_b target k (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 Ξ1 [])
    (fun _ => True) _ _ hbfree0 (hbc bc c hbI hcI) hb2 (fun _ _ _ _ _ _ => I)).
  - intros Ξ1. exact (@mvp_beta_fdl_b_len0 orc hxf Σ0 kn target md ue k cmd (kcT k) mt 0 _ Ξ1).
  - apply mvp_beta_fdl_b_gl.
Qed.

Definition born_ctor_typed_gb_mtb (wfΣt : wf Σt.1) mtb hmtb ue (hue : mvp_ue_ok ue (global_ext_levels Σ)) :=
  born_ctor_typed_gb_mtbx (xo := mvp_xoko D ue)
    (mvp_xoko_sound Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue) wfΣt mtb hmtb ue hue.

End BornCtorB.
