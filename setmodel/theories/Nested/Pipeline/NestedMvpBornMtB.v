(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpLateG.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFields MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor.
Require MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpBetaX Stdlib.ssr.ssreflect.
Require Stdlib.ssr.ssrbool.

Module NestedMvpBornCtorB.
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
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpLateG MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornFields MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornCtor MetaRocq.SetModel.Nested.NestedMvpXOracle MetaRocq.SetModel.Nested.NestedMvpBetaX.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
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

Local Abbreviation kcT k := (mvp_bcaps T k).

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
  { move: hctors => /forallb_forall /(_ k hk). rw hcm.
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
End NestedMvpBornCtorB.

(* ---- run 212: host file NestedMvpBornMtB.v ---- *)
(** * Run 122 (T1): the consumer theorems of the born table where a β-field
    may follow a born field

    Run 121 proved the generic-field form [born_ctor_typed_gb_mtb]
    (NestedMvpBornCtorB.v): the born constructor typing with the key check
    [mvp_beta_key_okb_gb] (the β-field test over the born-aware
    field-domain list, NestedMvpBornFields.v) and the lead check
    [mvp_born_ctorsb_xb] ([mvp_born_ctorsb_x] without its first conjunct
    "no β-field after the first born field").  Here the table forms follow,
    with the proofs of NestedMvpBornMt.v: [born_ctor_typed_mtb] (new key),
    [born_ctor_old_typed_mtb] (old key), [born_ctor_any_typed_mtb],
    [born_ctor_idx_gb_mtb], [born_ctor_idx_any_mtb].  The index theorem
    reads the lead alternative of the key check only
    ([copy_slead_instd], NestedMvpCtorTyping.v) and the second part of
    the lead check.

    Nothing here is wired into the gate.  No new hypothesis, no fuel. *)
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
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt
  NestedMvpBornMt NestedMvpBornFields.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX NestedMvpBornMtB.NestedMvpBornCtorB.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle NestedMvpBetaX.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornMtB.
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
   the born lead check is read in the form [mvp_born_ctorsb_xb lic lsc]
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
(* Run 122 (T2, class c6): the open-argument oracle of the β-field test is
   a parameter [xo] with its soundness [mvp_xo_sound]
   (NestedMvpCtorTyping.v); the key check is [mvp_beta_key_okb_gbx xo]
   (NestedMvpBornFields.v).  The gate's oracle is the instance
   [mvp_xoko_sound], the subset-selection oracle [mvp_xoko_x_sound]
   (NestedMvpXOracleSTyp.v). *)
Context {xo : list term -> term -> term -> bool} (hxo : mvp_xo_sound Σ0 kn target md cps xo).

Local Abbreviation kcT k := (mvp_bcaps T k).

Local Abbreviation born_gb_view k cmd c :=
  (nested_parameters_prepend (kcT k)
     (mvp_fields (mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
        (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) k.1.1 cmd k) 0
     (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))))
     (fun q => mvp_params_at (mvp_npars md) (#|kcT k| + q) ++ mvp_cap_args #|kcT k| q ++ mvp_copy_cindices k c q))).

Theorem born_ctor_typed_mtb (wfΣt : wf Σt.1)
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
  (hk : In k (mvp_bkeys T)) (hnew : existsb (fun k0 => k == k0) keys = false)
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
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hck : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
    (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  { move: hctors => /forallb_forall /(_ k hk). rw hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  rw hnew /= in hck. move/andP: hck => [_ hred].
  set (A := List.rev c.(cstr_args)) in *.
  have ety : map decl_type (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) =
    map decl_type A.
  { rw mvp_copy_sorts_sh_types. rw /mvp_inst_sorts map_rev map_map /=. by rw map_rev. }
  have hfe : forall i d, nth_error A i = Some d ->
    mvp_copy_field_b D target md ik keys T k.1.1 cmd k (kcT k) A (0 + i) d.(decl_type) =
    mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
      (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A) k.1.1 cmd k (0 + i) d.(decl_type).
  { intros i d hd. apply mvp_copy_field_b_gb'; [exact hnew|]. intros hn hfx.
    have := alli_nth_spec _ _ _ _ _ hred hd. rw /mvp_born_redb hfx hn. intros h. exact (eqb_eq _ _ h). }
  cbn [snd mvp_copy_constructor_b].
  rw (mvp_fields_ext_types _ _ _ A _ 0 ety hfe).
  exact (born_ctor_typed_gb_mtbx (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hxo
    wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk
    hs2k hassum b0 bc j c hb hj).
Qed.

Theorem born_ctor_old_typed_mtb (wfΣt : wf Σt.1)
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
  (hpre : exists E, mvp_bkeys T = keys ++ E)
  k cmd (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (hargs : mvp_args_capb_mt ue D target md mt (kcT k) k cmd = true)
  (hk : In k (mvp_bkeys T)) (hold : existsb (fun k0 => k == k0) keys = true)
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
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  have hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k.
  { destruct hpre as [E ->]. symmetry. exact (mvp_base_in_app D keys E k (mvp_existsb_key_in k keys hold)). }
  have hg := born_ctor_typed_gb_mtbx (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hxo
    wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj.
  refine (nct_conv Σt wfΣt _ _ _ _ _ _ _ hg _ _ _ _ _).
  - cbn [snd mvp_copy_constructor_b]. apply ncv_rel_prepend, ncv_rel_mvp_fields. intros q t.
    exact (mvp_copy_field_b_old_conv Σ0 kn target md ik keys T wfΣt k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) q t hold hbase).
  - rw (mvp_params_context md hpa). exact (mvp_params_wf_target Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0).
  - apply PCUICContextConversionTyp.conv_ctx_refl. rw (mvp_params_context md hpa).
    exact (mvp_params_wf_target Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0).
Qed.

Theorem born_ctor_any_typed_mtb (wfΣt : wf Σt.1)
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
  (hpre : exists E, mvp_bkeys T = keys ++ E)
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
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2.
Proof.
  destruct (existsb (fun k0 => k == k0) keys) eqn:hold.
  - exact (born_ctor_old_typed_mtb wfΣt mtb hmtb ue hue hkey hpre k cmd hico hcm hcons hargs hk hold hcl hall hctors hrfb hrs hro hlead
      hcix hbk hs2k hassum b0 bc j c hb hj).
  - exact (born_ctor_typed_mtb wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hold hcl hall hctors hrfb hrs hro hlead
      hcix hbk hs2k hassum b0 bc j c hb hj).
Qed.

Theorem born_ctor_idx_gb_mtb (wfΣt : wf Σt.1)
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
  mvp_ncc_idx Σt target uabs o (nested_binders_context (mvp_params md)) #|mvp_params md|
    (born_gb_view k cmd c) (nested_binders_context (kcT k ++ mvp_copy_indices k bc)).
Proof.
  have hnct := born_ctor_typed_gb_mtbx (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hxo
    wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hck : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
    (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
  { move: hctors => /forallb_forall /(_ k hk). rw hcm.
    move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
  move/andP: hck => [hlb _].
  have hb2 := hlb. rw /mvp_born_leadb_x2 in hb2.
  set (A := List.rev c.(cstr_args)) in *.
  set (fb := mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A) in *.
  have hfbN : forall q t, fb q t = None <-> mvp_born_at D target md T k.1.1 cmd k (kcT k) A q t = None.
  { intros q t. rw /fb /mvp_born_fb. destruct mvp_born_at as [[[[? ?] ?] ?]|]; split; intros h; try discriminate; reflexivity. }
  set (gs := mvp_slead target mvp_ssw k 0 A) in *.
  set (gb := mvp_born_first D target md T k.1.1 cmd k (kcT k) A 0 A) in *.
  have hfbn : forall i d, i < Nat.min gs gb -> nth_error A i = Some d -> fb i d.(decl_type) = None.
  { intros i d hi hn. apply (proj2 (hfbN _ _)).
    have := mvp_born_first_lt _ _ _ _ _ _ _ _ _ 0 A i d hn (Nat.lt_le_trans _ _ _ hi (Nat.le_min_r _ _)). by rw Nat.add_0_l. }
  have hlr : mvp_lead_instb_g lic (cmd.(ind_params) ,,, List.rev (firstn (Nat.min gs gb) A))
      (#|A| - Nat.min gs gb) c.(cstr_indices) (mvp_index_tele (Nat.min gs gb) bc).
  { destruct (Nat.lt_ge_cases gb gs) as [hgb|hgb].
    - have -> : Nat.min gs gb = gb by lia.
      rw (proj2 (Nat.leb_gt _ _) hgb) in hb2. move/andP: hb2 => [hfr _].
      move/orP: hfr => [hfr|hbl].
      + have hind : forall cb, In cb cmd.(ind_bodies) -> cb.(ind_indices) = [].
        { intros cb hcb. move: hfr => /forallb_forall /(_ cb hcb) /andP [h _]. by destruct (ind_indices cb). }
        have hci : c.(cstr_indices) = [].
        { move: hfr => /forallb_forall /(_ bc hbI) /andP [_ /forallb_forall /(_ c hcI)]. by destruct (cstr_indices c). }
        rw hci /mvp_index_tele (hind bc hbI). apply mvp_lead_instb_g_nil. intros; apply (mvp_lic_le_nil D lic hlic_of).
      + have [_ h2] := mvp_lead_ctorb_at_g_spec _ k.1.1 cmd gb bc c
          hbl. exact h2.
    - have -> : Nat.min gs gb = gs by lia.
      exact (snd (copy_slead_instd Σ0 target k cmd hlead (proj2 (mvp_beta_key_okb_gbx_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbk)) hs2k bc c hbI hcI)). }
  exact (copy_ncc_indices_gen Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hcps0 ue hue
    k cmd hico hcm hcons (kcT k) mt (fun i b h => existT _ b (h, (eq_refl, eq_refl))) hargs (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
    (mvp_view_ccK_target Σ0 kn target md (mvp_bkeys T))
    wfΣt hcix hassum b0 bc j c hb hj (Nat.min gs gb) fb (Nat.le_min_l _ _) hfbn hlr hnct).
Qed.

Theorem born_ctor_idx_any_mtb (wfΣt : wf Σt.1)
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
  (hpre : exists E, mvp_bkeys T = keys ++ E)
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
  mvp_ncc_idx Σt target uabs o (nested_binders_context (mvp_params md)) #|mvp_params md|
    (mvp_copy_constructor_b D target md ik keys T k.1.1 cmd k (kcT k) c).2 (nested_binders_context (kcT k ++ mvp_copy_indices k bc)).
Proof.
  have hbI := nth_error_In _ _ hb. have hcI := nth_error_In _ _ hj.
  have hg := born_ctor_idx_gb_mtb wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk
    hs2k hassum b0 bc j c hb hj.
  destruct (existsb (fun k0 => k == k0) keys) eqn:hold.
  - have hbase : mvp_base_in D keys k = mvp_base_in D (mvp_bkeys T) k.
    { destruct hpre as [E ->]. symmetry. exact (mvp_base_in_app D keys E k (mvp_existsb_key_in k keys hold)). }
    have hnct := born_ctor_typed_gb_mtbx (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs) (hcvx := hcvx) (hlic := hlic) (hlic_of := hlic_of) (hlsc := hlsc) (hlsc_of := hlsc_of) Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 hxo
      wfΣt mtb hmtb ue hue hkey k cmd hico hcm hcons hargs hk hcl hall hctors hrfb hrs hro hlead hcix hbk hs2k hassum b0 bc j c hb hj.
    refine (mvp_ncc_idx_conv Σt wfΣt target uabs o _ _ _ _ _ _ (mvp_nct_wf Σt target uabs o _ _ _ _ hnct (born_params_wf_mt Σ0 kn target md ik keys T wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0)) hg).
    cbn [snd mvp_copy_constructor_b]. apply ncv_rel_prepend, ncv_rel_mvp_fields. intros q t.
    exact (mvp_copy_field_b_old_conv Σ0 kn target md ik keys T wfΣt k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) q t hold hbase).
  - have hck : mvp_born_leadb_x2 lic lsc D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args)) bc c &&
      (existsb (fun k0 => k == k0) keys || alli (mvp_born_redb D target md T k.1.1 cmd k (kcT k) (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))).
    { move: hctors => /forallb_forall /(_ k hk). rw hcm.
      move=> /forallb_forall /(_ bc hbI) /forallb_forall /(_ c hcI). exact. }
    rw hold /= in hck. move/andP: hck => [_ hred].
    set (A := List.rev c.(cstr_args)) in *.
    have ety : map decl_type (mvp_copy_sorts_sh target k.1.1 cmd k (kcT k) 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) =
      map decl_type A.
    { rw mvp_copy_sorts_sh_types. rw /mvp_inst_sorts map_rev map_map /=. by rw map_rev. }
    have hfe : forall i d, nth_error A i = Some d ->
      mvp_copy_field_b D target md ik keys T k.1.1 cmd k (kcT k) A (0 + i) d.(decl_type) =
      mvp_copy_field_gb target md (kcT k) (mvp_base_in D (mvp_bkeys T) k) (mvp_view_ccK D md (mvp_bkeys T))
        (mvp_born_fb Σ0 target md T k.1.1 cmd k (kcT k) A) k.1.1 cmd k (0 + i) d.(decl_type).
    { intros i d hd. apply mvp_copy_field_b_gb'; [exact hold|]. intros hn hfx.
      have := alli_nth_spec _ _ _ _ _ hred hd. rw /mvp_born_redb hfx hn. intros h. exact (eqb_eq _ _ h). }
    cbn [snd mvp_copy_constructor_b].
    rw (mvp_fields_ext_types _ _ _ A _ 0 ety hfe). exact hg.
Qed.

End BornMtB.
