(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp.
Require MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead.
Require MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody.

Module NestedMvpBornArityN2.
(** * Run 125 (L2a): the arity check of an emitted copy body

    The arity of a copy body of the emitted block ([mvp_copy_body_bixk_n2])
    is typed from the per-entry facts of the final acceptance: the n15
    argument check of the key (only its capture telescope is used, through
    the parameter-free twin of the key, [copy_caps_wf_gen] and
    [copy_cap_typed] depending on the capture list only), the index facts
    of the container, and the born capture sort [mvp_cap_sort_u]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section ArityN2.
Context {orc : mvp_orc} {hxf : mvp_hxf} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context {hpxs : mvp_px_sound hxf}.
Context {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (onI : on_inductive (lift_typing typing) Σ kn md) (hpa : forallb is_assumption md.(ind_params)).
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder) (mt0 : mutual_inductive_body)
  (hargs15 : mvp_args_capb_n15 ue D kn target md mt0 kc k cmd = true).

Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Let k' : mvp_key := (k.1, []).

Lemma copy_n2_twin_args : mvp_args_capb_mt ue D target md mt0 kc k' cmd' = true.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /=. by rw (mvp_args_capb_n15_telescope _ _ _ _ _ _ _ _ _ hargs15).
Qed.

Lemma copy_cap_typed_n15 nb : In nb kc ->
  (Σ ;;; [] |- nb.(nb_type) : tSort nb.(nb_sort)) × (closedn 0 nb.(nb_type)) ×
  (relevance_of_sort nb.(nb_sort) = nb.(nb_name).(binder_relevance)).
Proof. exact (copy_cap_typed Σ0 target md (hup := hup) ue hue k' cmd' kc mt0 copy_n2_twin_args nb). Qed.

Lemma copy_cap_sort_u_wf_n15 s : wf_sort Σ s -> wf_sort Σ (mvp_cap_sort_u kc k.1.2 cmd s).
Proof.
  intros hs. rw /mvp_cap_sort_u. destruct mvp_cap_sorts_okb_u; [exact hs|].
  destruct s as [| |u]; try exact hs. apply mvp_sort_lift_wf; [exact hs|].
  apply Forall_forall. intros nb hin.
  exact (typing_wf_sort (Σ := Σ) wfΣ0 (fst (copy_cap_typed_n15 nb hin))).
Qed.

Context {cvx : context -> Sort.t -> term -> term -> bool} {hcvx : mvp_cvx_sound Σ0 cvx}.

Lemma copy_arity_wf_n15 b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  wf_local Σ (nested_binders_context (mvp_params md ++ kc ++ mvp_copy_indices k bc)).
Proof.
  intros hb hc.
  set Γc := nested_binders_context kc.
  have e : nested_binders_context (mvp_params md ++ kc ++ mvp_copy_indices k bc) =
    (nested_binders_context (mvp_params md) ,,, Γc) ,,, nested_binders_context (mvp_copy_indices k bc).
  { by rw /Γc /nested_binders_context /app_context !map_app !List.rev_app_distr app_assoc. }
  rw e (fst (copy_indices_wf Σ0 kn md (hup := hup) wfΣ0 onI ue hue k cmd hcm hcons (hcvx := hcvx) b0 bc hb hc))
    (mvp_params_context md hpa).
  destruct (copy_indices_facts Σ0 md (hup := hup) wfΣ0 ue hue k cmd hcm hcons (hcvx := hcvx) b0 bc hb hc) as (hcl & _ & hwi).
  have hwp : wf_local Σ (md.(ind_params) ,,, Γc).
  { apply (copy_caps_wf_gen Σ0 target md (hup := hup) ue hue k' cmd' kc mt0 copy_n2_twin_args Σ);
      [|exact (mvp_params_wf Σ0 kn md onI)].
    intros Γ B s ht hca hw.
    have h2 : Σ ;;; [] ,,, [] |- B : tSort s by exact ht.
    have hw' : wf_local Σ ([] ,,, Γ) by rw app_context_nil_l; exact hw.
    have h3 := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ0) hw' h2.
    rw (lift_closed _ _ _ hca) /= !app_context_nil_l in h3. exact h3. }
  have h : wf_local Σ ([] ,,, (md.(ind_params) ,,, Γc) ,,, lift_context #|md.(ind_params) ,,, Γc| 0 (mvp_key_indices k bc)).
  { apply (weakening_wf_local (Σ := Σ) (wfΣ := wfΣ0)); [rw app_context_nil_l; exact hwi|rw app_context_nil_l; exact hwp]. }
  rw app_context_nil_l closed_ctx_lift in h; [exact hcl|exact h].
Qed.

(** The arity check of an emitted copy body. *)
Theorem mvp_copy_arity_check_n2 {ft : mvp_ftab} {ft2 : mvp_ftab2} (sb : bool) ik keys T
  (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0) mt o r b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc -> mvp_copy_ix_wb mvp_wx cvx ue D k bc ->
  nested_arity_check Σ target mt o (mvp_params md) r
    (mvp_copy_body_bixk_n2 sb D target md ik keys T k.1.1 cmd k kc bc).
Proof.
  intros hb hc.
  have ob := Alli_nth_error _ _ _ _ _ _ (onInductives (@copy_onI cf gc _ pst gcc Σ0 wfΣ0 k cmd hcm)) hb.
  split.
  - apply (nested_declaration_arity_typed Σ wfp).
    + cbn. exact (copy_arity_wf_n15 b0 bc hb hc).
    + exact (copy_cap_sort_u_wf_n15 _ (copy_body_sort_wf Σ0 md wfΣ0 k cmd hcm hcons b0 bc hb)).
  - have hr' := ind_relevance_compat ob. cbn [mvp_copy_body_bixk_n2 nbv_sort nbv_relevance].
    rw mvp_cap_sort_u_relevance.
    move: hr'. now destruct (ind_sort bc).
Qed.
End ArityN2.
End NestedMvpBornArityN2.

(* ---- run 212: host file NestedMvpBornFinal.v ---- *)
(** * Run 123 (link L1): the final born acceptance, one named predicate

    The born acceptances of runs 99-122 form a tower of lazy disjunctions
    ([mvp_born_okb_gul8] .. [mvp_born_okb_gul15]); every older arm is false
    on the real block of [PCUICTyping.typing] and only the last arm,
    [mvp_born_okb_gul15b] (NestedMvpBornL15.v), is true (probe P26, run
    122).  This file names that arm at the argument check of run 120
    ([mvp_acb_n15]):

    - [mvp_born_okb_final]: the acceptance; it evaluates the accepting arm
      only (no older arm is evaluated first);
    - [mvp_born_okb_final_of_gul15b]: the accepting arm implies it (run
      151; it reads late fields at the late sort check, so it no longer
      implies the tower);
    - [mvp_born_okb_final_inv]: its eight conjuncts at the final oracles;
    - [mvp_born_okb_final_entry], [mvp_born_okb_final_key]: the facts of
      one entry and of one key of an accepted table (entry check, key
      check), in the form in which the typing chain reads them;
    - Section SoundFinal: for an entry of an accepted table, the lead
      test [copy_lead_final], the key arguments [copy_subslet_tgt_final],
      the index telescopes [copy_ix_facts_final] and [copy_ix_wb_final]:
      the statements of NestedMvpBornLx.v (Section SoundLx) read from the
      born-aware entry check [mvp_copy_capb_lb_l].  They are stated, as
      there, for any list [cps] of copy bodies whose block agrees with the
      emitted one on arities ([mvp_mt0_r]); [copy_subslet_tgt_final] keeps
      the section hypotheses [hcps0], [hcpsa] of the typing chain (see the
      run 123 block of the handoff: [hcpsa] is false on the real table and
      is not needed on the copy route).

    Nothing here is wired into the gate.  No new check, hypothesis or
    axiom: every boolean is one that probe P26 evaluated. *)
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
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11
  NestedMvpBornFields NestedMvpBornMtB NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.NestedMvpBornCtorB.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle
  NestedMvpBetaX NestedMvpXOracleS NestedMvpBornL12 NestedMvpBornL15 NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpXOracleS.NestedMvpXOracleSTyp.
Set Default Goal Selector "!".
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section Final.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation acb := (mvp_acb_n15 Σ kn target md).

(** The final acceptance: the accepting arm of [mvp_born_okb_gul15],
    called directly.  Run 151: its key check is [mvp_born_keyb_bgb_p]
    (NestedMvpBornL12.v), the per-key lifted-reference check reading late
    fields at the late sort check [lsc10] (which accepts the polymorphic
    instance [mvp_poly_inst]); the run 123 acceptance [mvp_born_okb_gul15b]
    implies it ([mvp_born_okb_final_of_gul15b]). *)
Definition mvp_born_okb_final (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gul15k sb Σ kn target md acb (mvp_born_keyb_bgb_p sb Σ target md lic10 lsc10 (mvp_xoko_x Σ)) Lf b.


(** The eight conjuncts. *)
Lemma mvp_born_okb_final_inv Lf b : mvp_born_okb_final Lf b ->
  [/\ mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T),
      mvp_born_allb_n3u sb Σ target md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf b.(bsh_T))) b,
      mvp_born_ctorsb_n3x2 sb lic10 lsc10 Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T),
      mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) &
      mvp_born_keyb_bgb_p sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) b] /\
  [/\ mvp_copies_validb_bsh Σ kn target md b,
      mvp_copy_capb_lb_l sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) (Lf b.(bsh_T)) b &
      mvp_origs_validb_bsh kn target md b].
Proof. exact (mvp_born_okb_gul15k_inv sb Σ kn target md acb _ Lf b). Qed.

(** The converse: the acceptance is the conjunction of its eight conjuncts
    (used by the long test to check them in separate files); [_of_p] at
    the run 151 key check, [_of] at the run 123 one. *)
Lemma mvp_born_okb_final_of_p Lf b :
  mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) ->
  mvp_born_allb_n3u sb Σ target md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf b.(bsh_T))) b ->
  mvp_born_ctorsb_n3x2 sb lic10 lsc10 Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) ->
  mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) ->
  mvp_born_keyb_bgb_p sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) b ->
  mvp_copies_validb_bsh Σ kn target md b ->
  mvp_copy_capb_lb_l sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) (Lf b.(bsh_T)) b ->
  mvp_origs_validb_bsh kn target md b ->
  mvp_born_okb_final Lf b.
Proof.
  rw /mvp_born_okb_final /mvp_born_okb_gul15k /mvp_born_okb_gulb.
  by move=> -> -> -> -> -> -> ->.
Qed.

Lemma mvp_born_okb_final_of Lf b :
  mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) ->
  mvp_born_allb_n3u sb Σ target md (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) (Some (Lf b.(bsh_T))) b ->
  mvp_born_ctorsb_n3x2 sb lic10 lsc10 Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) ->
  mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) ->
  mvp_born_keyb_bgb sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) b ->
  mvp_copies_validb_bsh Σ kn target md b ->
  mvp_copy_capb_lb_l sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) (Lf b.(bsh_T)) b ->
  mvp_origs_validb_bsh kn target md b ->
  mvp_born_okb_final Lf b.
Proof.
  move=> h1 h2 h3 h4 h5.
  exact (mvp_born_okb_final_of_p Lf b h1 h2 h3 h4
    (mvp_born_keyb_bgb_p_of sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) (mvp_lsc_le_p _ _) b h5)).
Qed.

Lemma mvp_born_okb_final_of_gul15b Lf b : mvp_born_okb_gul15b sb Σ kn target md acb Lf b -> mvp_born_okb_final Lf b.
Proof.
  move=> h. have [[h1 h2 h3 h4 h5] [h6 h7 h8]] := mvp_born_okb_gul15k_inv sb Σ kn target md acb _ Lf b h.
  exact (mvp_born_okb_final_of Lf b h1 h2 h3 h4 h5 h6 h7 h8).
Qed.

Lemma mvp_born_okb_final_copy Lf b : mvp_born_okb_final Lf b ->
  mvp_copy_capb_lb_l sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko_x Σ) (Lf b.(bsh_T)) b.
Proof. by move/mvp_born_okb_final_inv => [_ [_ h _]]. Qed.

(** One entry of an accepted table: the universe option at which its
    entry check passes, and the seven conjuncts of the check. *)
Lemma mvp_born_okb_final_entry Lf b e cmd : mvp_born_okb_final Lf b -> In e b.(bsh_T) ->
  mvp_container Σ e.1 = Some cmd ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some (Lf b.(bsh_T))) /\
    [/\ closedu_instance 0 e.1.1.2, acb ue b.(bsh_mt) e.2 e.1 cmd,
        mvp_rec_ctors_okb_n3 sb Σ target md b.(bsh_T) e.1 e.2 cmd &
        mvp_ctors_allb cmd (mvp_rec_sorts_okb e.1.1.1 cmd 0)] /\
    [/\ mvp_lead_xb Σ lic10 e.1.1.1 cmd, mvp_copy_indices_xb Σ (mvp_copy_dv10 Σ) ue e.1 cmd &
        mvp_beta_key_okb_n3b sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) b.(bsh_T) ue e.1 cmd b.(bsh_mt) e.2] }.
Proof.
  move=> hok he hc.
  destruct (mvp_copy_capb_lb_l_entry sb Σ kn target md _ _ _ _ _ _ b e cmd (mvp_born_okb_final_copy Lf b hok) he hc)
    as [ue [hue hat]].
  exists ue. split; [exact hue|].
  exact (mvp_container_capb_atl_lb_inv sb Σ target md _ _ _ _ _ _ _ _ _ _ _ hat).
Qed.

(** One key of an accepted table: the key check, read at the born block. *)
Lemma mvp_born_okb_final_key Lf b k cmd : mvp_born_okb_final Lf b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  let caps := mvp_bcaps b.(bsh_T) k in
  let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None
            else Some (mvp_levels md cmd) in
  [/\ icontainer_nu_spec cmd, cmd.(ind_npars) = #|k.2|, mvp_order_gb lsc10 ue Σ target k.1.1 k cmd = true,
      mvp_s2_key_okb_l lsc10 target mvp_ssw k cmd &
      mvp_beta_key_okb_n3b sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) b.(bsh_T) ue k cmd b.(bsh_mt) caps = true].
Proof.
  move=> /mvp_born_okb_final_inv [[_ _ _ _ hk] _].
  exact (mvp_born_keyb_mtgb_s_in sb Σ target md lic10 lsc10 (mvp_xoko_x Σ) _ b.(bsh_mt) b k cmd hk).
Qed.

End Final.

(** ** The per-entry facts of the typing chain, from the final acceptance *)
Section SoundFinal.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := (Σ0.(declarations)).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Context (cps : list nested_body_view).
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps.
Let Σt := arities_env Σ target mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

(** The hypothesis [hlead] of the consumer theorems. *)
Theorem copy_lead_final : mvp_copy_lead_gb (mvp_lic_p (mvp_copy_cvy10 D) D) e.1.1.1 cmd.
Proof.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b e cmd hok he hcm) as [ue [_ [_ [hl _ _]]]].
  exact (mvp_lead_xb_inv D _ (mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 D)) _ _ hl).
Qed.

(** The arguments of the key instantiate the parameters of the container
    over the arities of the target block. *)
Theorem copy_subslet_tgt_final (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b e cmd hok he hcm) as [ue [hue' [[_ hargs _ _] _]]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** The index telescopes of the container of an accepted entry. *)
Theorem copy_ix_facts_final b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  intros hb.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b e cmd hok he hcm) as [ue [hue' [_ [_ hix _]]]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  have hicv : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) (mvp_copy_dv10 D)
    := mvp_copy_dv10_sound (pst := pst) (gcc := gcc) (hup := hup) Σ0 wfΣ0.
  destruct (mvp_copy_indices_xb_inv D _ ue e.1 cmd hix) as [h|h].
  - exact (copy_ix_facts (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
  - exact (copy_ix_facts_x (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons _ (hicv _) (hicv _) b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
Qed.

(** The hypothesis [hcix] of the consumer theorems at the single oracle. *)
Theorem copy_ix_wb_final :
  {ue | (ue = None \/ ue = Some (Lf b.(bsh_T))) /\
        mvp_copy_indices_wb mvp_wx (mvp_cv_or (mvp_copy_cv D) (mvp_copy_dv10 D)) ue D e.1 cmd}.
Proof.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b e cmd hok he hcm) as [ue [hueo [_ [_ hx _]]]].
  exists ue. split; [exact hueo|].
  exact (mvp_copy_indices_xb_or D _ ue e.1 cmd hx).
Qed.
End SoundFinal.


Module NestedMvpBornArityFinal.
(** * Run 125 (L2a): arity checks of the emitted copies from the final acceptance

    For a key [k] of the table of an accepted emitted block
    ([mvp_born_okb_final]), each copy body [mvp_copy_body_bixk_n2] of the
    key passes [nested_arity_check]: the argument check [acb] and the index
    check of the entry of [k] in the table are read from
    [mvp_born_okb_final_entry] and fed to [mvp_copy_arity_check_n2]. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.Typing.PCUICWeakeningTyp MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpILead MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornL11 NestedMvpBornFinal.NestedMvpBornArityN2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornKey MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section ArityFinal.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Local Abbreviation D := Σ0.(declarations).
Context {hpxs : mvp_px_sound hxf}.
Context {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (onI : on_inductive (lift_typing typing) Σ kn md) (hpa : forallb is_assumption md.(ind_params)).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hok : mvp_born_okb_final sb D kn target md Lf b).

Theorem mvp_born_final_arity_check ik keys
  (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0) mt o r
  k cmd (hk : In k (mvp_bkeys b.(bsh_T))) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2) b0 bc :
  nth_error cmd.(ind_bodies) b0 = Some bc ->
  nested_arity_check Σ target mt o (mvp_params md) r
    (mvp_copy_body_bixk_n2 sb D target md ik keys b.(bsh_T) k.1.1 cmd k (mvp_bcaps b.(bsh_T) k) bc).
Proof.
  intros hb.
  have he := mvp_bcaps_in b.(bsh_T) k hk.
  destruct (mvp_born_okb_final_entry sb D kn target md Lf b (k, mvp_bcaps b.(bsh_T) k) cmd hok he hcm)
    as [ue [hue' [[_ hargs _ _] [_ hix _]]]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  have hcix := mvp_copy_indices_xb_or D _ ue k cmd hix.
  have hc := proj1 (forallb_forall _ _) hcix bc (nth_error_In _ _ hb).
  exact (mvp_copy_arity_check_n2 Σ0 kn target md (hup := hup) wfΣ0 onI hpa ue hueo k cmd hcm hcons
    (mvp_bcaps b.(bsh_T) k) b.(bsh_mt) hargs (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0) sb ik keys b.(bsh_T) wfp mt o r b0 bc hb hc).
Qed.

End ArityFinal.
End NestedMvpBornArityFinal.

Module NestedMvpBornValidN2.
(** * Run 125 (L2a): validity and parameter shape of the emitted block

    The [valid] and [parameters] obligations of [nested_mvp_body_check_of]
    for the bodies of the emitted block [mvp_bshare_bixk_n3]: validity of
    originals and copies from the conjuncts [mvp_origs_validb_bsh] and
    [mvp_copies_validb_bsh] of the final acceptance, the parameter shape of
    the emitted copies by construction. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedStagedTyping MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBody MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section ValidN2.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Theorem mvp_born_parameters_n2 sb D kn target md ik keys T :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md)
      #|mvp_originals D kn target md| (mvp_params md) ctor.2) view.(nbv_constructors))
    (mvp_originals D kn target md ++ mvp_copies_T_bixk_n2 sb D target md ik keys T).
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  apply All_app_inv.
  - exact (fst (All_app (mvp_compile_parameters D kn target md))).
  - rw /mvp_copies_T_bixk_n2. induction (mvp_bkeys T) as [|k ks IH]; cbn [map concat]; [constructor|].
    apply All_app_inv; [|exact IH]. rw /mvp_copies_of_bixk_n2. destruct mvp_container as [cmd|]; [|constructor].
    apply All_map, All_of_In. intros bo _. cbn. apply All_map, All_of_In. intros c _. cbn.
    apply (mvp_fields_parameters_prepend _ _ _ _ _ _ _ _
      (fun q => mvp_cap_args #|mvp_bcaps T k| q ++ mvp_copy_cindices k c q)).
    intros q. now rw hpl.
Qed.

Context (sb : bool) (D : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (Lf : mvp_btab -> LevelSet.t).
Let b := mvp_bshare_bixk_n3 sb D kn target md.
Let mt := nested_declaration_block target md.(ind_universes) (mvp_params md) (mvp_originals D kn target md) b.(bsh_cps).
Let o := #|mvp_originals D kn target md|.
Context (hok : mvp_born_okb_final sb D kn target md Lf b).

Theorem mvp_born_final_copies_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) b.(bsh_cps).
Proof.
  have [_ [hv _ _]] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  move: hv. rw /mvp_copies_validb_bsh => /andP [_ hc].
  move: hc. rw /mt /o /b /mvp_bshare_bixk_n3. cbn [bsh_mt bsh_cps bsh_sh].
  rw (mvp_share_origs D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Theorem mvp_born_final_originals_valid :
  All (fun bv => All (fun c => nested_constructor_valid kn target mt o (nested_binders_context (mvp_params md)) c.2)
    bv.(nbv_constructors)) (mvp_originals D kn target md).
Proof.
  have [_ [_ _ hc]] := mvp_born_okb_final_inv sb D kn target md Lf b hok.
  move: hc. rw /mvp_origs_validb_bsh /mt /o /b /mvp_bshare_bixk_n3. cbn [bsh_mt bsh_cps bsh_sh].
  rw (mvp_share_origs D kn target md). intros hc.
  apply All_of_In. intros bv hbv. apply All_of_In. intros c hc'.
  apply nested_constructor_validb_spec. rw mvp_params_context_length.
  move: hc => /forallb_forall /(_ bv hbv) /forallb_forall /(_ c hc'). exact.
Qed.

Theorem mvp_born_final_parameters :
  All (fun view => All (fun ctor => nested_constructor_parameters target (mvp_instance md) o (mvp_params md) ctor.2)
    view.(nbv_constructors)) (mvp_originals D kn target md ++ b.(bsh_cps)).
Proof. exact (mvp_born_parameters_n2 sb D kn target md _ _ _). Qed.
End ValidN2.
End NestedMvpBornValidN2.
