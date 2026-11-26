(* Run 135: generated twin of NestedMvpArgUp at mvp_indexed_capb3 and the late oracle mvp_late_cv3. *)
(** * Run 96 (D95-2): the lift-stripping argument arm over the whole classifier

    [mvp_arg_capb_mt] accepts a lifted argument [tUp .. (tUp .. x)] only
    when the stripped term [x] is a copy reference ([mvp_upcopy_arg_mb_mt]).
    The arm [mvp_upc_wb (mvp_arg_capb_mt ..)] strips the lift chain with the
    same reader [mvp_upc] and hands [x] to the WHOLE classifier at the
    innermost lift source [tSort s0]: so a lifted reference to an original
    body ([tUp (tUp (target 0 ..))], run 95 entries 0, 2, 4, 7) and a lifted
    closed type ([tUp (tUp unit)], entry 0) are classified by the existing
    arms (original-body / closed-type arms of [mvp_arg_r9_capb]).  The arm
    is not recursive (the inner classifier is [mvp_arg_capb_mt], not the
    widened one), and decidable.

    [mvp_arg_capb_n4] is the widened classifier; [mvp_args_capb_n4] the
    widened argument check (both the run 11 and the dependent route).
    Soundness: [copy_arg_tgt_n4_g] (the analogue of [copy_arg_tgt_g]) and
    [copy_subslet_tgt_n4] (the analogue of [copy_subslet_tgt]), under the
    hypotheses of section [Copy] of [NestedMvpCtorTyping] with [hargs]
    replaced by the widened check [hargs4].  The inner arms are used through
    [copy_arg_tgt_g] instantiated at a parameter-free twin of the container
    (its statement reads the container only through [hargs], whose
    telescope conjunct is the one of [hargs4]). *)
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
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedInductiveRenamingTyping
  NestedInductiveRenamingPrefix FreshNameInvariance NestedMvpCompile NestedMvpConv NestedMvpConvD NestedMvpCvLead NestedMvpTarget NestedMvpArgsMt NestedMvpLamX NestedMvpTyping NestedMutualSyntax NestedMvpInferX
  ModelPCUICLemmas NestedMvpInfer NestedMvpCtxInst NestedMvpILead NestedMvpIContainer NestedMvpNorm NestedMvpNormPass NestedMvpNctConv
  NestedMvpXOracle NestedMvpXOracleTyp NestedMvpShare NestedMvpCtorTyping.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpArgUp NestedMvpIndexed3 NestedMvpBornGxS NestedMvpConvRup3 NestedMvpBornOrigCv NestedMvpBornTwinsIx NestedMvpCtorTypingI5.

Section WithOrc.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

Section ChecksN4.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md mt : mutual_inductive_body).
Local Abbreviation mvp_upg_arg_mb := (NestedMvpArgUp.mvp_upg_arg_mb (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_arg_capb_n4 := (NestedMvpArgUp.mvp_arg_capb_n4 (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_args_r11_capb_n4 := (NestedMvpArgUp.mvp_args_r11_capb_n4 (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n4 := (NestedMvpArgUp.mvp_dargs_go_n4 (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_dargs_capb_n4 := (NestedMvpArgUp.mvp_dargs_capb_n4 (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n4 := (NestedMvpArgUp.mvp_args_capb_n4 (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_arg_capb_n4_of := (NestedMvpArgUp.mvp_arg_capb_n4_of (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_dargs_go_n4_of := (NestedMvpArgUp.mvp_dargs_go_n4_of (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n4_of := (NestedMvpArgUp.mvp_args_capb_n4_of (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_args_capb_n4_telescope := (NestedMvpArgUp.mvp_args_capb_n4_telescope (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).
Local Abbreviation mvp_upg_arg_mb_inv := (NestedMvpArgUp.mvp_upg_arg_mb_inv (orc:=orc) (hxf:=hxf) ue D target md mt) (only parsing).

End ChecksN4.
Local Abbreviation mvp_upg_arg_mb := (NestedMvpArgUp.mvp_upg_arg_mb (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_arg_capb_n4 := (NestedMvpArgUp.mvp_arg_capb_n4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_r11_capb_n4 := (NestedMvpArgUp.mvp_args_r11_capb_n4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n4 := (NestedMvpArgUp.mvp_dargs_go_n4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_capb_n4 := (NestedMvpArgUp.mvp_dargs_capb_n4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n4 := (NestedMvpArgUp.mvp_args_capb_n4 (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_arg_capb_n4_of := (NestedMvpArgUp.mvp_arg_capb_n4_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_dargs_go_n4_of := (NestedMvpArgUp.mvp_dargs_go_n4_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n4_of := (NestedMvpArgUp.mvp_args_capb_n4_of (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_args_capb_n4_telescope := (NestedMvpArgUp.mvp_args_capb_n4_telescope (orc:=orc) (hxf:=hxf)) (only parsing).
Local Abbreviation mvp_upg_arg_mb_inv := (NestedMvpArgUp.mvp_upg_arg_mb_inv (orc:=orc) (hxf:=hxf)) (only parsing).

(** ** Soundness *)

Section SoundN4.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Notation D := Σ0.(declarations).
Local Abbreviation univs := (md.(ind_universes)) (only parsing).
Local Abbreviation Σ := ((Σ0, univs)) (only parsing).
Context (cps : list nested_body_view).
Local Abbreviation mt := (nested_declaration_block target univs (mvp_params md) (mvp_originals Σ0.(declarations) kn target md) cps) (only parsing).
Local Abbreviation Σt := (arities_env Σ target mt) (only parsing).
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context {hpxs : mvp_px_sound hxf}.
Context (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn Σ0.(declarations)) (ftg : fresh_global target Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb3 Σ0.(declarations) kn target md).
Context (hcps0 : md.(ind_bodies) = [] -> cps = [])
  (hcpsa : forall i v, nth_error (mvp_copies Σ0.(declarations) kn target md) i = Some v ->
     ∑ v', (nth_error cps i = Some v') × (mvp_varity v' = mvp_varity v)).
Context (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels Σ))
  (k : mvp_key) (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd k) (hcm : mvp_container D k = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) k.1.2)
  (kc : list nested_binder)
  (mt0 : mutual_inductive_body)
  (hmt0 : forall i b, nth_error mt0.(ind_bodies) i = Some b ->
    ∑ b', (nth_error mt.(ind_bodies) i = Some b') × (b'.(ind_sort) = b.(ind_sort)) × (b'.(ind_indices) = b.(ind_indices)))
  (hargs4 : mvp_args_capb_n4 ue D target md mt0 kc k cmd = true).
Local Abbreviation ui := (k.1.2) (only parsing).
Local Abbreviation Γc := (nested_binders_context kc) (only parsing).

(** The parameter-free twin of the container and of the key: its argument
    check is the capture telescope alone. *)
Let cmd' : mutual_inductive_body :=
  {| ind_finite := cmd.(ind_finite); ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := cmd.(ind_bodies); ind_universes := cmd.(ind_universes); ind_variance := cmd.(ind_variance) |}.
Local Abbreviation k' := ((k.1, [])) (only parsing).
Local Abbreviation copy_n4_twin_args := (NestedMvpArgUp.copy_n4_twin_args (orc:=orc) (hxf:=hxf) Σ0 target md ue k cmd kc mt0 hargs4) (only parsing).

(** The inner arms ([copy_arg_tgt_g] at the twin). *)
Lemma copy_arg_tgt_mt_n4 (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_mt ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  exact (copy_arg_tgt_g Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa hidx hcps0 ue hue k' cmd' kc mt0 hmt0
    copy_n4_twin_args wfΣt a p).
Qed.

(** Run 96 (D95-2): the lift-stripping arm over the whole classifier: the
    stripped term types at the innermost lift source by the inner arms
    (whose parameter type [tSort s0] is closed in universes, so fixed by
    the instance, swap-invariant and well formed by [copy_upc_typed]),
    then the lift chain by [copy_upc_typed]. *)
Lemma copy_arg_tgt_upg (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_upg_arg_mb ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp h. destruct (mvp_upg_arg_mb_inv _ _ _ _ _ _ _ _ _ h) as (s' & s0 & x & hT & hu & hc0 & hx).
  destruct (copy_upc_typed Σ0 kn target md cps ue hue (md.(ind_params) ,,, Γc) a s' s0 x hu (hp.2.1 _ hT)) as [hw0 hty].
  rw hT. split; [reflexivity|]. apply hty.
  have hp0 : copy_ptype_ok Σ0 kn target md ((vass p.(decl_name) p.(decl_sort) (tSort s0)).(decl_type)@[ui]).
  { cbn [decl_type vass]. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0).
    split; [reflexivity|split].
    - intros s e. injection e as <-. exact hw0.
    - intros na sA sS A b e. discriminate e. }
  destruct (copy_arg_tgt_mt_n4 wfΣt x _ hp0 hx) as [_ ht].
  cbn [decl_type vass] in ht. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0) in ht. exact ht.
Qed.

(** The analogue of [copy_arg_tgt_g] for the widened classifier. *)
Lemma copy_arg_tgt_n4_g (wfΣt : wf Σt.1) a p : copy_ptype_ok Σ0 kn target md (p.(decl_type)@[ui]) ->
  mvp_arg_capb_n4 ue D target md mt0 kc ui a p = true ->
  closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.(ind_params) ,,, Γc |- a : p.(decl_type)@[ui].
Proof.
  intros hp. rw /mvp_arg_capb_n4.
  destruct (mvp_arg_capb_mt ue D target md mt0 kc ui a p) eqn:h => /= h'.
  - exact (copy_arg_tgt_mt_n4 wfΣt a p hp h).
  - exact (copy_arg_tgt_upg wfΣt a p hp h').
Qed.

End SoundN4.
Local Abbreviation copy_n4_twin_args := (NestedMvpArgUp.copy_n4_twin_args (orc:=orc) (hxf:=hxf)) (only parsing).
End WithOrc.
Local Abbreviation mvp_upg_arg_mb := (NestedMvpArgUp.mvp_upg_arg_mb) (only parsing).
Local Abbreviation mvp_arg_capb_n4 := (NestedMvpArgUp.mvp_arg_capb_n4) (only parsing).
Local Abbreviation mvp_args_r11_capb_n4 := (NestedMvpArgUp.mvp_args_r11_capb_n4) (only parsing).
Local Abbreviation mvp_dargs_go_n4 := (NestedMvpArgUp.mvp_dargs_go_n4) (only parsing).
Local Abbreviation mvp_dargs_capb_n4 := (NestedMvpArgUp.mvp_dargs_capb_n4) (only parsing).
Local Abbreviation mvp_args_capb_n4 := (NestedMvpArgUp.mvp_args_capb_n4) (only parsing).
Local Abbreviation mvp_arg_capb_n4_of := (NestedMvpArgUp.mvp_arg_capb_n4_of) (only parsing).
Local Abbreviation mvp_dargs_go_n4_of := (NestedMvpArgUp.mvp_dargs_go_n4_of) (only parsing).
Local Abbreviation mvp_args_capb_n4_of := (NestedMvpArgUp.mvp_args_capb_n4_of) (only parsing).
Local Abbreviation mvp_args_capb_n4_telescope := (NestedMvpArgUp.mvp_args_capb_n4_telescope) (only parsing).
Local Abbreviation mvp_upg_arg_mb_inv := (NestedMvpArgUp.mvp_upg_arg_mb_inv) (only parsing).
Local Abbreviation copy_n4_twin_args := (NestedMvpArgUp.copy_n4_twin_args) (only parsing).
