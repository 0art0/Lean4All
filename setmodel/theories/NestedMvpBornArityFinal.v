(** * Run 125 (L2a): arity checks of the emitted copies from the final acceptance

    For a key [k] of the table of an accepted emitted block
    ([mvp_born_okb_final]), each copy body [mvp_copy_body_bixk_n2] of the
    key passes [nested_arity_check]: the argument check [acb] and the index
    check of the entry of [k] in the table are read from
    [mvp_born_okb_final_entry] and fed to [mvp_copy_arity_check_n2]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2.
From Stdlib Require Import ssreflect ssrbool.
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
