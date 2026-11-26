(** * Run 135 (G2, layer 2d): the copies of the G2 share over the G2 block

    Composition of [mvp_born_g_copies_bodies] (NestedMvpBornCopiesG.v), at
    the G2 share whose declared block is replaced by the block of the OLD
    originals [mvp_bix_mt_old], with the arity transfer [ar_body_checks]
    (NestedMvpBodyCheckAr.v) along [mvp_bshare_ix_arities]
    (NestedMvpBornArIx.v): every G2 copy passes [nested_body_check] over
    the G2 block itself.  Additive. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICWeakeningTyp PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax
  NestedMutualTyping NestedMutualChecking NestedStagedTyping
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer NestedMvpILead
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpBornIxW NestedMvpBornNu
  NestedMvpArgSOpenD15 NestedMvpBornBeta2 NestedMvpBornKey NestedMvpBornGxS NestedMvpBornL11 NestedMvpBornN15
  NestedMvpBornFinal NestedMvpBornArityN2 NestedMvpBornArityFinal NestedMvpBornArity NestedMvpBornLevels
  NestedMvpBodyCheck NestedMvpBornCtorN2 NestedMvpBornFinalStep
  NestedMvpCapT NestedMvpBornOrigBx NestedMvpBornValidN2 NestedMvpBornCtorAsm NestedMvpBornBodyFinal
  NestedMvpBornTyckAll NestedMvpBornFieldCkC NestedMvpUeMono NestedMvpBornCtorN15
  NestedMvpBornLp NestedMvpEnvLevels NestedMvpFixLeq NestedMvpFixN2 NestedMvpBornLeadN2 NestedMvpBornLeadGx2 NestedMvpBornLx
  NestedMvpBornN2Bridge NestedMvpBornOld NestedMvpBornTyping NestedMvpBornChecksN3 NestedMvpLateG NestedMvpBornCtor
  NestedMvpBornBodiesFinal NestedMvpFixLeq2 NestedMvpBornBodyFinalU2.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpShareIx NestedMvpBornArIx NestedMvpBodyCheckAr NestedMvpBornCopiesG.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section CopiesIx.
Context {orc : mvp_orc} {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {cf : checker_flags}
  {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Notation D := Σ0.(declarations).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t).

(** The G2 share and its twin with the block of the old originals. *)
Let bx := mvp_bshare_bixk_n3_ix sb D kn target md.
Definition mvp_bshare_ix_old : mvp_bshared :=
  {| bsh_sh := bx.(bsh_sh) ; bsh_T := bx.(bsh_T) ; bsh_cps := bx.(bsh_cps) ;
     bsh_mt := mvp_bix_mt_old sb D kn target md |}.

Context (hcs0 : mvp_born_consb_t D md [] bx.(bsh_T)).
Context {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Context (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn D) (ftg : fresh_global target D)
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hue : mvp_ue_ok (Some (Lf bx.(bsh_T))) (global_ext_levels (Σ0, md.(ind_universes))))
  (hok : mvp_born_okb_final sb D kn target md Lf mvp_bshare_ix_old)
  (hc0 : mvp_born_cps0b md bx.(bsh_cps))
  (hic : NestedMvpBornBodiesFinalU2.mvp_born_keys_icontb D mvp_bshare_ix_old)
  (hk2 : NestedMvpBornBodiesFinalU2.mvp_born_keys_chkb2 sb D target md mvp_bshare_ix_old)
  (hty : mvp_born_tyck_allb sb D target md (mvp_tab_levels_e D md md bx.(bsh_T)) mvp_bshare_ix_old).

(** Every G2 copy passes [nested_body_check] over the G2 block. *)
Theorem mvp_born_ix_copies_bodies :
  Alli (nested_body_check (Σ0, md.(ind_universes)) kn target bx.(bsh_mt) #|bx.(bsh_sh).(msh_origs)| (mvp_params md))
    #|bx.(bsh_sh).(msh_origs)| bx.(bsh_cps).
Proof.
  rewrite (mvp_bshare_ix_origs_length sb D kn target md).
  apply (ar_body_checks (mvp_bix_mt_old sb D kn target md) bx.(bsh_mt)
    (eq_sym (mvp_bshare_ix_arities sb D kn target md))).
  exact (mvp_born_g_copies_bodies (pst := pst) (gcc := gcc) Σ0 kn target md sb Lf mvp_bshare_ix_old
    eq_refl eq_refl (mvp_bshare_ix_origs_length sb D kn target md) hcs0 (hup := hup) wfp acc hud fkn ftg onI
    hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx) hue hok hc0 hic hk2 hty).
Qed.

End CopiesIx.
