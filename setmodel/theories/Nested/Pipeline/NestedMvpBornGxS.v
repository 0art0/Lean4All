(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes.
Require MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst.
Require MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSubslet.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead.
Require MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping.
Require MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu.
Require MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll.
Require MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp MetaRocq.SetModel.Nested.NestedMvpArgsMt.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15.
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.

Module NestedMvpBornN15.
(** * Run 116 (D115-3): the born acceptance twin with the n15 argument check

    [mvp_acb_n15]: [mvp_args_capb_n15] (NestedMvpArgSOpenD15.v: n14, or the
    dependent pass with the conversion-aware parameter-type and safety
    tests) on the raw key arguments.  Old-implies-new:
    [mvp_born_okb_gue_n15_of_n14].  Soundness per entry
    ([copy_subslet_tgt_gue_n15], [_ok]): the statements of
    [copy_subslet_tgt_gue_n14].  Not wired. *)
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.Syntax.PCUICClosed MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.PCUIC.PCUICSubslet.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualChecking MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMvpCtorTyping MetaRocq.SetModel.Nested.NestedMvpShare MetaRocq.SetModel.Nested.Pipeline.NestedMvpBorn MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks MetaRocq.SetModel.Nested.NestedMvpConv MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxC MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxW MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornBeta2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornNu MetaRocq.SetModel.Nested.NestedMvpShareChecks MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecksN3 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornLevels MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornIxAll MetaRocq.SetModel.Nested.NestedMvpBetaChain MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornSortEq MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornUp MetaRocq.SetModel.Nested.NestedMvpArgsMt MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgUp MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpen MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN5 MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ11 MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN12 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenZ14 MetaRocq.SetModel.Nested.Pipeline.NestedMvpArgSOpenD15.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13.
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Set Default Goal Selector "!".

Section GE.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_acb_n15 ue mt caps k cmd : bool := mvp_args_capb_n15 ue Σ kn target md mt caps k cmd.

Lemma mvp_acb_n15_of_n14 ue mt caps k cmd : mvp_acb_n14 Σ kn target md ue mt caps k cmd -> mvp_acb_n15 ue mt caps k cmd.
Proof. exact (mvp_args_capb_n15_of_n14 ue Σ kn target md mt caps k cmd). Qed.

Lemma mvp_born_okb_gue_n15_of_n14 Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf (mvp_acb_n14 Σ kn target md) lk oki cv b ->
  mvp_born_okb_gue sb Σ kn target md Lf mvp_acb_n15 lk oki cv b.
Proof. exact (mvp_born_okb_gue_of sb Σ kn target md Lf _ _ mvp_acb_n15_of_n14 lk oki cv b). Qed.
End GE.

(** ** Soundness per entry, for [mvp_acb_n15] *)
Section WithOrcS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Section SoundGueN12.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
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
  (hcap : mvp_copy_capb_g_l sb D kn target md (mvp_acb_n15 D kn target md) (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_gue_n15 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** From the twin acceptance itself. *)
Lemma copy_subslet_tgt_gue_n15_ok lk oki cv
  (hok : mvp_born_okb_gue sb D kn target md Lf (mvp_acb_n15 D kn target md) lk oki cv b) (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  clear hcap.
  have hcap := mvp_born_okb_gue_copy sb D kn target md Lf _ lk oki cv b hok.
  destruct (mvp_copy_capb_g_l_entry sb D kn target md _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_g_inv sb D target md _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.
End SoundGueN12.
End WithOrcS.
End NestedMvpBornN15.

(* ---- run 212: host file NestedMvpBornGxS.v ---- *)
(** * Run 117 (T3 / D116-3): consumers of the acceptance with a parametric index oracle

    NestedMvpBornGx.v defines the per-entry cap [mvp_container_capb_atl_gx]
    and the acceptance [mvp_born_okb_guex] with one more parameter, the
    conversion oracle [icv] of the index test.  This file gives

    - the instance at the certified oracle: [mvp_born_okb_gue8] is
      [mvp_born_okb_guex] with [icv := mvp_copy_dv8 Σ]; old implies new
      ([mvp_born_okb_gue8_of_gue]); [mvp_copy_dv8_sound] is the soundness of
      that oracle in every extension [(Σ0, φ)] of a well-formed [Σ0];
    - for an oracle sound in every [(Σ0, φ)] (hypothesis [hicv]), and an
      entry of an accepted table:
      * [copy_subslet_tgt_guex_n15] / [_ok]: the arguments of the key form
        a substitution for the parameters of the container (the statement
        of [copy_subslet_tgt_gue_n15], NestedMvpBornN15.v);
      * [copy_ix_facts_guex] / [_ok]: the index telescope of every body,
        instantiated at the key, is a well-formed context of assumptions
        (the statement of [copy_ix_facts], NestedMvpCtorTyping.v, obtained
        from its generalisation [copy_ix_facts_x] to any sound oracle);
    - the two corollaries at [mvp_copy_dv8]:
      [copy_subslet_tgt_gue8_n15_ok], [copy_ix_facts_gue8_ok].

    - the typing theorems of the born copies.  Section Copy of
      NestedMvpCtorTyping.v and the sections of NestedMvpBornIxC / IxW /
      Typing / Idx / Ctor / Old now take the oracle of the index test as an
      implicit parameter [cvx] with its soundness [mvp_cvx_sound] (sound in
      every extension [(Σ0, φ)]); their old statements are the instances at
      [mvp_copy_cv D], found by a hint.  The acceptance being additive, an
      accepted entry passes the index test with [mvp_copy_cv] or with
      [icv]: [mvp_cv_or] is the disjunction of two oracles, sound when both
      are ([mvp_cv_or_sound], [mvp_cvx_sound_or]), the index test is
      monotone in the oracle ([mvp_copy_indices_wb_mono]) and so every
      accepted entry passes it with the single oracle
      [mvp_cv_or (mvp_copy_cv D) icv] ([mvp_copy_indices_xb_or],
      [copy_ix_wb_guex]); this is the hypothesis [hcix] / the component of
      [hkey] of the consumer theorems at [cvx := mvp_cv_or ..].
      [mvp_copy_cv8] is that oracle at [icv := mvp_copy_dv8];
      [mvp_cvx_sound_cv8] its soundness; [born_field_typed_cv8],
      [born_ctor_idx_any_cv8], [born_ctor_typed_cv8],
      [born_ctor_any_typed_cv8] are the consumer theorems at it.

    NestedMvpBornKey / Body / Cons / BodyCheck are producers: they derive the
    index test from the old acceptance (oracle [mvp_copy_cv]) and are
    unchanged.  Nothing here is wired into the gate.  No new typing rule,
    hypothesis or axiom. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpLateG NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section GE8.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

(** The acceptance with the index oracle [mvp_copy_dv8]. *)
Definition mvp_born_okb_gue8 (Lf : mvp_btab -> LevelSet.t) lk oki cv (b : mvp_bshared) : bool :=
  mvp_born_okb_guex sb Σ kn target md acb (mvp_copy_dv8 Σ) Lf lk oki cv b.

Lemma mvp_born_okb_gue8_of_gue Lf lk oki cv b :
  mvp_born_okb_gue sb Σ kn target md Lf acb lk oki cv b -> mvp_born_okb_gue8 Lf lk oki cv b.
Proof. exact (mvp_born_okb_guex_of_gue sb Σ kn target md acb _ Lf lk oki cv b). Qed.
End GE8.

Section WithOrcS.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The disjunction of two conversion oracles; the index test is monotone
    in its oracle. *)
Definition mvp_cv_or (cv1 cv2 : context -> Sort.t -> term -> term -> bool) : context -> Sort.t -> term -> term -> bool :=
  fun Γ s T B => if cv1 Γ s T B then true else cv2 Γ s T B.

Lemma mvp_cv_or_l (cv1 cv2 : context -> Sort.t -> term -> term -> bool) Γ s T B : cv1 Γ s T B -> mvp_cv_or cv1 cv2 Γ s T B.
Proof. rw /mvp_cv_or. by move=> ->. Qed.

Lemma mvp_cv_or_r (cv1 cv2 : context -> Sort.t -> term -> term -> bool) Γ s T B : cv2 Γ s T B -> mvp_cv_or cv1 cv2 Γ s T B.
Proof. rw /mvp_cv_or. move=> ->. by destruct cv1. Qed.

Lemma mvp_cv_or_sound {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (cv1 cv2 : context -> Sort.t -> term -> term -> bool) :
  mvp_cv_sound Σ cv1 -> mvp_cv_sound Σ cv2 -> mvp_cv_sound Σ (mvp_cv_or cv1 cv2).
Proof.
  intros h1 h2 Γ s T B. rw /mvp_cv_or.
  destruct (cv1 Γ s T B) eqn:e; [intros _; exact (h1 Γ s T B e)|exact (h2 Γ s T B)].
Qed.

Lemma mvp_copy_ix_wb_mono w (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) ue Σ k bc :
  mvp_copy_ix_wb w cv1 ue Σ k bc -> mvp_copy_ix_wb w cv2 ue Σ k bc.
Proof.
  rw /mvp_copy_ix_wb.
  destruct (mvp_copy_ix_cvb cv1 ue Σ k bc) eqn:e.
  { intros _. by rw (mvp_copy_ix_cvb_mono cv1 cv2 hcv ue Σ k bc e). }
  destruct (mvp_copy_ix_cvb cv2 ue Σ k bc); [reflexivity|].
  destruct w; [|discriminate]. destruct ue as [L|]; [|discriminate].
  destruct forallb; [|discriminate].
  exact (mvp_ctx_check_cv_mono _ _ cv1 cv2 hcv _ _).
Qed.

Lemma mvp_copy_indices_wb_mono w (cv1 cv2 : context -> Sort.t -> term -> term -> bool)
  (hcv : forall Γ s T B, cv1 Γ s T B -> cv2 Γ s T B) ue Σ k cmd :
  mvp_copy_indices_wb w cv1 ue Σ k cmd -> mvp_copy_indices_wb w cv2 ue Σ k cmd.
Proof.
  rw /mvp_copy_indices_wb. apply forallb_impl => bc _. apply (mvp_copy_ix_wb_mono w cv1 cv2 hcv).
Qed.

Lemma mvp_copy_indices_xb_or Σ icv ue k cmd : mvp_copy_indices_xb Σ icv ue k cmd ->
  mvp_copy_indices_wb mvp_wx (mvp_cv_or (mvp_copy_cv Σ) icv) ue Σ k cmd.
Proof.
  intros h. destruct (mvp_copy_indices_xb_inv Σ icv ue k cmd h) as [h1|h1].
  - exact (mvp_copy_indices_wb_mono _ _ _ (mvp_cv_or_l _ icv) ue Σ k cmd h1).
  - exact (mvp_copy_indices_wb_mono _ _ _ (mvp_cv_or_r (mvp_copy_cv Σ) _) ue Σ k cmd h1).
Qed.

(** The single oracle of an acceptance at [mvp_copy_dv8]. *)
Definition mvp_copy_cv8 (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cv Σ) (mvp_copy_dv8 Σ).

Lemma mvp_cvx_sound_or {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) icv
  (hicv : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) icv) :
  mvp_cvx_sound Σ0 (mvp_cv_or (mvp_copy_cv Σ0.(declarations)) icv).
Proof.
  intros φ. apply mvp_cv_or_sound; [|exact (hicv φ)].
  exact (mvp_cvx_sound_at (mvp_cvx_sound := mvp_cvx_sound_copy_cv Σ0 wfΣ0) φ).
Qed.

Lemma mvp_cvx_sound_cv8 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cv8 Σ0.(declarations)).
Proof.
  apply (mvp_cvx_sound_or Σ0 wfΣ0). intros φ.
  exact (mvp_cv_d8_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
    (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.

(** The consumer theorems at the oracle [mvp_copy_cv8]. *)
Section Consumers8.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_field_typed_cv8 kn target md ik keys T :=
  born_field_typed (pst := pst) (gcc := gcc) (hup := hup)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_idx_any_cv8 kn target md ik keys T :=
  born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy Σ0.(declarations)) Σ0.(declarations)) (lsc := mvp_lsc0 Σ0.(declarations))
    Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_cv8 kn target md ik keys T :=
  born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy Σ0.(declarations)) Σ0.(declarations)) (lsc := mvp_lsc0 Σ0.(declarations))
    Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_cv8 kn target md ik keys T :=
  born_ctor_any_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy Σ0.(declarations)) Σ0.(declarations)) (lsc := mvp_lsc0 Σ0.(declarations))
    Σ0 kn target md ik keys T wfΣ0.
End Consumers8.

Section SoundGx.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Local Abbreviation D := Σ0.(declarations).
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

(** The certified oracle is sound in every extension of [Σ0]. *)
Lemma mvp_copy_dv8_sound (φ : universes_decl) : mvp_cv_sound (Σ0, φ) (mvp_copy_dv8 D).
Proof.
  exact (mvp_cv_d8_sound (lookup_global D) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl) (mvp_poly_inst_sound (Σ0, φ)) D).
Qed.

Section Entry.
Context (icv : context -> Sort.t -> term -> term -> bool)
  (hicv : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) icv).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hcap : mvp_copy_capb_gx_l sb D kn target md (mvp_acb_n15 D kn target md) icv (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_guex_n15 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_gx_l_entry sb D kn target md _ _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_gx_inv sb D target md _ _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** The index telescopes of the container of an accepted entry. *)
Lemma copy_ix_facts_guex b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  intros hb.
  destruct (mvp_copy_capb_gx_l_entry sb D kn target md _ _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_gx_inv sb D target md _ _ _ _ _ _ _ _ hatl) as [_ [_ hix]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  destruct (mvp_copy_indices_xb_inv D icv ue e.1 cmd hix) as [h|h].
  - exact (copy_ix_facts (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
  - exact (copy_ix_facts_x (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons icv (hicv _) (hicv _) b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
Qed.

(** The hypothesis [hcix] of the consumer theorems at the single oracle. *)
Lemma copy_ix_wb_guex :
  {ue | (ue = None \/ ue = Some (Lf b.(bsh_T))) /\
        mvp_copy_indices_wb mvp_wx (mvp_cv_or (mvp_copy_cv D) icv) ue D e.1 cmd}.
Proof.
  destruct (mvp_copy_capb_gx_l_entry sb D kn target md _ _ _ b e cmd hcap he hcm) as [ue [hueo hat]].
  exists ue. split; [exact hueo|].
  destruct (mvp_container_capb_atl_gx_inv sb D target md _ _ _ _ _ _ _ _ hat) as [_ [_ hx]].
  exact (mvp_copy_indices_xb_or D icv ue e.1 cmd hx).
Qed.
End Entry.

(** From the acceptance itself. *)
Section Ok.
Context (icv : context -> Sort.t -> term -> term -> bool)
  (hicv : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) icv).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ)).
Context lk oki cv
  (hok : mvp_born_okb_guex sb D kn target md (mvp_acb_n15 D kn target md) icv Lf lk oki cv b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Lemma copy_subslet_tgt_guex_n15_ok (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  exact (copy_subslet_tgt_guex_n15 icv sb Lf b hmt0r hue
    (mvp_born_okb_guex_copy sb D kn target md _ icv Lf lk oki cv b hok) e he cmd hico hcm hcons wfΣt).
Qed.

Lemma copy_ix_facts_guex_ok b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  exact (copy_ix_facts_guex icv hicv sb Lf b hue
    (mvp_born_okb_guex_copy sb D kn target md _ icv Lf lk oki cv b hok) e he cmd hcm hcons b0 bc).
Qed.
End Ok.

(** At the certified oracle. *)
Section Ok8.
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ)).
Context lk oki cv
  (hok : mvp_born_okb_gue8 sb D kn target md (mvp_acb_n15 D kn target md) Lf lk oki cv b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Theorem copy_subslet_tgt_gue8_n15_ok (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  exact (copy_subslet_tgt_guex_n15_ok (mvp_copy_dv8 D) sb Lf b hmt0r hue lk oki cv hok e he cmd hico hcm hcons wfΣt).
Qed.

Theorem copy_ix_facts_gue8_ok b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  exact (copy_ix_facts_guex_ok (mvp_copy_dv8 D) mvp_copy_dv8_sound sb Lf b hue lk oki cv hok e he cmd hcm hcons b0 bc).
Qed.
End Ok8.
End SoundGx.
End WithOrcS.
