(* Distributed under the terms of the MIT license. *)
(** * Run 140: link L6b, the pre-environment pass at the model level

    The born route compiles [md2 := mvp_norm_block_g nfl lk ncs kn md1] with
    [md1 := mvp_zeta_block kn mdA] (for the born step, [mdA = mvp_np_md md']).
    [born_pass_model] transports a model of [(kn, md2) :: rest] back to a
    model of [(kn, mdA) :: rest]: the normalising pass by
    [nb_env_model_cons_tele] (field conversions [mvp_norm_g_fields]), then
    the zeta pass by [zb_env_model_cons].  It is generic in the model of
    [md2] (L6a provides it) and in the table [ncs]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive SupportedDec.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedSupportedTarget ModelNestedGenv ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedNewInd ModelTypedOccurrences ConsistencySpec.
From MetaRocq.SetModel Require Import NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn.
From MetaRocq.SetModel Require Import NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.

Set Default Goal Selector "!".

Module ModelNestedBornPass (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedEnv.ModelNestedEnv Z C.

Theorem born_pass_model {cf : checker_flags} (nfl : mvp_nfl) univs retro rest kn (mdA md1 md2 : mutual_inductive_body)
  (ncs : list (term × mvp_nc)) (g0 g : genv) :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro rest ->
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) g ->
  genv_agree (fun c => negb (kn == c)) g g0 ->
  on_udecl univs mdA.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdA.(ind_universes)) kn mdA ->
  mvp_nocase_block kn mdA -> mvp_zeta_block kn mdA = Some md1 ->
  mvp_norm_block_g nfl (mvp_norm_lk rest kn md1) ncs kn md1 = Some md2 ->
  mdA.(ind_bodies) <> [] -> mdA.(ind_universes) = Monomorphic_ctx -> mdA.(ind_variance) = None ->
  closedu_mindb md1 -> closedu_mindb md2 ->
  (forall i b, nth_error mdA.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl mdA) :: rest) retro)) mdA b) ->
  (forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro)) md1 b) ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl mdA) :: rest) retro) (zeta_genv g kn mdA).
Proof.
  intros hu hrest hfresh IH m2 agree hud hon hnc hz hn ne mono hnov cl1 cl2 clA cl1'.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have wft : wf (positivity_criterion := mvp_triv_pc) (mk_global_env univs rest retro)
    := wf_production_transfer mvp_triv_accepts _ wfr.
  have huni := zt_univs _ _ _ hz.
  have oiz := mvp_zeta_on_inductive (gcc := structural_guard_checker_correct) kn
                (mk_global_env univs rest retro, mdA.(ind_universes)) mdA md1
                (wf_arities_env hu hrest hfresh hud hon) hon hz.
  have hud1 : on_udecl univs md1.(ind_universes) by rewrite huni.
  have wfaz : wf (positivity_criterion := mvp_triv_pc)
                (arities_env (mk_global_env univs rest retro, md1.(ind_universes)) kn md1).1.
  { rewrite /arities_env (mvp_zeta_arities _ _ _ hz).
    exact (wf_production_transfer mvp_triv_accepts _ (wf_arities_env hu hrest hfresh hud hon)). }
  have oiz' : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (mk_global_env univs rest retro, md1.(ind_universes)) kn md1
    by rewrite huni; exact oiz.
  have ne1 : md1.(ind_bodies) <> [].
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [_ [_ [_ eb]]]]]]]].
    have hf := Forall2_length (mvp_omapi_Forall2 _ _ _ _ eb). intros e. rewrite e in hf.
    destruct (ind_bodies mdA); [exact (ne eq_refl)|discriminate]. }
  have mono1 : md1.(ind_universes) = Monomorphic_ctx by rewrite huni.
  have hnov1 : md1.(ind_variance) = None.
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rewrite -e6 in hnov. exact hnov. }
  destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni2 hvar hbod hpa hvok]].
  have m1 : realized_env_model (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro) g.
  { apply (nb_env_model_cons_tele univs retro rest kn md1 md2 g0 g wfr hfresh IH m2 agree hud1 mono1
             (mvp_norm_nb_block_g _ _ _ _ _ _ hn) hnov1 cl1 cl2 cl1').
    - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
      rewrite /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
    - exact (mvp_norm_args_assumptions_g _ _ _ _ _ _ hn).
    - intros w i b b' k c c' hw hi hi' hk hk'.
      apply (tconv_tele_ceqv (mk_global_env univs ((kn, InductiveDecl md2) :: rest) retro) _ md1.(ind_universes) w).
      + exact (snd (realized_sound_in _ _ md1.(ind_universes) (mk_global_env univs rest retro) m2 wfr eq_refl)).
      + exact hw.
      + exact (mvp_norm_g_fields (gcc := structural_guard_checker_correct) (pc0 := mvp_triv_pc) (pst0 := mvp_triv_pst) nfl univs retro rest kn md1 md2 ncs
                 wft hfresh hud1 wfaz oiz' hn ne1 i b b' k c c' hi hi' hk hk'). }
  exact (zb_env_model_cons univs retro rest kn mdA md1 g0 g hfresh IH m1 agree hud hz hnc hnov clA).
Qed.

End ModelNestedBornPass.
