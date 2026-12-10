(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Require MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.ModelSets.
Require MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp MetaRocq.SetModel.Core.ModelSound.
Require MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Mutual.Instance.SupportedDec.
Require MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer.
Require MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedGenv.
Require MetaRocq.SetModel.Nested.ModelNestedEnvCons MetaRocq.SetModel.Nested.ModelGenericBlockRealization.
Require MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelTypedOccurrences.
Require MetaRocq.SetModel.ConsistencySpec MetaRocq.SetModel.Nested.NestedMvpNorm.
Require MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock.
Require MetaRocq.SetModel.Nested.NestedMvpNormPassOn MetaRocq.SetModel.Nested.NestedMvpZeta.
Require MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock.
Require MetaRocq.SetModel.Nested.ModelNestedEnv MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.

Module ModelNestedBornPass.
(** * Run 140: link L6b, the pre-environment pass at the model level

    The born route compiles [md2 := mvp_norm_block_g nfl lk ncs kn md1] with
    [md1 := mvp_zeta_block kn mdA] (for the born step, [mdA = mvp_np_md md']).
    [born_pass_model] transports a model of [(kn, md2) :: rest] back to a
    model of [(kn, mdA) :: rest]: the normalising pass by
    [nb_env_model_cons_tele] (field conversions [mvp_norm_g_fields]), then
    the zeta pass by [zb_env_model_cons].  It is generic in the model of
    [md2] (L6a provides it) and in the table [ncs]. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault.
Import MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuard.
Import MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.ModelSets MetaRocq.SetModel.Core.ModelPCUICLemmas MetaRocq.SetModel.Core.ModelInterp.
Import MetaRocq.SetModel.Core.ModelSound MetaRocq.SetModel.Mutual.ModelGlobal MetaRocq.SetModel.Core.ModelInductive MetaRocq.SetModel.Mutual.Instance.SupportedDec.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMutualDeclarations MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget MetaRocq.SetModel.Nested.NestedSupportedTarget MetaRocq.SetModel.Nested.ModelNestedGenv MetaRocq.SetModel.Nested.ModelNestedEnvCons.
Import MetaRocq.SetModel.Nested.ModelGenericBlockRealization MetaRocq.SetModel.Nested.ModelNestedNewInd MetaRocq.SetModel.Nested.ModelTypedOccurrences MetaRocq.SetModel.ConsistencySpec.
Import MetaRocq.SetModel.Nested.NestedMvpNorm MetaRocq.SetModel.Nested.NestedMvpNormPass MetaRocq.SetModel.Nested.ModelNestedNormBlock MetaRocq.SetModel.Nested.NestedMvpNormPassOn.
Import MetaRocq.SetModel.Nested.NestedMvpZeta MetaRocq.SetModel.Nested.NestedMvpZetaTyping MetaRocq.SetModel.Nested.ModelNestedZetaBlock MetaRocq.SetModel.Nested.ModelNestedEnv.
Import MetaRocq.SafeChecker.GuardChecker.PCUICStructuralGuardCorrect.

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
  have hud1 : on_udecl univs md1.(ind_universes) by rw huni.
  have wfaz : wf (positivity_criterion := mvp_triv_pc)
                (arities_env (mk_global_env univs rest retro, md1.(ind_universes)) kn md1).1.
  { rw /arities_env (mvp_zeta_arities _ _ _ hz).
    exact (wf_production_transfer mvp_triv_accepts _ (wf_arities_env hu hrest hfresh hud hon)). }
  have oiz' : on_inductive (pc := mvp_triv_pc) (lift_typing typing) (mk_global_env univs rest retro, md1.(ind_universes)) kn md1
    by rw huni; exact oiz.
  have ne1 : md1.(ind_bodies) <> [].
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [_ [_ [_ eb]]]]]]]].
    have hf := Forall2_length (mvp_omapi_Forall2 _ _ _ _ eb). intros e. rw e in hf.
    destruct (ind_bodies mdA); [exact (ne eq_refl)|discriminate]. }
  have mono1 : md1.(ind_universes) = Monomorphic_ctx by rw huni.
  have hnov1 : md1.(ind_variance) = None.
  { destruct (mvp_zeta_block_inv _ _ _ hz) as [_ [_ [_ [_ [_ [e6 _]]]]]]. rw -e6 in hnov. exact hnov. }
  destruct (mvp_norm_block_g_inv _ _ _ _ _ _ hn) as [[hfin hnp hnpr hpar] [huni2 hvar hbod hpa hvok]].
  have m1 : realized_env_model (mk_global_env univs ((kn, InductiveDecl md1) :: rest) retro) g.
  { apply (nb_env_model_cons_tele univs retro rest kn md1 md2 g0 g wfr hfresh IH m2 agree hud1 mono1
             (mvp_norm_nb_block_g _ _ _ _ _ _ hn) hnov1 cl1 cl2 cl1').
    - apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) hpa d hd).
      rw /SupportedNestedSpec.is_assumption. now destruct (decl_body d).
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
End ModelNestedBornPass.

(* ---- run 212: host file ModelNestedTauSourceG.v ---- *)
(** * The source block read through τ, generic in the compiled block (run 71)

    A copy of Section [TContainer] of [ModelNestedTauSource], where the
    compiled block [mt] is a section variable described by a few equations
    (parameters, universes, original bodies, copy bodies of the old keys),
    and where the per-copy certificate ([certs], [blk], [caps_copies],
    [copy]) is replaced by per-key facts and one realization hypothesis
    [kx_real] (the conclusion of [tau_copy_realization]).  The original
    section is untouched; its instance proves [kx_real] in
    [tau_compile_kx_real].

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpLamX NestedMvpInferX.
From MetaRocq.SetModel Require NestedMvpConv NestedMvpConvD NestedMvpCvLead.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICWeakeningTyp.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping.
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpILead ModelNestedMvpCorr.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import NestedMvpArgsMt ModelNestedTauSource ModelNestedTauNewInd.
Import ModelNestedTauSourceG.ModelNestedBornPass.

Set Default Goal Selector "!".

Module ModelNestedTauSourceG (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornPass.ModelNestedBornPass Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module TauSourceG.
Import TauSource.

(** ** Run 71: the key-argument checks read at an arbitrary block [mt0] *)
Section ArgsMtG.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (ue : option LevelSet.t) (D : global_declarations) (target : kername) (md : mutual_inductive_body)
  (mt0 : mutual_inductive_body).

Lemma mvp_dargs_go_mt_in caps ui prev safe args ps a :
  mvp_dargs_go_mt ue D target md mt0 caps ui prev safe args ps -> In a args ->
  exists p, mvp_arg_capb_mt ue D target md mt0 caps ui a p.
Proof.
  elim: args ps prev safe => [|a0 args ih] [|p ps] prev safe //=.
  move=> /andP [/andP [_ h1] h2] [<-|hin]; [by exists (mvp_inst_decl ui prev p)|exact (ih _ _ _ h2 hin)].
Qed.

Lemma mvp_args_capb_mt_in caps k cmd a : mvp_args_capb_mt ue D target md mt0 caps k cmd -> In a k.2 ->
  exists p, mvp_arg_capb_mt ue D target md mt0 caps k.1.2 a p.
Proof.
  rw /mvp_args_capb_mt /mvp_args_r11_capb_mt /mvp_dargs_capb_mt. move=> /orP [/andP [h _]|/andP [h _]] hin.
  - move: h. generalize (List.rev (ind_params cmd)). elim: (k.2) hin => [|a0 l ih] hin [|p ps] //=.
    move=> /andP [h1 h2]. destruct hin as [<-|hin]; [by exists p|exact (ih hin _ h2)].
  - exact (mvp_dargs_go_mt_in _ _ _ _ _ _ _ h hin).
Qed.

Lemma mvp_lamupc_arg_mb_mt_inv caps ui a p : mvp_lamupc_arg_mb_mt ue D target md mt0 caps ui a p = true ->
  ∑ na na' sA b c j bd A rs body,
    a = tLambda na sA (Sort.super b) A (tSort b) body /\
    subst_instance ui p.(decl_type) = tProd na' sA (Sort.super b) A (tSort b) /\
    mvp_noup body = false /\
    mvp_upc ue body b =
      Some (c, tInd (mkInd target j) (mvp_instance md) (mvp_params_at #|md.(ind_params)| (S #|caps|) ++ rs)) /\
    na'.(binder_relevance) = na.(binder_relevance) /\
    closedu 0 A /\ mvp_ufreeb ue A /\ closedn 0 A /\ mvp_check (lookup_global D) mvp_mono_inst [] A (tSort sA) /\
    relevance_of_sort sA = na.(binder_relevance) /\ #|md.(ind_bodies)| <= j /\
    nth_error mt0.(ind_bodies) j = Some bd /\ bd.(ind_sort) = c /\
    mvp_rel_inst_check (md.(ind_params) ,,, nested_binders_context caps ,, vass na sA A) rs
      (subst_telescope (List.rev (mvp_params_at #|md.(ind_params)| (S #|caps|))) 0
        (List.rev (subst_instance (mvp_instance md) bd.(ind_indices)))) /\
    forallb2 (mvp_lccap_typeb target A caps) rs (List.rev bd.(ind_indices)).
Proof.
  rw /mvp_lamupc_arg_mb_mt. destruct a; try discriminate. destruct a2; try discriminate.
  destruct (subst_instance ui (decl_type p)) eqn:ep; try discriminate. destruct t2; try discriminate.
  destruct (mvp_noup a3) eqn:hn; [discriminate|].
  case: ifP => // e1. case: ifP => // e2. case: ifP => // e3.
  apply eqb_eq in e1, e2, e3. subst.
  lazymatch goal with |- context [mvp_upc _ a3 ?b] => destruct (mvp_upc _ a3 b) as [[c x]|] eqn:hu; [|discriminate] end.
  case: ifP => // hcl h.
  destruct (mvp_lamccopyref_arg_mb_mt_inv ue D target md mt0 _ _ _ _ h)
    as (xna & xna' & xsA & xb & j & bd & xA & rs & ea & ep' & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hri & hty).
  cbn [decl_type vass] in ep'. rw (PCUICUnivSubst.closedu_subst_instance ui _ hcl) in ep'.
  injection ea as ? ? _ ? ? ?. injection ep' as ? ? _ ? _. subst.
  repeat eexists; first [reflexivity | eassumption | idtac].
Qed.

Lemma mvp_upcopy_arg_mb_mt_noup caps ui a p : mvp_upcopy_arg_mb_mt ue target md mt0 caps ui a p = true ->
  mvp_noup a = false.
Proof. intros h. destruct (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ h) as (? & ? & ? & hn & _). exact hn. Qed.

End ArgsMtG.

Section TContainerG.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hg0 : genv_ok g0) (gt : genv) (hgt : genv_ok gt)
  (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
(* Run 27: the run 26 hypothesis [mvp_cx = false] is gone: the lambda case
   of [tau_inner_arg] also reads the C3 capture [0] (the lambda variable). *)
(* Run 71: the compiled block is generic, described by equations. *)
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes))
  (mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md|
       (mvp_params md) j (mvp_original_body rest kn tg md b)))
  (mt_copy : forall k cmd b bc, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     nth_error cmd.(ind_bodies) b = Some bc -> bc.(ind_indices) = [] ->
     ∑ B, nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base rest kn tg md k + b)) = Some B ×
       List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md k)).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let g' := tau_target_genv_at gt tg mt caps.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (nopi : tau_nopib tg mt xpredT = true)
  (orig_okb : forall i b', i < #|md.(ind_bodies)| -> nth_error mt.(ind_bodies) i = Some b' ->
     forallb (fun cd => tau_fields_okb tg mt 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices)) b'.(ind_ctors) = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.
(* Run 71: the per-key facts and the per-copy realization ([kx_real], the
   conclusion of [tau_copy_realization]) replace [copy], [blk], [certs],
   [caps_copies]. *)
Context
  (kx_cu : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     closedu_instance 0 k.1.2 = true)
  (kx_args : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
       mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true))
  (kx_ccl : mvp_caps_closedb rest kn tg md = true)
  (kx_real : forall k cmd b J Bs cs Is, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     mvp_icontainer cmd = true -> #|k.2| = ind_npars cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some J -> #|Bs| = np -> pars_fit gt mt w Bs ->
     #|cs| = #|mvp_key_caps rest kn tg md k| ->
     (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
     tau_img gt tg mt xpredT caps [] v Bs J (cs ++ Is) ≡
     iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs cs)) k.2) Is).

(** A term checked in the rest of the environment does not mention the target. *)
Lemma tau_free_of_check ue (hue : mvp_ue_ok ue (global_levels univs)) x T :
  mvp_check (lookup_global rest) mvp_mono_inst [] x T -> mvp_ufreeb ue x -> tau_free tg 0 x = true.
Proof.
 intros hck hfree.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 have ht : (Σr, φ) ;;; [] |- x : T.
 { exact (mvp_check_sound _ _ (Σr, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _ hck localenv_nil (mvp_ufreeb_wf _ ue x hue' hfree)). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1 as hw.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** E2 stage 1b: the same from a typing derivation. *)
Lemma tau_free_of_typing x T : (Σr, φ) ;;; [] |- x : T -> tau_free tg 0 x = true.
Proof.
 intros ht.
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1 as hw.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_target_npars : mt.(ind_npars) = np.
Proof. exact mt_npars. Qed.

(** The hole of an accepted opaque-key argument is target-free outside the
    hole variable. *)
Lemma tau_hole_inv m ui a p : mvp_hole_arg_mb rest tg md m ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md m j] 0 a0 /\
    tau_free tg 1 a0 = true.
Proof.
 intros hh.
 destruct (mvp_hole_arg_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c1 & cu & hi & hs & cT & cuT & hck).
 have ht : (Σr, φ) ;;; [mvp_hole_decl b.(ind_sort)] |- a0 : lift0 1 (subst_instance ui p.(decl_type)).
 { exact (mvp_check_x_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hck). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a0 _ ht).1 as hw.
 exists j, b, a0. split; [exact hb|split; [reflexivity|]].
 unfold tau_free. refine (wfm_impl _ _ 1 a0 _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** A target-free hole filled at [k] can only produce a target reference
    by being the hole itself. *)
Lemma tau_subst_ind_hole k H a0 ind u args : tau_free tg (S k) a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof.
 destruct a0; cbn; try discriminate.
 - intros _. destruct (Nat.leb_spec k n); [|discriminate].
   destruct (n - k) as [|[|]]; cbn; [|discriminate|discriminate]. intros e _. exact e.
 - intros hf [= -> _ _] e. move: hf. rw e eqb_refl. discriminate.
Qed.

(** An accepted opaque-key argument is not a reference to a copy, nor a
    lambda over one (copies come after the original bodies). *)
Lemma tau_hole_not_copy m ui a p J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_inv m ui _ p hh) as (j & b & a0 & hb & ea & hf).
 have e := tau_subst_ind_hole 0 _ a0 _ _ _ hf (eq_sym ea) eq_refl.
 rw lift0_id /mvp_hole_ref in e. injection e as ej _ _.
 apply nth_error_Some_length in hb. lia.
Qed.

Lemma tau_hole_not_lamcopy m ui a p na sA sS A B J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_inv m ui _ p hh) as (j & b & a0 & hb & ea & hf).
 destruct a0; cbn in ea; try discriminate.
 - destruct n as [|[|n]]; cbn in ea; try discriminate.
 - injection ea as _ _ _ _ _ ea. move: hf. cbn. move=> /andP [_ hf].
   have e := tau_subst_ind_hole 1 _ a0_3 _ _ _ hf (eq_sym ea) eq_refl.
   rw /mvp_hole_ref in e. cbn in e. injection e as ej _ _.
   apply nth_error_Some_length in hb. lia.
Qed.

(** Run 18 (M3b): the parameter-open hole arm.  Its context is well formed
    in [Σr] and [a0] is typed under it and the hole. *)
Lemma tau_hole_p_typed capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    closedu 0 a0 /\ mvp_sort_free b.(ind_sort) /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg (S #|mvp_hole_pctx md capsk|) a0 = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)) ∥.
Proof.
 intros hh.
 destruct (mvp_hole_arg_p_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & cu & hi & hs & cT & cuT & hinf & ha & hcu & hwc & hck).
 set (Γ := mvp_hole_pctx md capsk) in *.
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γ localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; Γ ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)).
 { exact (mvp_check_x_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) Γ _ _ _ hs wfΓ hck). }
 destruct (mvp_infer_xa _ _ _ [] _) as [T0|] eqn:hT0; [|discriminate].
 have hT : (Σr, φ) ;;; [] |- subst_instance ui p.(decl_type) : T0.
 { exact (mvp_infer_xa_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) _ [] _ hT0 localenv_nil). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a0 _ ht).1 as hw.
 exists j, b, a0. repeat split; try assumption.
 - exact (tau_free_of_typing _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a0 _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_hole_p_inv capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0 K, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    tau_free tg K a0 = true.
Proof.
 intros hh. destruct (tau_hole_p_typed capsk ui a p hh) as (j & b & a0 & hb & ea & _ & _ & _ & _ & _ & _ & hf & _).
 by exists j, b, a0, (S #|mvp_hole_pctx md capsk|).
Qed.

(** [tau_subst_ind_hole] at any closedness level. *)
Lemma tau_subst_ind_hole_g K k H a0 ind u args : tau_free tg K a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof.
 destruct a0; cbn; try discriminate.
 - intros _. destruct (Nat.leb_spec k n); [|discriminate].
   destruct (n - k) as [|[|]]; cbn; [|discriminate|discriminate]. intros e _. exact e.
 - intros hf [= -> _ _] e. move: hf. rw e eqb_refl. discriminate.
Qed.

Lemma tau_hole_p_not_copy capsk ui a p J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_p_inv capsk ui _ p hh) as (j & b & a0 & K & hb & ea & hf).
 have e := tau_subst_ind_hole_g K 0 _ a0 _ _ _ hf (eq_sym ea) eq_refl.
 rw lift0_id /mvp_hole_ref in e. injection e as ej _ _.
 apply nth_error_Some_length in hb. lia.
Qed.

Lemma tau_hole_p_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_p_inv capsk ui _ p hh) as (j & b & a0 & K & hb & ea & hf).
 destruct a0; cbn in ea; try discriminate.
 - destruct n as [|[|n]]; cbn in ea; try discriminate.
 - injection ea as _ _ _ _ _ ea. move: hf. cbn. move=> /andP [_ hf].
   have e := tau_subst_ind_hole_g _ 1 _ a0_3 _ _ _ hf (eq_sym ea) eq_refl.
   rw /mvp_hole_ref in e. cbn in e. injection e as ej _ _.
   apply nth_error_Some_length in hb. lia.
Qed.

(** Run 21 (ruling 3): the open arm.  Its context is well formed in [Σr]
    and the argument is typed under it, so it does not mention [tg]. *)
Lemma tau_open_typed capsk ui a p : mvp_open_arg_mb rest md capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 destruct (mvp_open_arg_mb_inv rest md capsk ui a p hh) as (cu & cT & cuT & hinf & ha & hcu & hwc & hck).
 set (Γ := mvp_hole_pctx md capsk) in *.
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γ localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; Γ |- a : subst_instance ui p.(decl_type).
 { exact (mvp_check_x_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) Γ _ _ hck wfΓ). }
 destruct (mvp_infer_xa _ _ _ [] _) as [T0|] eqn:hT0; [|discriminate].
 have hT : (Σr, φ) ;;; [] |- subst_instance ui p.(decl_type) : T0.
 { exact (mvp_infer_xa_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) _ [] _ hT0 localenv_nil). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a _ ht).1 as hw.
 repeat split; try assumption.
 - exact (tau_free_of_typing _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_open_not_copy capsk ui a p J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_typed capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_typed capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

(** Run 35 (N3): the open arm at the lift-aware inference
    ([mvp_open_arg_ib]) gives the same facts as the run 21 arm: the
    context of parameters and captures is well formed in [Σr]
    ([mvp_ctx_check_cv_sound]), the parameter type is a type in the empty
    context and the argument is typed under the context, up to the
    copy-side oracle, which is sound in [Σr].  Nothing is asked of the
    model beyond the typing derivation. *)
Lemma tau_open_g_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (cv : context -> Sort.t -> term -> term -> bool)
    (hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) cv) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_spec ue rest md cv b capsk ui a p ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros (L & s & (eL & cu & cT & cuT & ha & hcu & hlv & hwc & hinf & hck)).
 set (Γ := mvp_hole_pctx md capsk) in *.
 set (T := subst_instance ui p.(decl_type)) in *.
 have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
 { have hh' := hue. rw eL in hh'. intros l hl. apply LevelSet.union_spec. right. exact (hh' l hl). }
 destruct (mvp_levels_xpb_wf (Σr, φ) L b hb a T Γ hL hlv) as (hwa & hwT & huΓ).
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := NestedMvpCvLead.mvp_ctx_check_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs [] Γ hwc localenv_nil huΓ.
   move: w0. rw app_context_nil_l. exact id. }
 have hT : (Σr, φ) ;;; [] |- T : tSort s.
 { exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
     T [] _ hinf localenv_nil hwT). }
 have hTΓ : (Σr, φ) ;;; Γ |- T : tSort s.
 { exact (PCUICWeakeningTyp.weaken_ctx (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σ := (Σr, φ)) (wfΣ := wfr) (Γ := []) Γ wfΓ hT). }
 have ht : (Σr, φ) ;;; Γ |- a : T.
 { move: hck. rw /NestedMvpConv.mvp_check_cvi.
   destruct (NestedMvpConv.mvp_infer_cv (lookup_global rest) mvp_poly_inst cv Γ a) as [T0|] eqn:hia; [|discriminate].
   intros hc.
   have ta : (Σr, φ) ;;; Γ |- a : T0.
   { exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
       a _ _ hia wfΓ hwa). }
   exact (NestedMvpConv.mvp_cmp_cv_sound (Σr, φ) _ hcvs _ s a T0 T hc wfΓ ta hTΓ). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a _ ht).1 as hw.
 repeat split; try assumption.
 - exact (tau_free_of_typing _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_open_i_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_wb ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (NestedMvpCvLead.mvp_copy_cv rest).
 { exact (NestedMvpConv.mvp_cv_ext_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
 exact (tau_open_g_typed ue hue _ hcvs b hb capsk ui a p (mvp_open_arg_wb_spec ue rest md b capsk ui a p hh)).
Qed.

(** Run 45 (D2, step (d)): the open arm at the extended oracle
    [mvp_copy_dv] ([mvp_open_arg_db]) gives the same facts; the oracle is
    sound in [Σr] ([mvp_cv_d2_sound]). *)
Lemma tau_open_d_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_db ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (mvp_copy_dv rest).
 { exact (NestedMvpConvD.mvp_cv_d2_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
 exact (tau_open_g_typed ue hue _ hcvs b hb capsk ui a p (mvp_open_arg_db_inv ue rest md b capsk ui a p hh)).
Qed.

Lemma tau_open_d_not_copy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_d_typed ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_d_not_lamcopy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_d_typed ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

Lemma tau_open_i_not_copy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_i_typed ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_i_not_lamcopy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_i_typed ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

Lemma tau_hole_x_not_copy capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - exact (tau_hole_not_copy _ _ _ _ _ _ _ h).
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
  + exact (tau_hole_p_not_copy _ _ _ _ _ _ _ h).
  + intros _. exact (tau_open_not_copy _ _ _ _ _ _ _ h).
Qed.

Lemma tau_hole_x_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - exact (tau_hole_not_lamcopy _ _ _ _ _ _ _ _ _ _ _ _ h).
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
  + exact (tau_hole_p_not_lamcopy _ _ _ _ _ _ _ _ _ _ _ _ h).
  + intros _. exact (tau_open_not_lamcopy _ _ _ _ _ _ _ _ _ _ _ _ h).
Qed.

(** Run 17 (M3a): two syntactic facts of the domain fragment [mvp_wfct]. *)
Lemma tau_wfct_wfm (P : kername -> bool) k t : (forall c, c <> tg -> P c) -> mvp_wfct tg k t -> wfm P k t.
Proof.
 intros hP. induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
 - move/andP: h => [h1 h2]. apply/andP; split; auto.
 - apply hP. intros e. by rw e eqb_refl in h.
 - move/andP: h => [hn ha]. apply/andP; split.
   + apply hP. intros e. by rw e eqb_refl in hn.
   + match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in ha |- *; [reflexivity|].
     move/andP: ha => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Lemma tau_ne_tg (c : kername) : c <> tg -> negb (c == tg).
Proof. intros hc. destruct (c == tg) eqn:e; [|reflexivity]. exfalso. apply hc. exact (eqb_eq _ _ e). Qed.

(** Run 43: a lambda domain accepted by [mvp_dom_wb] is typed in the
    environment without the block, hence free of the target. *)
Lemma tau_free_of_dom ue (hue : mvp_ue_ok ue (global_levels univs)) A s :
  mvp_dom_wb ue rest A s = true -> tau_free tg 0 A = true.
Proof.
 rw /mvp_dom_wb. destruct (mvp_dom_okb ue rest A s) eqn:h.
 - intros _. move: h. rw /mvp_dom_okb. move=> /andP [/andP [/andP [_ hfree] _] hck].
   exact (tau_free_of_check ue hue _ _ hck hfree).
 - intros hi. destruct (mvp_dom_ib_inv _ _ _ _ hi) as (L & eL & hcu & hcl & hlv & hinf).
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh' := hue. rw eL in hh'. intros l hl. apply LevelSet.union_spec. right. exact (hh' l hl). }
   have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (NestedMvpCvLead.mvp_copy_cv rest).
   { exact (NestedMvpConv.mvp_cv_ext_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
   refine (tau_free_of_typing A (tSort s) _).
   exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
       A [] _ hinf localenv_nil (NestedMvpInfer.mvp_levels_wb_wf (Σr, φ) L _ hL hlv)).
Qed.

(** Run 39 (D1): a target-free term is not a lifted target reference. *)
Lemma tau_free_strip_copy k a J u args : tau_free tg k a = true -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof.
 induction a in k |- *; cbn [mvp_strip_up]; try discriminate.
 all: intros hf hs; first
   [ inversion hs; subst; move: hf; rw /tau_free /=; rw eqb_refl; discriminate
   | match goal with IH : forall k, tau_free tg k _ = true -> _ |- _ => exact (IH k hf hs) end ].
Qed.

(** A target-free hole filled at [k] can only produce a lifted target
    reference by being the hole itself. *)
Lemma tau_subst_strip_hole K k H a0 J u args : tau_free tg K a0 = true ->
  mvp_strip_up (subst [H] k a0) = tInd (mkInd tg J) u args -> mvp_strip_up (lift0 k H) = tInd (mkInd tg J) u args.
Proof.
 induction a0 in K |- *; cbn [subst mvp_strip_up]; try discriminate.
 all: intros hf hsx.
 all: first
  [ match goal with IH : forall K, tau_free tg K _ = true -> _ |- _ => exact (IH K hf hsx) end
  | injection hsx; intros _ _ e1; exfalso; refine (tau_free_strip_copy K _ J _ _ hf _); cbn [mvp_strip_up]; rw e1; reflexivity
  | match type of hsx with context [Nat.leb ?x ?y] => destruct (Nat.leb_spec x y) end;
    [ match type of hsx with context [?x - ?y] => destruct (x - y) as [|[|]] end; cbn in hsx;
      [exact hsx|discriminate hsx|discriminate hsx]
    | cbn in hsx; discriminate hsx ] ].
Qed.

Lemma tau_hole_x_not_upcopy capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof.
 intros h hJ hs. move: h. rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - destruct (tau_hole_inv _ ui _ p h) as (j & b & a0 & hb & ea & hf). rw ea in hs.
   have e := tau_subst_strip_hole _ 0 _ a0 _ _ _ hf hs. rw lift0_id /mvp_hole_ref in e. cbn [mvp_strip_up] in e.
   injection e; intros; subst. apply nth_error_Some_length in hb. lia.
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
   + destruct (tau_hole_p_inv capsk ui _ p h) as (j & b & a0 & K & hb & ea & hf). rw ea in hs.
     have e := tau_subst_strip_hole _ 0 _ a0 _ _ _ hf hs. rw lift0_id /mvp_hole_ref in e. cbn [mvp_strip_up] in e.
     injection e; intros; subst. apply nth_error_Some_length in hb. lia.
   + destruct (tau_open_typed capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _). exact (tau_free_strip_copy _ _ _ _ _ hf hs).
Qed.

(** Run 39 (D1): a lifted reference to a copy is accepted by the capture
    gate only through the lifted copy reference class. *)
Lemma tau_capb_upcopy_only ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p J u args :
  mvp_noup a = false -> mvp_strip_up a = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb_mt ue rest tg md mt capsk ui a p = true -> mvp_upcopy_arg_mb_mt ue tg md mt capsk ui a p = true.
Proof.
 intros hnu hs hJ. rw mvp_arg_capb_mt_orb.
 move/orP => [h|/andP [_ h]].
 2:{ (* run 55: the run 51 lambda class is not a lift *)
     exfalso.
     destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & ea & _).
     rw ea in hnu. discriminate hnu. }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ (* run 49: the lambda class is not a lift *)
     exfalso.
     destruct (mvp_lamupc_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & ea & _).
     rw ea in hnu. discriminate hnu. }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ exfalso. destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ h) as [h'|[_ h']].
     - eapply mvp_clamn_spec_strip_copy; [eapply mvp_clamn_arg_ibP; exact h'|exact hs|exact hJ].
     - destruct (tau_open_d_typed ue hue _ mvp_px_ok capsk ui _ p h') as (_ & _ & _ & _ & _ & hf & _).
       exact (tau_free_strip_copy _ _ _ _ _ hf hs). }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ exfalso. destruct (tau_open_i_typed ue hue _ mvp_px_ok capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
     exact (tau_free_strip_copy _ _ _ _ _ hf hs). }
 move/orP: h => [h|/andP [_ h]]; [|exact h].
 exfalso. move/orP: h => [h|h].
 2:{ eapply mvp_clamn_spec_strip_copy; [eapply mvp_s2_arg_mb_spec; exact h|exact hs|exact hJ]. }
 move/orP: h => [h|h]; [|exact (tau_hole_x_not_upcopy _ _ _ _ _ _ _ h hJ hs)].
 move: h. rw /mvp_arg_r14_capb_mt /mvp_arg_r10_capb_mt /mvp_arg_s5_capb_mt /mvp_arg_r9_capb.
 destruct (mvp_closed_arg_okb ue rest ui a p) eqn:e2.
 { move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck] _.
   exact (tau_free_strip_copy _ _ _ _ _ (tau_free_of_check ue hue _ _ hck hfree) hs). }
 destruct (mvp_up_arg_okb ue rest ui a p) eqn:e0.
 { destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck). intros _.
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh := hue. rw eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
   exact (tau_free_strip_copy _ _ _ _ _ (tau_free_of_typing _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil)) hs). }
 destruct (mvp_clamn_arg_mb ue rest tg md capsk ui a p) eqn:e4.
 { intros _. rw /mvp_clamn_arg_mb in e4. eapply mvp_clamn_spec_strip_copy; [eapply mvp_clamn_mbP; exact e4|exact hs|exact hJ]. }
 destruct (mvp_par_arg_okb ue rest md capsk ui a p) eqn:e5.
 { intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e5) as (i & d & T' & ea & _). rw ea in hnu. discriminate hnu. }
 destruct a; try discriminate hnu. cbn. discriminate.
Qed.

(** Run 49 (route G): the same for a lambda over a lifted reference to a
    copy: the capture gate accepts it only through [mvp_lamupc_arg_mb],
    stated in the run 51 class [mvp_lamupx_arg_mb] that contains it (so
    that the consumer, [tau_inner_copy_ref], is already proved for the
    lifted domains of route E). *)
Lemma tau_free_lam_strip_copy k na sA sS A B b J u args :
  tau_free tg k (tLambda na sA sS A B b) = true -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof.
 intros hf. apply (tau_free_strip_copy (S k) b J u args).
 move: hf. rw /tau_free. cbn [wfm]. move=> /andP [_ hf]. exact hf.
Qed.

Lemma tau_hole_subst_not_lamup K m j a0 na sA sS A B b J u args :
  j < #|md.(ind_bodies)| -> #|md.(ind_bodies)| <= J -> tau_free tg K a0 = true ->
  tLambda na sA sS A B b = subst [mvp_hole_ref tg md m j] 0 a0 -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof.
 intros hj hJ hf ea hs. rw /mvp_hole_ref in ea. destruct a0; try discriminate ea.
 - destruct n as [|[|n]]; cbn in ea; discriminate ea.
 - cbn [subst] in ea. injection ea; intros; subst.
   move: hf. rw /tau_free. cbn [wfm]. move=> /andP [_ hf].
   have e := tau_subst_strip_hole _ 1 _ _ _ _ _ hf hs. cbn [lift mvp_strip_up] in e.
   injection e; intros; subst. lia.
Qed.

Lemma tau_capb_lamup_only ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui p na sA sS A B b J u args :
  mvp_noup b = false -> mvp_strip_up b = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb_mt ue rest tg md mt capsk ui (tLambda na sA sS A B b) p = true ->
  mvp_lamupx_arg_mb_mt ue rest tg md mt capsk ui (tLambda na sA sS A B b) p = true.
Proof.
 intros hnu hs hJ. rw mvp_arg_capb_mt_orb.
 move/orP => [h|/andP [_ h]]; [|exact h].
 move: h.
 move/orP => [h|/andP [_ h]]; [|exact (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ h)].
 exfalso. move: h.
 move/orP => [h|/andP [_ h]].
 2:{ destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ h) as [h'|[_ h']].
     - eapply mvp_clamn_arg_ibP in h'. inversion h'; subst.
       eapply mvp_clamn_spec_strip_copy; [eassumption|exact hs|exact hJ].
     - destruct (tau_open_d_typed ue hue _ mvp_px_ok capsk ui _ p h') as (_ & _ & _ & _ & _ & hf & _).
       exact (tau_free_lam_strip_copy _ _ _ _ _ _ _ _ _ _ hf hs). }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ destruct (tau_open_i_typed ue hue _ mvp_px_ok capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
     exact (tau_free_lam_strip_copy _ _ _ _ _ _ _ _ _ _ hf hs). }
 move/orP: h => [h|/andP [_ h]].
 2:{ have hn := mvp_upcopy_arg_mb_mt_noup _ _ _ _ _ _ _ _ h. discriminate hn. }
 move/orP: h => [h|h].
 2:{ have hn := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ h. discriminate hn. }
 move/orP: h => [h|h].
 2:{ move: h. rw mvp_hole_x_mb_orb. move/orP => [h|h].
     - destruct (tau_hole_inv _ ui _ p h) as (j & b0 & a0 & hb & ea & hf).
       exact (tau_hole_subst_not_lamup _ _ _ _ _ _ _ _ _ _ _ _ _ (nth_error_Some_length hb) hJ hf ea hs).
     - move/andP: h => [_ /orP [h|/andP [_ h]]].
       + destruct (tau_hole_p_inv capsk ui _ p h) as (j & b0 & a0 & K & hb & ea & hf).
         exact (tau_hole_subst_not_lamup _ _ _ _ _ _ _ _ _ _ _ _ _ (nth_error_Some_length hb) hJ hf ea hs).
       + destruct (tau_open_typed capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
         exact (tau_free_lam_strip_copy _ _ _ _ _ _ _ _ _ _ hf hs). }
 move: h. rw /mvp_arg_r14_capb_mt /mvp_arg_r10_capb_mt /mvp_arg_s5_capb_mt /mvp_arg_r9_capb.
 destruct (mvp_closed_arg_okb ue rest ui _ p) eqn:e2.
 { move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck] _.
   exact (tau_free_lam_strip_copy _ _ _ _ _ _ _ _ _ _ (tau_free_of_check ue hue _ _ hck hfree) hs). }
 destruct (mvp_up_arg_okb ue rest ui _ p) eqn:e0.
 { destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck). intros _.
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh := hue. rw eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
   exact (tau_free_lam_strip_copy _ _ _ _ _ _ _ _ _ _ (tau_free_of_typing _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] _ _ hL hck hlv localenv_nil)) hs). }
 destruct (mvp_clamn_arg_mb ue rest tg md capsk ui _ p) eqn:e4.
 { intros _. rw /mvp_clamn_arg_mb in e4. apply mvp_clamn_mbP in e4. inversion e4; subst.
   eapply mvp_clamn_spec_strip_copy; [eassumption|exact hs|exact hJ]. }
 destruct (mvp_par_arg_okb ue rest md capsk ui _ p) eqn:e5.
 { intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e5) as (i & d & T' & ea & _). discriminate ea. }
 destruct b; try discriminate hnu. cbn. destruct B; cbn; discriminate.
Qed.

(** G6b: a container occurrence with captures denotes the value-indexed copy
    it is compiled to, at the values of its captured fields. *)
(** Run 140 (T1): the reading of a container occurrence as the original
    family at the interpreted key arguments, generic in the argument map
    [A] of the key (the compile [mvp_arg_c] or the born [mvp_arg_k_ix]):
    each key argument is either abstracted over the captures or read by
    the caller ([harg]).  Extracted in place from
    [tau_container_field_transfer_core]. *)
Lemma tau_occ_read (C : kername) (b : nat) (ui : Instance.t) (args : list term) (npc q m : nat) (occ : list nat)
  (A : term -> term) Bs Es :
  closedu_instance 0 ui -> (C == tg) = false -> #|occ| = m ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall i, i < q /\ (exists a, In a (firstn npc args) /\ noccur_between i 1 a = false) -> In i occ) ->
  (forall a, In a (firstn npc args) ->
     A a = nested_map_names (mvp_rename kn tg) (mvp_abstract occ q a) \/
     Box ((forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡ interp g' w (tau_cap_env gt mt v [] m Bs (map Es (List.rev occ))) (mvp_abstract occ q X)) ->
      interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
      interp g' w (tau_cap_env gt mt v [] m Bs (map Es (List.rev occ))) (A a))) ->
  interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
  ≡ iblock_original gt C b ui v (map (interp g' w (tau_cap_env gt mt v [] m Bs (map Es (List.rev occ)))) (map A (firstn npc args)))
      (map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) (skipn npc args))).
Proof.
  intros cu hCt caplen hγ hcomp harg.
  set (P := firstn npc args). set (I := skipn npc args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  set (cs := map Es (List.rev occ)). pose (Ecap := tau_cap_env gt mt v [] m Bs cs).
  set (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  have hok := hgt.
  assert (e3u : forall ind l, g_ind gt ind ui w l ≡ g_ind gt ind ui v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind ui ui w v l). split; [reflexivity|]. intros i.
    rw -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i ui Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind]. rw hCt.
  unfold iblock_original.
  refine (trans (e3u _ _) _).
  rw {1}hsplit !map_app. fold Is.
  apply (fequal (fun l => g_ind gt (mkInd C b) ui v (l ++ Is))).
  rw !map_map. apply ST.map_eqS. intros a ha. cbv beta.
  assert (habs : forall X, (forall i, i < q -> noccur_between i 1 X) ->
    interp g' w Es X ≡ interp g' w Ecap (mvp_abstract occ q X)).
  { intros X hX. apply interp_abstract.
    - intros i hi _. exact (hX i hi).
    - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
      destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
      rw /cs -map_rev List.rev_involutive.
      rw (nth_indep _ ∅ (Es 0)); [rw length_map; lia|].
      rw (map_nth Es). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
    - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
      assert (e : #|occ| + i - m = i) by lia. rw e. exact (sym (hγ i)). }
  destruct (harg a ha) as [-> | [h]]; [|exact (h habs)].
  rw mvp_abstract_rename.
  apply interp_abstract.
  - intros i hi hni. rw noccur_between_nested_map_names.
    destruct (noccur_between i 1 a) eqn:hna; [reflexivity|].
    exfalso. apply hni. apply hcomp. split; [exact hi|]. exists a. split; [exact ha|exact hna].
  - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
    destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
    rw /cs -map_rev List.rev_involutive.
    rw (nth_indep _ ∅ (Es 0)); [rw length_map; lia|].
    rw (map_nth Es). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
  - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
    assert (e : #|occ| + i - m = i) by lia. rw e. exact (sym (hγ i)).
Qed.

Lemma tau_container_field_transfer_core g q t ind k Bs Es :
  mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall ind0 u args a n t', t = tInd ind0 u args -> In a (firstn (mvp_ind_npars rest ind0 args) args) ->
     mvp_inner_view rest kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q t))))
          (mvp_abstract (mvp_occ_captures rest q t) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q t))))
       (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q t) a)) ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin htg hl fit hγ caplen csfit hinner.
  (* keep the section dependency on [modeled] (stable downstream signature) *)
  have _ := rm_ok _ _ modeled.
  rw /mvp_original_field hocc.
  move: hocc. rw /mvp_occurrence. destruct (mvp_iocc rest kn t) eqn:hn; [|discriminate]. destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  have hinner' := fun a n t' => hinner _ _ _ a n t' eq_refl. clear hinner. rename hinner' into hinner.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hic & hnp' & hlen' & _ & _ & hneq').
  (* G7b-2: every field free in a key argument is captured ((c') collection). *)
  have hcomp := fun i => proj2 (mvp_occ_captures_spec rest q ind0 ui args i).
  have hcin := fun i => proj1 (mvp_occ_captures_spec rest q ind0 ui args i).
  remember (mvp_occ_captures rest q (tInd ind0 ui args)) as occ eqn:eocc. clear eocc.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  rw /mvp_occ_indices.
  rw ?hnp' in hin caplen csfit hcomp hcin hinner |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  have hPl : #|P| = ind_npars cdecl by rw /P length_firstn; lia.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cdecl) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cdecl xpredT := mvp_icontainer_iblock_shape cdecl xpredT hic.
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => mvp_arg_c rest kn tg md g q occ a) P) in *.
  have hcmd : mvp_container rest (C, ui, k2) = Some cdecl by apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
  set (capsk := mvp_key_caps rest kn tg md (C, ui, k2)) in *.
  have cu := kx_cu _ _ hin hcmd. cbn [fst snd] in cu.
  have dt : declared_minductive Σt tg mt by (rw /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rw mt_univ; exact mono).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  set (m := #|capsk|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rw /cs length_map List.length_rev.
  have ctl : #|map nb_type capsk| = m by rw length_map.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  pose (Ecap := tau_cap_env gt mt v [] m Bs cs).
  pose (Ks := map (interp g' w Ecap) k2).
  have hlen : #|k2| = ind_npars cdecl by rw /k2 length_map.
  have hKs : #|Ks| = ind_npars cdecl by rw /Ks length_map.
  set (J := #|ind_bodies md| + (mvp_base rest kn tg md (C, ui, k2) + b)).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b = Some J.
  { rw /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rw /J. lia. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := kx_real _ _ b J Bs cs Is hin hcmd hic hlen hnth hl fit csl csfit).
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C.
    move: ftg => /fresh_global_iff_lookup_global_None. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rw /mvp_instance mono.
  cbn [nested_field_target fst snd]. rw hinst mvp_originals_length.
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v Ks Is).
  { refine (tau_occ_read C b ui args (ind_npars cdecl) q m occ (mvp_arg_c rest kn tg md g q occ) Bs Es cu hCt caplen hγ
      (fun i h => hcomp i h) _).
    intros a ha.
    destruct (mvp_inner_view rest kn q a) as [[n' t']|] eqn:einn; [right; constructor; exact (hinner a n' t' ha einn)|].
    left. by rw /mvp_arg_c einn. }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q Es J
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rw map_app map_map in h. apply sym.
  rw eu hnpt in h. exact h.
Qed.

(** Run 9, stage 2: an inner occurrence among the key arguments.  Its key is
    an inner key, the gate gives that the copy it refers to has no index, so
    the key has no capture; the core lemma applied to the inner occurrence
    itself then gives the value of the reference to its copy. *)
Lemma tau_firstn_in {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof. intros h. rw -(firstn_skipn n l). apply in_or_app. now left. Qed.

Lemma tau_inner_occ_tInd a : mvp_inner_occ_h rest kn a = true -> exists ind u args, a = tInd ind u args.
Proof. rw /mvp_inner_occ_c /mvp_inner_occ_b. destruct mvp_gsw, mvp_sw; destruct a; try discriminate; intros _; eauto. Qed.

Lemma tau_src_occb_arg ind u args a : src_occb kn tg #|md.(ind_bodies)| (tInd ind u args) -> In a args ->
  src_occb kn tg #|md.(ind_bodies)| a.
Proof.
  rw /src_occb. move=> /andP [h1 h2] ha. move: h1 h2. cbn. move=> /andP [_ h1] /andP [_ h2].
  apply/andP; split; [exact (proj1 (forallb_forall _ _) h1 a ha)|exact (proj1 (forallb_forall _ _) h2 a ha)].
Qed.

(** Run 27: the same, the body comparison reading the bound value in the
    (second) domain. *)
Lemma tau_interp_lam_ext_mem E E' na sA sS A A' B B' t t' :
  interp g' w E A ≡ interp g' w E' A' ->
  (forall x, x ∈ interp g' w E' A' -> interp g' w (scons x E) t ≡ interp g' w (scons x E') t') ->
  interp g' w E (tLambda na sA sS A B t) ≡ interp g' w E' (tLambda na sA sS A' B' t').
Proof.
  intros hA ht. cbn [interp]. destruct (Sort.is_propositional sS); [reflexivity|].
  apply lam_ext; [exact hA|]. intros x hx. apply ht. exact (transpS (fun X => x ∈ X) hA hx).
Qed.

Lemma tau_inner_view_occ q a n t' : mvp_inner_view rest kn q a = Some (n, t') -> mvp_inner_occ_h rest kn t' = true.
Proof.
  intros einn.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(_ & -> & h)|[(_ & h & _ & na & sA & sS & A & B & ->)|[(_ & -> & h)|(_ & h & _ & na & sA & sS & A & B & b & -> & ->)]]].
  - exact h.
  - destruct (mvp_lam_inner_occ_h_inv _ _ _ h) as (na1 & sA1 & sS1 & A1 & B1 & t1 & e & _ & _ & h1).
    injection e as _ _ _ _ _ <-. exact h1.
  - exact (proj2 (proj2 (mvp_upl_occ_h_inv _ _ _ h))).
  - destruct (mvp_lamup_occ_h_inv _ _ _ h) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e & _ & _ & _ & h1)].
    injection e as _ _ _ _ _ <-. exact h1.
Qed.

Lemma tau_forallb2_nth_r {A B} (f : A -> B -> bool) l l' p y : forallb2 f l l' = true -> nth_error l' p = Some y ->
  exists x, nth_error l p = Some x /\ f x y = true.
Proof.
  induction l as [|x l IH] in l', p |- *; destruct l' as [|y' l']; intros h hn; cbn in h; try discriminate.
  - destruct p; discriminate.
  - move/andP: h => [h1 h2]. destruct p as [|p]; cbn in hn.
    + injection hn as <-. now exists x.
    + exact (IH _ _ h2 hn).
Qed.

Lemma tau_cap_index_in cs i : In i cs -> mvp_cap_index cs i < #|cs| /\ nth (mvp_cap_index cs i) cs 0 = i.
Proof.
  induction cs as [|j cs IH]; [intros []|]. cbn. destruct (Nat.eqb_spec i j) as [->|hne].
  - intros _. split; [lia|reflexivity].
  - intros [->|hin]; [congruence|]. destruct (IH hin) as [h1 h2]. split; [lia|exact h2].
Qed.

(** Run 10: the captures of an inner occurrence are captures of the
    enclosing occurrence. *)
Lemma tau_inner_caps_sub q ind0 u args ind1 u1 args1 i :
  In (tInd ind1 u1 args1) (firstn (mvp_ind_npars rest ind0 args) args) ->
  In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [exact hq|]. exists (tInd ind1 u1 args1). split; [exact ha|].
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|reflexivity].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 39 (D1): the lifts of a lifted inner occurrence are transparent
    to the model ([interp] of [tUp _ _ A] is [interp] of [A]). *)
Lemma tau_interp_strip_names f gg vv EE a :
  interp gg vv EE (nested_map_names f a) ≡ interp gg vv EE (nested_map_names f (mvp_strip_up a)).
Proof. induction a; cbn [mvp_strip_up nested_map_names]; try reflexivity. exact IHa. Qed.

Lemma tau_interp_rewrap0 gg vv EE x r : interp gg vv EE (mvp_rewrap 0 x r) ≡ interp gg vv EE r.
Proof. induction x; cbn [mvp_rewrap]; try reflexivity. exact IHx. Qed.

(** Run 41: the lift source chosen by [mvp_lcs] is transparent too. *)
Lemma tau_interp_resrc gg vv EE c x : interp gg vv EE (mvp_resrc c x) ≡ interp gg vv EE x.
Proof.
  induction x; cbn [mvp_resrc]; try reflexivity.
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; [reflexivity|exact IHx].
Qed.

Lemma tau_interp_lcs gg vv EE Σ0 kn0 tg0 md0 gl0 lc0 m t x : interp gg vv EE (mvp_lcs Σ0 kn0 tg0 md0 gl0 lc0 m t x) ≡ interp gg vv EE x.
Proof.
  rw /mvp_lcs. destruct lc0; [|reflexivity]. destruct mvp_lc_sort; [exact (tau_interp_resrc _ _ _ _ _)|].
  destruct gl0; [|reflexivity]. rw /mvp_lcl. destruct x; try reflexivity.
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; [reflexivity|].
  destruct mvp_lg_sort; [|reflexivity]. cbn [interp]. destruct (Sort.is_propositional _); [reflexivity|].
  apply lam_ext; [reflexivity|]. intros y _. exact (tau_interp_resrc _ _ _ _ _).
Qed.

Lemma tau_noccur_strip k n0 a : noccur_between k n0 (mvp_strip_up a) = noccur_between k n0 a.
Proof. induction a; cbn [mvp_strip_up noccur_between]; try reflexivity. exact IHa. Qed.

Lemma tau_src_occb_strip a : src_occb kn tg #|md.(ind_bodies)| a -> src_occb kn tg #|md.(ind_bodies)| (mvp_strip_up a).
Proof. induction a; cbn [mvp_strip_up]; try exact id. intros h. apply IHa. exact h. Qed.

Lemma tau_inner_caps_sub_strip q ind0 u args a ind1 u1 args1 i :
  In a (firstn (mvp_ind_npars rest ind0 args) args) -> mvp_strip_up a = tInd ind1 u1 args1 ->
  In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hsx hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [exact hq|]. exists a. split; [exact ha|].
  rw -tau_noccur_strip hsx.
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|reflexivity].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 11 (C4): a field captured under a lambda argument (index [S i] at
    depth [S q]) is captured by the enclosing occurrence (index [i]). *)
Lemma tau_inner_caps_sub_lam q ind0 u args na sA sS A B ind1 u1 args1 i :
  In (tLambda na sA sS A B (tInd ind1 u1 args1)) (firstn (mvp_ind_npars rest ind0 args) args) ->
  In (S i) (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [lia|]. exists (tLambda na sA sS A B (tInd ind1 u1 args1)). split; [exact ha|].
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|by rw !andb_false_r].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 49 (route G): the same under a lambda whose body is a lift chain
    over the occurrence. *)
Lemma tau_inner_caps_sub_lamup q ind0 u args na sA sS A B b ind1 u1 args1 i :
  In (tLambda na sA sS A B b) (firstn (mvp_ind_npars rest ind0 args) args) -> mvp_strip_up b = tInd ind1 u1 args1 ->
  In (S i) (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hsx hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [lia|]. exists (tLambda na sA sS A B b). split; [exact ha|].
  cbn [noccur_between]. rw -(tau_noccur_strip (S i) 1 b) hsx.
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|by rw !andb_false_r].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 39 (D1): the lifts rebuilt by [mvp_rewrap] at depth 0. *)
Lemma tau_rewrap_up x r : mvp_noup x = false ->
  mvp_noup (mvp_rewrap 0 x r) = false /\ mvp_strip_up (mvp_rewrap 0 x r) = mvp_strip_up r.
Proof.
  intros hx. split; [destruct x; try discriminate; reflexivity|]. clear hx.
  induction x; try reflexivity. cbn [mvp_rewrap mvp_strip_up]. assumption.
Qed.

(** Run 37: the same with an inductive body, kept literal (so that
    [mvp_rewrap] of its body reduces). *)
Lemma tau_abstract_lam_ind occ q na sA sS A B ind u args : exists B' args',
  mvp_abstract occ q (tLambda na sA sS A B (tInd ind u args)) = tLambda na sA sS (mvp_abstract occ q A) B' (tInd ind u args').
Proof. eexists _, _. reflexivity. Qed.

Lemma tau_src_occb_lam na sA sS A B t : src_occb kn tg #|md.(ind_bodies)| (tLambda na sA sS A B t) ->
  src_occb kn tg #|md.(ind_bodies)| t.
Proof.
  rw /src_occb. cbn [no_ind_occ ind_occ_ok]. intros h.
  repeat match goal with H : is_true (_ && _) |- _ => move/andP: H => [? ?] end.
  apply/andP; split; assumption.
Qed.

Lemma tau_inner_copy_ref g q ind0 u args ind k a n t' ind' k' :
  mvp_occurrence rest kn tg md g q (tInd ind0 u args) = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  In a (firstn (mvp_ind_npars rest ind0 args) args) ->
  mvp_inner_view rest kn q a = Some (n, t') ->
  mvp_occurrence rest kn tg md g (n + q) t' = Some (ind', k') ->
  In k' (mvp_inner_keys rest kn tg md) ->
  #|mvp_occ_captures rest (n + q) t'| = #|mvp_key_caps rest kn tg md k'| /\
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
    (exists r c, nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) t')) p = Some (tRel (n + r)) /\
      nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r) = Some c /\
      r < #|mvp_key_caps rest kn tg md k| /\ B = c.(nb_type)) \/
    (* run 27 (C3): the capture is the lambda variable; run 51: its domain
       is stated free of the target ([tau_free]), lifts allowed *)
    (n = 1 /\ nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) t')) p = Some (tRel 0) /\
      exists na sA sS A B1 t1, a = tLambda na sA sS A B1 t1 /\
        tau_free tg 0 (nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)) = true /\
        B = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A))).
Proof.
  intros hocc hin ha einn ho0 hk'i.
  have hk' : In k' (mvp_keys rest kn tg md) by (apply mvp_dedup_complete, in_or_app; left; exact hk'i).
  have hio := tau_inner_view_occ _ _ _ _ einn.
  destruct (tau_inner_occ_tInd _ hio) as (ind1 & u1 & args1 & et'). subst t'.
  destruct (mvp_inner_occ_h_inv _ _ _ _ _ hio) as (cdecl' & body' & hlk' & hb' & hidx' & hlen').
  have ek' : k'.1.1 = inductive_mind ind1 /\ ind' = ind1.
  { destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho0) as (args' & e & hm & _).
    injection e as e1 _ _. subst ind1. split; [symmetry; exact hm|reflexivity]. }
  have hc' : mvp_container rest k' = Some cdecl' by rw -(proj1 ek') in hlk'; exact (mvp_occurrence_container _ _ _ _ _ _ _ _ _ _ ho0 hlk').
  move: hocc. rw /mvp_occurrence. destruct (mvp_iocc rest kn (tInd ind0 u args)) eqn:hn; [|discriminate].
  destruct (g <=? q) eqn:hgq; [|discriminate]. intros hocc. injection hocc as _ ek.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & _ & hic & _).
  have hcmd : mvp_container rest k = Some cdecl by rw -ek; apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
  destruct (kx_args k cdecl hin hcmd) as (ue & hueg & hargs).
  destruct (mvp_args_capb_mt_in _ rest tg md mt _ _ _ (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q (tInd ind0 u args)) a) hargs) as [p hp].
  { rw -ek /=. apply in_map_iff. eexists; split; [reflexivity|exact ha]. }
  have hlt : lookup_global rest tg = None by (move: ftg => /fresh_global_iff_lookup_global_None; exact).
  have ho0k : mvp_occ_k rest kn tg md (mvp_inner_keys rest kn tg md) g (n + q) (tInd ind1 u1 args1) = Some (ind', k')
    by rw -mvp_occurrence_k; exact ho0.
  destruct (mt_copy k' cdecl' (inductive_ind ind1) body' hk' hc' hb' hidx') as (B0 & hbody & hBi).
  rw (mvp_base_inner rest kn tg md k' hk'i) -(proj2 ek') in hbody.
  have hnil : mvp_key_caps rest kn tg md k' = [] -> mvp_occ_captures rest (n + q) (tInd ind1 u1 args1) = [] ->
    #|mvp_occ_captures rest (n + q) (tInd ind1 u1 args1)| = #|mvp_key_caps rest kn tg md k'| /\
    (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B -> (exists r c,
      nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) (tInd ind1 u1 args1))) p = Some (tRel (n + r)) /\
      nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r) = Some c /\
      r < #|mvp_key_caps rest kn tg md k| /\ B = c.(nb_type)) \/
    (n = 1 /\ nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) (tInd ind1 u1 args1))) p = Some (tRel 0) /\
      exists na sA sS A B1 t1, a = tLambda na sA sS A B1 t1 /\
        tau_free tg 0 (nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)) = true /\
        B = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A))).
  { intros -> ->. split; [reflexivity|]. intros [|pp] B0' hp'; discriminate. }
  move: hp. rw /mvp_arg_c einn. cbv beta iota. rw ho0k.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(-> & _ & hio37)|[(-> & hli1 & hcn1 & na & sA & sS & A & B & ->)|[(-> & et3 & hU)|(-> & hg & hcn4 & na & sA & sS & A & B & b & -> & et4)]]];
    [rw mvp_arg_capb_mt_orb /mvp_arg_r14_capb_mt|rw mvp_arg_capb_mt_orb /mvp_arg_r14_capb_mt| | ].
  - rw mvp_lcs_occ; [exact hio37|reflexivity|].
    rw (mvp_rewrap_0_occ _ _ _ _ _ _ _ hio37). intros hp.
    (* Run 55: the argument is not a lambda (run 51 class) *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _); discriminate ea].
    (* Run 49: the argument is not a lambda *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupc_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _); discriminate ea].
    (* Run 43: the argument is not a telescope over an original body *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hp) as [hp'|[_ hp']];
      [eapply mvp_clamn_arg_ib_not_copy; [exact hp'| |reflexivity]; lia
      |exact (tau_open_d_not_copy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ hp' eq_refl)]].
    (* Run 35 (N3): the argument is not an open term, which is free of
       the target *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; exact (tau_open_i_not_copy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ hp eq_refl)].
    (* Run 30 (S2): the argument is not a lift *)
    (* Run 39 (D1): the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; have hnu := mvp_upcopy_arg_mb_mt_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; have hnu := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; refine (tau_hole_x_not_copy _ _ _ _ _ _ _ hp _ eq_refl); lia].
    apply orb_prop in hp as [hp|hp]; [|exfalso; move: hp; by rw /mvp_lamccopyref_arg_mb_mt].
    move: hp. rw /mvp_arg_r10_capb_mt. intros hp. apply orb_prop in hp as [hp|hp].
    + move: hp. rw /mvp_arg_s5_capb_mt mvp_arg_r9_capb_copyref; [exact hlt|lia|]. cbn [orb]. intros hp.
      destruct (orb_prop _ _ hp) as [hc|hc]; [|exfalso; move: hc; by rw /mvp_lamcopyref_arg_mb].
      destruct (mvp_copyref_arg_mb_mt_inv tg md mt _ _ _ _ hc) as (j & b0 & ej & _ & hnth & _ & hix).
      have el := f_equal (fun t => match t with tInd _ _ l => #|l| | _ => 0 end) ej. cbn beta iota in el.
      rw length_app !mvp_params_at_length /mvp_ref_idx length_map List.length_rev /mvp_npars in el.
      injection ej as ej. subst j. rw hbody in hnth. injection hnth as <-.
      apply hnil.
      * rw hix in hBi. destruct (mvp_key_caps rest kn tg md k'); [reflexivity|discriminate].
      * destruct (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1)); [reflexivity|cbn in el; lia].
    + destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hp) as (j & b0 & rs & ej & _ & hnth & _ & _ & hty).
      injection ej as ej er. subst j. rw hbody in hnth. injection hnth as <-.
      apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
      rw hBi -ers in hty. split.
      * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
      * intros pp B hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
        injection hB as <-.
        destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
        destruct x as [r| | | | | | | | | | | | | | | | | | | ]; try discriminate.
        move: hf. rw /mvp_ccap_typeb. move=> /andP [hr hc].
        destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
        left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
        exact (eqb_eq _ _ hc).
  - destruct (tau_abstract_lam_ind (mvp_occ_captures rest q (tInd ind0 u args)) q na sA sS A B ind1 u1 args1) as (B' & args'' & eab).
    rw mvp_lcs_lam; [exact hli1|].
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap]. intros hp.
    (* Run 55: the body of the argument is not a lift (run 51 class) *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _ & hnl & _);
      have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => mvp_noup t0 | _ => true end) ea;
      cbn beta iota in eb; cbn [mvp_noup] in eb; rw hnl in eb; discriminate eb].
    (* Run 49: the body of the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupc_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _ & hnl & _);
      have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => mvp_noup t0 | _ => true end) ea;
      cbn beta iota in eb; cbn [mvp_noup] in eb; rw hnl in eb; discriminate eb].
    (* Run 43: nor a telescope over an original body *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hp) as [hp'|[_ hp']];
      [eapply mvp_clamn_arg_ib_not_lamcopy; [exact hp'| |reflexivity]; lia
      |exact (tau_open_d_not_lamcopy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ _ _ _ _ _ hp' eq_refl)]].
    (* Run 35 (N3): nor an open term *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; exact (tau_open_i_not_lamcopy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ _ _ _ _ _ hp eq_refl)].
    (* Run 30 (S2): the argument is not a lift *)
    (* Run 39 (D1): the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; have hnu := mvp_upcopy_arg_mb_mt_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; have hnu := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; refine (tau_hole_x_not_lamcopy _ _ _ _ _ _ _ _ _ _ _ _ hp _ eq_refl); lia].
    apply orb_prop in hp as [hp|hp].
    + move: hp. rw /mvp_arg_r10_capb_mt. intros hp. apply orb_prop in hp as [hp|hp]; [|exfalso; move: hp; by rw /mvp_ccopyref_arg_mb_mt].
      move: hp. rw /mvp_arg_s5_capb_mt mvp_arg_r9_capb_lamcopyref; [exact hlt|lia|]. cbn [orb]. intros hp.
      destruct (orb_prop _ _ hp) as [hc|hc]; [exfalso; move: hc; by rw /mvp_copyref_arg_mb|].
      destruct (mvp_lamcopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hc) as (na0 & na' & sA0 & b & j & bd & A0 & ej & _ & _ & _ & _ & _ & _ & _ & _ & hnth & _ & hix).
      have el := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd _ _ l) => #|l| | _ => 0 end) ej. cbn beta iota in el.
      rw !length_app !mvp_params_at_length /mvp_ref_idx length_map List.length_rev in el.
      have ej' : j = #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind')
        by (inversion ej; reflexivity).
      rw ej' hbody in hnth. injection hnth as <-.
      apply hnil.
      * rw hix in hBi. destruct (mvp_key_caps rest kn tg md k'); [reflexivity|discriminate].
      * destruct (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)); [reflexivity|rw /mvp_npars in el; cbn in el; lia].
    + (* run 11 (C4): the captures of the body are earlier fields *)
      destruct (mvp_lamccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (na0 & na' & sA0 & b & j & bd & A0 & rs & ej & _ & _ & _ & _ & _ & _ & _ & _ & hnth & _ & _ & hty).
      have ej1 := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd i _ _) => inductive_ind i | _ => 0 end) ej.
      have er := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd _ _ l) => l | _ => [] end) ej.
      cbn beta iota in ej1, er. cbn [inductive_ind] in ej1. rw -ej1 hbody in hnth. injection hnth as <-.
      apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
      rw hBi -ers in hty. split.
      * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
      * intros pp B0' hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
        injection hB as <-.
        destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
        destruct x as [[|r]| | | | | | | | | | | | | | | | | | | ]; try discriminate.
        { (* run 27 (C3): the lambda variable, at a closed target-free domain *)
          right. move: hf. rw /mvp_lccap_typeb => /andP [/andP [_ hwf] hA].
          have eA0 := f_equal (fun t => match t with tLambda _ _ _ A1 _ _ => A1 | _ => tRel 0 end) ej.
          cbn beta iota in eA0. rw -eA0 in hwf hA.
          split; [reflexivity|]. split; [exact hx|].
          exists na, sA, sS, A, B, (tInd ind1 u1 args1). split; [reflexivity|]. split; [exact (tau_wfct_wfm (fun c => negb (c == tg)) 0 _ tau_ne_tg hwf)|].
          exact (eqb_eq _ _ hA). }
        move: hf. rw /mvp_lccap_typeb /mvp_ccap_typeb. move=> /andP [hr hc].
        destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
        left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
        exact (eqb_eq _ _ hc).
  - (* Run 39 (D1): a lifted inner occurrence; the compiled argument is the
       lifted copy reference, accepted only by its own class *)
    intros hp.
    have hnu : mvp_noup a = false by exact (proj1 (proj2 (mvp_upl_occ_h_inv _ _ _ hU))).
    match type of hp with context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (mvp_rewrap 0 ?x ?r)] =>
      destruct (tau_rewrap_up x r) as [hnu' hst]; [destruct a; try discriminate hnu; reflexivity|];
      (have hlu : mvp_lamup (mvp_rewrap 0 x r) = false
        by (move: hnu'; destruct (mvp_rewrap 0 x r); try reflexivity; discriminate));
      rw -(mvp_noup_lcs a1 a2 a3 a4 a5 a6 a7 a8) in hnu'; rw -(mvp_strip_up_lcs a1 a2 a3 a4 a5 a6 a7 a8 _ hlu) in hst end.
    cbn [mvp_strip_up] in hst.
    have hJ0 : #|md.(ind_bodies)| <= #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind') by lia.
    have hupc3 := tau_capb_upcopy_only _ hueg _ _ _ _ _ _ _ hnu' hst hJ0 hp.
    destruct (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ hupc3) as (s' & s0 & x3 & _ & _ & hupc & _ & hcc3).
    destruct (mvp_upc_strip _ _ _ _ _ hupc) as [ex _]. rw ex hst in hcc3.
    destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc3) as (j & b0 & rs & ej & _ & hnth & _ & _ & hty).
    injection ej as ej er. subst j. rw hbody in hnth. injection hnth as <-.
    apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
    rw hBi -ers in hty. split.
    * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
    * intros pp B hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
      injection hB as <-.
      destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
      destruct x as [r| | | | | | | | | | | | | | | | | | | ]; try discriminate.
      move: hf. rw /mvp_ccap_typeb. move=> /andP [hr hc].
      destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
      left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
      exact (eqb_eq _ _ hc).
  - (* Run 49 (route G): a lambda over a lifted inner occurrence; the
       compiled argument is the lambda over the lifted copy reference,
       accepted only by its own class.  Its captures are read as in the
       run 11 (C4) case. *)
    have hnb : mvp_noup b = false.
    { destruct (mvp_lamup_occ_h_inv _ _ _ hg) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & _ & hn1 & _)].
      injection e1; intros; subst. exact hn1. }
    have hstg : forall x0 r0, mvp_strip_up (mvp_rewrap 0 x0 r0) = mvp_strip_up r0.
    { intros x0 r0. induction x0; try reflexivity. cbn [mvp_rewrap mvp_strip_up]. assumption. }
    match goal with |- context [mvp_rewrap 1 ?x ?r] =>
      have erw : exists na' sA' sS' A' B' s s' x', mvp_rewrap 1 x r = tLambda na' sA' sS' A' B' (tUp s s' x') /\
        mvp_strip_up x' = r /\
        A' = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)
    end.
    { destruct b; try discriminate hnb. eexists _, _, _, _, _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
      rw hstg. reflexivity. }
    destruct erw as (na' & sA' & sS' & A' & B' & s & s' & x' & erw & hsx & eA'). rw erw.
    match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (tLambda _ _ _ _ _ ?bb)] =>
      destruct (mvp_lcs_lamup a1 a2 a3 a4 a5 a6 a7 a8 na' sA' sS' A' B' bb) as (bl & elc & hbl) end.
    rw elc. intros hp.
    have hnbl : mvp_noup bl = false /\ mvp_strip_up bl = mvp_strip_up x'.
    { destruct hbl as [->|[c ->]]; rw ?mvp_noup_resrc ?mvp_strip_up_resrc; split; reflexivity. }
    destruct hnbl as [hnl hsl]. rw hsx in hsl.
    have hJ0 : #|md.(ind_bodies)| <= #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind') by lia.
    have hl := tau_capb_lamup_only _ hueg _ _ _ _ _ _ _ _ _ _ _ _ hnl hsl hJ0 hp.
    destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hl)
      as (na0 & na0' & sA0 & b0 & c0 & j & bd & A0 & rs & bdy4 & ea & _ & _ & hu & _ & hdom & _ & _ & hnth & _ & _ & hty).
    have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => t0 | _ => tRel 0 end) ea.
    have eA0 := f_equal (fun t => match t with tLambda _ _ _ A1 _ _ => A1 | _ => tRel 0 end) ea.
    cbn beta iota in eb, eA0. subst bdy4.
    destruct (mvp_upc_strip _ _ _ _ _ hu) as [ex _]. rw hsl in ex. symmetry in ex.
    injection ex as ej er. subst j. rw hbody in hnth. injection hnth as <-.
    apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
    rw hBi -ers in hty. split.
    * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
    * intros pp B0' hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
      injection hB as <-.
      destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
      destruct x as [[|r]| | | | | | | | | | | | | | | | | | | ]; try discriminate.
      { (* the lambda variable, at a domain accepted by [mvp_dom_wb]: free
           of the target, lifts allowed (run 51) *)
        right. have hwf := tau_free_of_dom _ hueg A0 sA0 hdom.
        move: hf. rw /mvp_lxcap_typeb. destruct mvp_cx; [|discriminate]. intros hA.
        rw -eA0 eA' in hwf hA.
        split; [reflexivity|]. split; [exact hx|].
        exists na, sA, sS, A, B, b. split; [reflexivity|]. split; [exact hwf|].
        exact (eqb_eq _ _ hA). }
      move: hf. rw /mvp_lxcap_typeb /mvp_ccap_typeb. move=> /andP [hr hc].
      destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
      left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
      exact (eqb_eq _ _ hc).
Qed.

(** Run 9 stage 4 (D1): the statement read off an inner occurrence at any
    depth: it is the reference to its (capture-free) copy.  Proved by
    induction through key arguments and lambda bodies ([mvp_occ_ind]); the
    inner case is [tau_inner_arg], the same as for a field occurrence. *)
Definition tau_ref_stmt (t : term) : Prop :=
  forall g q' m2 E1 E2 (f : nat -> nat) ind1 u1 args1 k' Bs, t = tInd ind1 u1 args1 ->
  mvp_inner_occ_h rest kn t = true ->
  mvp_occurrence rest kn tg md g q' t = Some (ind1, k') ->
  In k' (mvp_inner_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q' t q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  #|Bs| = np -> pars_fit gt mt w Bs ->
  (forall i, E1 (q' + i) ≡ penv gt w mt Bs i) -> (forall i, E2 (m2 + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q' t| = #|mvp_key_caps rest kn tg md k'| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
     nth p (map E1 (List.rev (mvp_occ_captures rest q' t))) ∅ ∈ interp gt w junk B) ->
  (forall i, In i (mvp_occ_captures rest q' t) -> E2 (f i) ≡ E1 i) ->
  Box (interp g' w E1 (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w E2 (tInd (mkInd tg (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind1)))
    (mvp_instance md) (mvp_params_at (mvp_npars md) m2 ++ map (fun i => tRel (f i)) (List.rev (mvp_occ_captures rest q' t))))).

(** A key argument with an inner view, given the statement for the inner
    occurrence: the [hinner] obligation of [tau_container_field_transfer_core]. *)
Lemma tau_inner_arg g q ind0 u args ind k Bs Es a n t' :
  mvp_occurrence rest kn tg md g q (tInd ind0 u args) = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| (tInd ind0 u args) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs
     (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) (#|mvp_occ_captures rest q (tInd ind0 u args)| + i)
    ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q (tInd ind0 u args)| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) ∅ ∈ interp gt w junk B) ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q (tInd ind0 u args) q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  In a (firstn (mvp_ind_npars rest ind0 args) args) ->
  mvp_inner_view rest kn q a = Some (n, t') ->
  (forall X, (forall i, i < q -> noccur_between i 1 X) ->
     interp g' w Es X ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))))
       (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q X)) ->
  tau_ref_stmt t' ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
  interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))))
    (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q (tInd ind0 u args)) a).
Proof.
  intros hocc hin htg hl fit hγ hγc caplen csfit hcov ha einn habs IHt.
  destruct (mvp_occurrence_some _ _ _ _ _ _ _ hocc) as [hn hgq0].
  set (occ := mvp_occ_captures rest q (tInd ind0 u args)) in *.
  have hio := tau_inner_view_occ _ _ _ _ einn.
  destruct (tau_inner_occ_tInd _ hio) as (ind1 & u1 & args1 & et'). subst t'.
  have hgq' : (g <=? n + q) = true by (apply Nat.leb_le; lia).
  have hst : mvp_step rest kn g q (tInd ind0 u args) (n + q) (tInd ind1 u1 args1).
  { exists ind0, u, args, a, n. split; [reflexivity|]. split; [rw hn /=; apply Nat.leb_le; exact hgq0|].
    by split; [|split]. }
  have ho0 : exists k', mvp_occurrence rest kn tg md g (n + q) (tInd ind1 u1 args1) = Some (ind1, k').
  { rw /mvp_occurrence (mvp_inner_occ_h_iocc _ _ _ hio) hgq' /=. eexists; reflexivity. }
  destruct ho0 as [k' ho0].
  have hk'i := hcov _ _ _ _ _ _ hst (mvp_reach_refl _ _ _ _ _) ho0.
  destruct (tau_inner_copy_ref g q ind0 u args ind k a n _ _ _ hocc hin ha einn ho0 hk'i) as [icl ity].
  have hcov' : (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g (n + q) (tInd ind1 u1 args1) q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)).
  { intros q1 t1 q2 t2 ind' k'' hs hr ho. eapply (hcov _ _ _ _ ind' _ hst); [econstructor; eassumption|exact ho]. }
  have ho0k : mvp_occ_k rest kn tg md (mvp_inner_keys rest kn tg md) g (n + q) (tInd ind1 u1 args1) = Some (ind1, k')
    by rw -mvp_occurrence_k; exact ho0.
  rw /mvp_arg_c einn. cbv beta iota. rw ho0k.
  match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?x] =>
    refine (SetLogic.trans _ (SetLogic.sym (tau_interp_lcs _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 x))) end.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(-> & ea & h)|[(-> & hli & hcn & na & sA & sS & A & B & ea)|[(-> & et3 & hU)|(-> & hg & hcn & na & sA & sS & A & B & b & ea & et4)]]].
  - subst a. cbn [mvp_rewrap].
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by exact (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha)).
    have hsub : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i occ
      := fun i hi => tau_inner_caps_sub q ind0 u args ind1 u1 args1 i ha hi.
    assert (hE2 : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) ->
      tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ)) (0 + mvp_cap_index occ (i - 0)) ≡ Es i).
    { intros i hi. destruct (tau_cap_index_in occ i (hsub i hi)) as [hlt hnth]. rw Nat.sub_0_r Nat.add_0_l.
      unfold tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i) #|mvp_key_caps rest kn tg md k|); [|lia].
      rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
      rw map_nth hnth. reflexivity. }
    assert (csin : forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B).
    { intros pp B hB. destruct (ity pp B hB) as [(r & c & hr & hc & hlt & ->)|(hn1 & _)]; [|discriminate hn1].
      rw /mvp_ref_idx nth_error_map in hr.
      destruct (nth_error (List.rev (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
      injection hr as hr. rw Nat.sub_0_r in hr. cbn [Nat.add] in hr. subst r.
      have hii : In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
      destruct (tau_cap_index_in occ i (hsub i hii)) as [hlt0 hnth0].
      have -> : nth pp (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map; apply nth_error_Some; change (0 + q) with q in hi; congruence|].
        rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
      have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i) (map Es (List.rev occ)) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
        replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i)) with (mvp_cap_index occ i) by lia.
        rw hnth0. reflexivity. }
      rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
    destruct (IHt g q #|occ| Es _ (fun i => 0 + mvp_cap_index occ (i - 0)) ind1 u1 args1 k' Bs eq_refl hio ho0 hk'i hsa hcov' hl fit hγ hγc icl csin hE2) as [hr].
    exact hr.
  - subst a.
    have hsub : forall i', In (S i') (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i' occ
      := fun i' hi => tau_inner_caps_sub_lam q ind0 u args na sA sS A B ind1 u1 args1 i' ha hi.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by exact (tau_src_occb_lam _ _ _ _ _ _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha))).
    destruct (mvp_lam_inner_occ_h_inv _ _ _ hli) as (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & hcA & _).
    injection e1 as _ _ _ eA _ _. subst A1.
    destruct (tau_abstract_lam_ind occ q na sA sS A B ind1 u1 args1) as (B' & args'' & eab).
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap].
    apply tau_interp_lam_ext_mem.
    + rw mvp_abstract_rename. apply habs. intros i hi. rw noccur_between_nested_map_names.
      apply closedn_noccur_between. eapply closed_upwards; [exact hcA|lia].
    + intros x hxA.
      set (CE := tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ))).
      assert (hγx : forall i, scons x Es (S q + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγ i)).
      assert (hγcx : forall i, scons x CE (S #|occ| + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγc i)).
      assert (hE2 : forall i, In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) ->
        scons x CE (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ≡ scons x Es i).
      { intros [|i'] hi; [reflexivity|].
        replace (S i' - 1) with i' by lia.
        change (scons x CE (1 + mvp_cap_index occ i') ≡ Es i').
        change (scons x CE (1 + mvp_cap_index occ i')) with (CE (mvp_cap_index occ i')).
        destruct (tau_cap_index_in occ i' (hsub i' hi)) as [hlt hnth].
        unfold CE, tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i') #|mvp_key_caps rest kn tg md k|); [|lia].
        rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
        rw map_nth hnth. reflexivity. }
      assert (csin : forall p B0, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B0 ->
        nth p (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B0).
      { have hP : forall c, c <> tg -> negb (c == tg).
        { intros c0 hc0. destruct (c0 == tg) eqn:e; [|reflexivity]. exfalso. apply hc0. exact (eqb_eq _ _ e). }
        intros pp B0 hB. destruct (ity pp B0 hB) as [(r & c & hr & hc & hlt & ->)|(_ & hr0 & na2 & sA2 & sS2 & A2 & B2 & t2 & ea & hwf & ->)].
        2:{ (* run 27 (C3): the capture [0] is the bound value [x] *)
          injection ea as _ _ _ eA _ _. subst A2.
          rw /mvp_ref_idx nth_error_map in hr0.
          destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
          injection hr0 as hr0. destruct i as [|i']; [|cbn in hr0; discriminate hr0].
          have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = x.
          { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
            rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
          have hw : wfm (fun c => negb (c == tg)) 0 _ = true := hwf.
          refine (transpS (fun X => x ∈ X) _ hxA).
          refine (trans (interp_genv g' gt w 0 _ CE _ hw (tau_target_genv_at_agree gt tg mt caps)) _).
          exact (interp_closed gt w 0 _ CE junk _ hw (fun n hn => match Nat.nlt_0_r n hn with end)). }
        rw /mvp_ref_idx nth_error_map in hr.
        destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
        injection hr as hr.
        have hii : In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
        destruct i as [|i']; [exfalso; cbn in hr; discriminate hr|].
        have hr1 : (S i' <? 1) = false by reflexivity. rw hr1 in hr. injection hr as hr.
        have er0 : mvp_cap_index occ (S i' - 1) = r := hr.
        have er : r = mvp_cap_index occ (S i' - 1) by lia. clear er0 hr.
        replace (S i' - 1) with i' in er by lia. subst r.
        destruct (tau_cap_index_in occ i' (hsub i' hii)) as [hlt0 hnth0].
        have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = Es i'.
        { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
          rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
        have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i') (map Es (List.rev occ)) ∅ = Es i'.
        { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
          replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i')) with (mvp_cap_index occ i') by lia.
          rw hnth0. reflexivity. }
        rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
      destruct (IHt g (S q) (S #|occ|) (scons x Es) (scons x CE) (fun i => if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ind1 u1 args1 k' Bs
        eq_refl hio ho0 hk'i hsa hcov' hl fit hγx hγcx icl csin hE2) as [hr].
      have emap : mvp_ref_idx 1 occ (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)) =
        map (fun i => tRel (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1))) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1))).
      { rw /mvp_ref_idx. apply map_ext_in => i hi. by destruct (i <? 1). }
      rw emap. exact hr.
  - (* Run 39 (D1): a lifted inner occurrence [tUp^m (I_j ..)], read through its lifts *)
    refine (SetLogic.trans (tau_interp_strip_names _ _ _ _ _) (SetLogic.trans _ (SetLogic.sym (tau_interp_rewrap0 _ _ _ _ _)))).
    rw -et3.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by (rw et3; exact (tau_src_occb_strip _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha)))).
    have hsub : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i occ
      := fun i hi => tau_inner_caps_sub_strip q ind0 u args a ind1 u1 args1 i ha (eq_sym et3) hi.
    assert (hE2 : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) ->
      tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ)) (0 + mvp_cap_index occ (i - 0)) ≡ Es i).
    { intros i hi. destruct (tau_cap_index_in occ i (hsub i hi)) as [hlt hnth]. rw Nat.sub_0_r Nat.add_0_l.
      unfold tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i) #|mvp_key_caps rest kn tg md k|); [|lia].
      rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
      rw map_nth hnth. reflexivity. }
    assert (csin : forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B).
    { intros pp B hB. destruct (ity pp B hB) as [(r & c & hr & hc & hlt & ->)|(hn1 & _)]; [|discriminate hn1].
      rw /mvp_ref_idx nth_error_map in hr.
      destruct (nth_error (List.rev (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
      injection hr as hr. rw Nat.sub_0_r in hr. cbn [Nat.add] in hr. subst r.
      have hii : In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
      destruct (tau_cap_index_in occ i (hsub i hii)) as [hlt0 hnth0].
      have -> : nth pp (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map; apply nth_error_Some; change (0 + q) with q in hi; congruence|].
        rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
      have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i) (map Es (List.rev occ)) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
        replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i)) with (mvp_cap_index occ i) by lia.
        rw hnth0. reflexivity. }
      rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
    destruct (IHt g q #|occ| Es _ (fun i => 0 + mvp_cap_index occ (i - 0)) ind1 u1 args1 k' Bs eq_refl hio ho0 hk'i hsa hcov' hl fit hγ hγc icl csin hE2) as [hr].
    exact hr.
  - (* Run 49 (route G): a lambda over a lifted inner occurrence: the lambda
       case above, the body being read through its lifts as in the
       previous case *)
    subst a.
    have hsub : forall i', In (S i') (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i' occ
      := fun i' hi => tau_inner_caps_sub_lamup q ind0 u args na sA sS A B b ind1 u1 args1 i' ha (eq_sym et4) hi.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by (rw et4; exact (tau_src_occb_strip _ (tau_src_occb_lam _ _ _ _ _ _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha))))).
    destruct (mvp_lamup_occ_h_inv _ _ _ hg) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & hcA & _)].
    injection e1 as _ _ _ eA _ _. subst A1.
    have eab : exists B' b', mvp_abstract occ q (tLambda na sA sS A B b) = tLambda na sA sS (mvp_abstract occ q A) B' b'
      by (eexists _, _; reflexivity).
    destruct eab as (B' & b' & eab).
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap].
    apply tau_interp_lam_ext_mem.
    + rw mvp_abstract_rename. apply habs. intros i hi. rw noccur_between_nested_map_names.
      apply closedn_noccur_between. eapply closed_upwards; [exact hcA|lia].
    + intros x hxA.
      set (CE := tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ))).
      assert (hγx : forall i, scons x Es (S q + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγ i)).
      assert (hγcx : forall i, scons x CE (S #|occ| + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγc i)).
      assert (hE2 : forall i, In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) ->
        scons x CE (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ≡ scons x Es i).
      { intros [|i'] hi; [reflexivity|].
        replace (S i' - 1) with i' by lia.
        change (scons x CE (1 + mvp_cap_index occ i') ≡ Es i').
        change (scons x CE (1 + mvp_cap_index occ i')) with (CE (mvp_cap_index occ i')).
        destruct (tau_cap_index_in occ i' (hsub i' hi)) as [hlt hnth].
        unfold CE, tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i') #|mvp_key_caps rest kn tg md k|); [|lia].
        rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
        rw map_nth hnth. reflexivity. }
      assert (csin : forall p B0, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B0 ->
        nth p (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B0).
      { have hP : forall c, c <> tg -> negb (c == tg).
        { intros c0 hc0. destruct (c0 == tg) eqn:e; [|reflexivity]. exfalso. apply hc0. exact (eqb_eq _ _ e). }
        intros pp B0 hB. destruct (ity pp B0 hB) as [(r & c & hr & hc & hlt & ->)|(_ & hr0 & na2 & sA2 & sS2 & A2 & B2 & t2 & ea & hwf & ->)].
        2:{ (* run 27 (C3): the capture [0] is the bound value [x] *)
          injection ea as _ _ _ eA _ _. subst A2.
          rw /mvp_ref_idx nth_error_map in hr0.
          destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
          injection hr0 as hr0. destruct i as [|i']; [|cbn in hr0; discriminate hr0].
          have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = x.
          { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
            rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
          have hw : wfm (fun c => negb (c == tg)) 0 _ = true := hwf.
          refine (transpS (fun X => x ∈ X) _ hxA).
          refine (trans (interp_genv g' gt w 0 _ CE _ hw (tau_target_genv_at_agree gt tg mt caps)) _).
          exact (interp_closed gt w 0 _ CE junk _ hw (fun n hn => match Nat.nlt_0_r n hn with end)). }
        rw /mvp_ref_idx nth_error_map in hr.
        destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
        injection hr as hr.
        have hii : In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
        destruct i as [|i']; [exfalso; cbn in hr; discriminate hr|].
        have hr1 : (S i' <? 1) = false by reflexivity. rw hr1 in hr. injection hr as hr.
        have er0 : mvp_cap_index occ (S i' - 1) = r := hr.
        have er : r = mvp_cap_index occ (S i' - 1) by lia. clear er0 hr.
        replace (S i' - 1) with i' in er by lia. subst r.
        destruct (tau_cap_index_in occ i' (hsub i' hii)) as [hlt0 hnth0].
        have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = Es i'.
        { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
          rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
        have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i') (map Es (List.rev occ)) ∅ = Es i'.
        { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
          replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i')) with (mvp_cap_index occ i') by lia.
          rw hnth0. reflexivity. }
        rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
      destruct (IHt g (S q) (S #|occ|) (scons x Es) (scons x CE) (fun i => if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ind1 u1 args1 k' Bs
        eq_refl hio ho0 hk'i hsa hcov' hl fit hγx hγcx icl csin hE2) as [hr].
      have emap : mvp_ref_idx 1 occ (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)) =
        map (fun i => tRel (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1))) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1))).
      { rw /mvp_ref_idx. apply map_ext_in => i hi. by destruct (i <? 1). }
      refine (SetLogic.trans (tau_interp_strip_names _ _ _ _ _) (SetLogic.trans _ (SetLogic.sym (tau_interp_rewrap0 _ _ _ _ _)))).
      rw -et4 emap. exact hr.
Qed.

(** An inner occurrence read at depth [q'] in [E1] is the reference to its
    copy read at depth [m2] in [E2]: both environments carry the block
    parameters above these depths. *)
Lemma tau_inner_ref_interp t : tau_ref_stmt t.
Proof.
  induction t as [t IHt] using mvp_occ_ind_u.
  intros g q' m2 E1 E2 f ind1 u1 args1 k' Bs et hio hoa hk'i hsa hcov hl fit hγ hγ2 caplen csfit hE2. subst t. constructor.
  have hk' : In k' (mvp_keys rest kn tg md) by (apply mvp_dedup_complete, in_or_app; left; exact hk'i).
  destruct (mvp_inner_occ_h_inv _ _ _ _ _ hio) as (cdecl' & body' & hlk' & hb' & hidx' & hlen').
  refine (trans (tau_container_field_transfer_core g q' (tInd ind1 u1 args1) ind1 k' Bs E1 hoa hk' hsa hl fit hγ _ _ _) _).
  - exact caplen.
  - exact csfit.
  - intros ind2 u2 args2 a2 n2 t2 e2 ha2 einn2 habs. injection e2 as <- <- <-.
    assert (hγc : forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k'| Bs
        (map E1 (List.rev (mvp_occ_captures rest q' (tInd ind1 u1 args1)))) (#|mvp_occ_captures rest q' (tInd ind1 u1 args1)| + i)
      ≡ penv gt w mt Bs i).
    { intros i. rw caplen. unfold tau_cap_env. destruct (Nat.ltb_spec (#|mvp_key_caps rest kn tg md k'| + i) #|mvp_key_caps rest kn tg md k'|); [lia|].
      replace (#|mvp_key_caps rest kn tg md k'| + i - #|mvp_key_caps rest kn tg md k'|) with i by lia. reflexivity. }
    refine (tau_inner_arg g q' ind1 u1 args1 ind1 k' Bs E1 a2 n2 t2 hoa hk' hsa hl fit hγ hγc caplen csfit hcov ha2 einn2 habs _).
    destruct (mvp_inner_view_inv _ _ _ _ _ _ einn2) as [(_ & e & _)|[(_ & _ & _ & na & sA & sS & A & B & e)|[(_ & e & _)|(_ & _ & _ & na & sA & sS & A & B & b & ea & e)]]].
    + subst t2. exact (proj1 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))).
    + exact (proj1 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))) _ _ _ _ _ _ e).
    + (* Run 39 (D1): a lifted inner occurrence *)
      rw e. exact (proj1 (proj2 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))))).
    + (* Run 49: a lambda over a lifted inner occurrence *)
      rw e. exact (proj2 (proj2 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2)))) _ _ _ _ _ _ ea).
  - rw /mvp_original_field hoa. cbn [nested_field_target].
    have -> : mvp_occ_indices rest kn tg (tInd ind1 u1 args1) = []
      by rw /mvp_occ_indices /mvp_ind_npars hlk' -hlen' skipn_all.
    rw -(mvp_base_inner rest kn tg md k' hk'i).
    have lo : #|mvp_originals rest kn tg md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
    rw lo.
    set (J' := #|md.(ind_bodies)| + (mvp_base rest kn tg md k' + inductive_ind ind1)).
        have eu : ind_universes mt = Monomorphic_ctx by (rw mt_univ; exact mono).
    have hnpt : ind_npars mt = np := tau_target_npars.
    have Bsl : #|Bs| = ind_npars mt by rw hnpt.
    have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
    have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
    set (ic := mvp_occ_captures rest q' (tInd ind1 u1 args1)) in *.
    pose proof (h1 := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q' E1 J' (map tRel (List.rev ic)) hγ).
    pose proof (h2 := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl m2 E2 J' (map (fun i => tRel (f i)) (List.rev ic)) hγ2).
    rw eu hnpt in h1. rw eu hnpt in h2.
    rw !app_nil_r /mvp_instance mono.
    refine (trans h1 (trans _ (sym h2))). apply fequal. rw !map_map.
    apply ST.map_eqS. intros i hi. apply in_rev in hi. cbn [interp]. exact (sym (hE2 i hi)).
Qed.

Theorem tau_container_field_transfer g q t ind k Bs Es :
  mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q t q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  interp gs w Es t ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin htg hl fit hγ caplen csfit hinn.
  refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
    (src_occb_ok _ _ _ _ htg)) _).
  refine (tau_container_field_transfer_core g q t ind k Bs Es hocc hin htg hl fit hγ caplen csfit _).
  intros ind0 u args a n t' -> ha einn habs.
  assert (hγc : forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs
      (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) (#|mvp_occ_captures rest q (tInd ind0 u args)| + i)
    ≡ penv gt w mt Bs i).
  { intros i. rw caplen. unfold tau_cap_env. destruct (Nat.ltb_spec (#|mvp_key_caps rest kn tg md k| + i) #|mvp_key_caps rest kn tg md k|); [lia|].
    replace (#|mvp_key_caps rest kn tg md k| + i - #|mvp_key_caps rest kn tg md k|) with i by lia. reflexivity. }
  exact (tau_inner_arg g q ind0 u args ind k Bs Es a n t' hocc hin htg hl fit hγ hγc caplen csfit hinn ha einn habs
    (tau_inner_ref_interp t')).
Qed.

(** ** Constructor fields (G6b): the source constructor telescope read in
    the τ step corresponds field by field to the compiled telescope. *)

Context (deps : mvp_deps_capb rest kn tg md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (capsok : mvp_caps_okb rest kn tg md) (idx : mvp_indices_okb kn tg md).

(** A field into the source block itself is not an occurrence of a container
    (the generic-target form of [rec_arg_facts]). *)
Lemma tau_rec_arg_facts b c dd Δd ind' u' args' s' : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  In dd c.(cstr_args) ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\
  (forall g q, mvp_occurrence rest kn tg md g q dd.(decl_type) = None) /\
  src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
Proof.
  intros hbi hci hd hdec hm.
  assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
  { move: fok => /forallb_forall /(_ b hbi) /forallb_forall /(_ c hci) /forallb_forall /(_ dd hd). exact. }
  have hso : src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
  { rw /src_occb (mvp_bounded_okb_spec kn md bnd b c dd hbi hci hd). move: h => /andP [-> _]. reflexivity. }
  move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm.
    move: hn => /andP [hn _]. by rw hm eqb_refl in hn.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rw hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
    injection e as e1 _ e3. subst ind0 args0.
    have hlt' : inductive_ind ind' < #|md.(ind_bodies)|.
    { have hs : nth_error (mvp_arities #|md.(ind_params)| md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
      apply nth_error_Some in hs. by rw /mvp_arities length_map in hs. }
    split; [exact hlt'|split; [exact hargs|split; [|exact hso]]].
    intros g q. rw /mvp_occurrence. destruct (mvp_iocc rest kn (decl_type dd)) eqn:hno; [|reflexivity].
    destruct (g <=? q); [|reflexivity].
    destruct (decl_type dd) eqn:et; try reflexivity.
    cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm. cbn in hno.
    move: hno => /andP [hn' _]. by rw hm eqb_refl in hn'.
Qed.

Section TCtor.
Context (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors))
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let Tc := List.rev c.(cstr_args).
Let fo := mvp_first_occ rest kn Tc.
Let rn := nested_map_names (mvp_rename kn tg).
Let o := #|mvp_originals rest kn tg md|.

Lemma tau_field_facts i d : nth_error Tc i = Some d ->
  decl_body d = None /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d).
Proof.
  intros hi.
  move: deps => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
  split.
  - move: (proj1 (forallb_forall _ _) (mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps) d (nth_error_In _ _ hi)).
    rw /is_assumption. by case: decl_body.
  - move: fok => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) /forallb_forall hf.
    have hd : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
    move: (hf _ hd) => /andP [htg _].
    have hbd := mvp_bounded_okb_spec kn md bnd b c d hb hc hd.
    by apply/andP.
Qed.

Lemma tau_field_corr q d Es : nth_error Tc q = Some d ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg md fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  interp gs w Es d.(decl_type) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) o (mvp_original_field rest kn tg md fo q d.(decl_type))).
Proof.
  intros hq hEs capinv.
  destruct (tau_field_facts q d hq) as [hbody htg].
  destruct (mvp_occurrence rest kn tg md fo q (decl_type d)) as [[ind k]|] eqn:hocc.
  - have hk := mvp_keys_complete rest kn tg md b c q d ind k hb hc hq hocc.
    move: (deps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
    have hcaps := mvp_caps_okb_spec rest kn tg md b c q d ind k capsok hb hc hq hocc.
    have hccl := kx_ccl.
    refine (tau_container_field_transfer fo q _ ind k Bs Es hocc hk htg hl fit hEs _ _
      (fun q1 t1 q2 t2 ind' k' hs hr ho => mvp_inner_keys_complete0 rest kn tg md b c q d q1 t1 q2 t2 ind' k' hb hc hq hs hr
        (ltac:(rw -mvp_occurrence_k; exact ho)))).
    + rw -(mvp_binders_sim_length _ _ hcaps) mvp_cap_binders_length. reflexivity.
    + intros p B hp. rw -(proj2 hcaps) /mvp_cap_binders nth_error_map nth_error_mapi in hp.
      destruct (nth_error (List.rev (mvp_occ_captures rest q (decl_type d))) p) as [i|] eqn:hi; [|discriminate].
      have hin : In i (mvp_occ_captures rest q (decl_type d)) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
      destruct (mvp_caps_closedb_spec rest kn tg md b c q d (ind, k) hccl hb hc hq hocc i hin) as (e & he & hcl).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdeps q d (ind, k) hq hocc i hin) as (hlt & hfix & _).
      cbn [Nat.add] in hlt, hfix.
      destruct (hfix hlt) as (d' & hd' & hfx). fold Tc in he, hd'. rw he in hd'. injection hd' as <-.
      have eqi : q - 1 - i = q - S i by lia.
      cbn in hp. fold Tc in hp. rw eqi he in hp. cbn in hp. injection hp as <-.
      have elow : mvp_lower (q - S i) (decl_type e) = decl_type e by rw /mvp_lower PCUICClosed.subst_closedn.
      rw elow. fold rn.
      have elift : lift0 p (rn (decl_type e)) = rn (decl_type e).
      { rw /rn -nested_map_names_lift lift_closed //. }
      rw elift.
      have hpl := nth_error_Some_length hi.
      rw (nth_indep _ ∅ (Es 0)); [rw length_map; exact hpl|].
      rw (map_nth Es) (nth_error_nth _ _ _ hi).
      have hpos : q - S i < q by lia.
      pose proof (h := capinv (q - S i) e hpos he hfx hcl).
      have eqj : q - 1 - (q - S i) = i by lia.
      rw eqj in h. exact h.
  - rw /mvp_original_field hocc mvp_view_of_term_target.
    exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)).
Qed.

(* G7e (E4): the types of the compiled fields do not depend on the sort
   annotations of the field list. *)
Lemma mvp_fields_types t u oo f res : forall (T T' : context) q0, map decl_type T = map decl_type T' ->
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T res)) =
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T' res)).
Proof.
  induction T as [|d T IH]; intros [|d' T'] q0 e; try discriminate; [reflexivity|].
  cbn in e. injection e as e1 e2.
  cbn [mvp_fields nested_constructor_fields map vass decl_type]. rw e1. now rw (IH T' _ e2).
Qed.

(** Run 138 (L6): generalised in place over the field view [fv] of the
    compiled constructor, its fixed-field predicate [fvx], the instance and
    the number fv originals; the per-field facts fv the compile view
    ([tau_field_corr], [tau_rec_arg_facts], [mvp_fixedb]) become the
    hypotheses [hcorr], [hrec], [hfix], [hidx]; [tau_sfields_corr] is the
    compile instance. *)
Lemma tau_sfields_corr_of (inst : Instance.t) (oo : nat) (fv : nat -> term -> nested_field_view) (fvx : nat -> term -> bool)
  (hcorr : forall q d Es, nth_error Tc q = Some d ->
     (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
     (forall p e, p < q -> nth_error Tc p = Some e -> fvx p e.(decl_type) ->
        closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
     interp gs w Es d.(decl_type) ≡ interp g' w Es (nested_field_target tg inst oo (fv q d.(decl_type))))
  (hrec : forall q d Δ ind' u' args' s', nth_error Tc q = Some d ->
     PCUICInductiveRenaming.decompose_prods d.(decl_type) Sort.sProp = (Δ, tInd ind' u' args', s') ->
     ind'.(inductive_mind) = kn ->
     forallb (no_ind_occ kn) args' /\ src_occb kn tg #|md.(ind_bodies)| d.(decl_type) /\
     nested_field_target tg inst oo (fv q d.(decl_type)) = rn d.(decl_type))
  (hfix : forall q d, nth_error Tc q = Some d -> fvx q d.(decl_type) ->
     nested_field_target tg inst oo (fv q d.(decl_type)) = rn d.(decl_type) /\ no_ind_occ tg (rn d.(decl_type)))
  (hidx : forall t, In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t)
  L : forall q R Es Et res,
  (forall i d, nth_error L i = Some d -> nth_error Tc (q + i) = Some d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) -> (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  tau_env_rel R Es Et ->
  tau_fields_okb tg mt q R (nested_constructor_fields tg inst oo
    (mvp_fields fv q L res)) (map rn c.(cstr_indices)) = true ->
  (forall p e, p < q -> nth_error Tc p = Some e -> fvx p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q L
    (nested_constructor_fields tg inst oo (mvp_fields fv q L res))
    c.(cstr_indices) (map rn c.(cstr_indices)) Es Et.
Proof.
    have eu : ind_universes mt = Monomorphic_ctx by (rw mt_univ; exact mono).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  induction L as [|d L IH]; intros q R Es Et res hL hEs hEt rel okb capinv.
  - cbn [mvp_fields nested_constructor_fields sfields_corr]. cbn [mvp_fields nested_constructor_fields tau_fields_okb] in okb.
    rw map_map. apply ST.map_eqS. intros t ht.
    destruct (andb_prop _ _ (proj1 (forallb_forall _ _) okb (rn t) (in_map _ _ _ ht))) as [hnoR hfree].
    have hso := hidx t ht.
    refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ hso)) _).
    refine (trans (tau_free_interp gt tg mt caps [] v _ _ Es hfree) _).
    exact (tau_noR_interp gt w R _ Es Et hnoR rel).
  - cbn [mvp_fields nested_constructor_fields sfields_corr decl_type vass].
    cbn [mvp_fields nested_constructor_fields tau_fields_okb decl_type vass] in okb.
    set (tt := nested_field_target tg inst oo (fv q (decl_type d))) in *.
    destruct (andb_prop _ _ okb) as [okd okr].
    have hq : nth_error Tc q = Some d. { have h := hL 0 d eq_refl. now rw Nat.add_0_r in h. }
    pose proof (e1 := hcorr q d Es hq hEs capinv).
    pose proof (e2 := tau_field_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q R Es Et tt okd hEt rel).
    split; [split|].
    + unfold sfield_sem. revert e2.
      destruct (classify_ifield _ _ _ _ _ tt); intros e2; first [exact (trans e1 e2)|exact e2].
    + intros Δ ind' u' args' s' hdec hm.
      destruct (hrec q d Δ ind' u' args' s' hq hdec hm) as [hargs [hso ett]]. fold tt in ett.
      destruct (decompose_prods_rename (mvp_rename kn tg) _ _ _ _ _ hdec) as [Δ' [hdec' hlen]].
      fold rn in hdec'. rw -ett in hdec'.
      destruct ind' as [m' i']. cbn in hm. subst m'.
      unfold rn in hdec'. cbn [nested_map_names] in hdec'.
      rw /nested_map_inductive /mvp_rename /= eqb_refl in hdec'.
      have okd2 := okd. unfold tau_field_okb in okd2. cbv zeta in okd2. apply andb_prop in okd2 as [noR okd'].
      revert okd'.
      destruct (classify_ifield _ _ _ _ _ tt) as [j it| |] eqn:kind; intros okd'.
      * destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [ett' _].
        rw ett' in hdec'. cbn [PCUICInductiveRenaming.decompose_prods] in hdec'.
        assert (hΔ := f_equal (fun x => fst (fst x)) hdec'). cbn [fst] in hΔ.
        assert (hT := f_equal (fun x => snd (fst x)) hdec'). cbn [fst snd] in hT.
        injection hT as hji hu ha.
        rw -hΔ in hlen. cbn in hlen.
        split; [rw -hlen; reflexivity|]. split; [cbn; rw -hji; reflexivity|].
        assert (ea : map (interp gs w Es) args' ≡ map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) args')).
        { rw map_map. apply ST.map_eqS. intros a0 ha0.
          have hs0 : src_occb kn tg #|md.(ind_bodies)| a0.
          { have hT' := decompose_prods_noocc tg _ _ _ _ _ (proj1 (andb_prop _ _ hso)) hdec. cbn in hT'.
            move: hT' => /andP [_ /forallb_forall /(_ a0 ha0) ht].
            rw /src_occb ht /=. apply (ind_occ_ok_impl (fun i => negb (kn == i.(inductive_mind)))).
            - intros [mi ii] hi. rw /kn_bounded /=. cbn in hi.
              destruct (eqb_spec mi kn) as [->|]; [by rw eqb_refl in hi|reflexivity].
            - apply no_ind_occ_ok. move: hargs => /forallb_forall. now apply. }
          exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
            (src_occb_ok _ _ _ _ hs0)). }
        unfold mvp_rename in ea. rw -ha map_app in ea.
        assert (eB : map (interp g' w Es) (container_args (ind_npars mt) q) ≡ Bs).
        { have h := @iblock_args_interp cf gt tg mt xpredT sht [] v Es Bs q Bsl hEs.
          unfold container_args in h |- *. rw map_map in h. rw map_map. exact h. }
        assert (eit : map (interp g' w Es) it ≡ map (interp gt w Et) it).
        { refine (trans (tau_free_interp_map gt tg mt caps [] v _ it Es okd') _).
          apply ST.map_eqS. intros a0 ha0. apply (tau_noR_interp gt w R a0 Es Et); [|exact rel].
          unfold tau_noR in noR |- *. apply forallb_forall. intros r hr.
          have h := proj1 (forallb_forall _ _) noR r hr. rw ett' in h. cbn in h.
          rw forallb_app in h. apply andb_prop in h as [_ h].
          exact (proj1 (forallb_forall _ _) h a0 ha0). }
        refine (trans ea _).
        exact (trans (fequal (fun l => l ++ map (interp g' w Es) it) eB) (fequal (fun l => Bs ++ l) eit)).
      * discriminate okd'.
      * unfold tau_free in okd'.
        have h := decompose_prods_wfm_head _ _ _ _ _ _ _ _ _ okd' hdec'.
        cbn in h. rw eqb_refl in h. discriminate h.
    + intros a a' link.
      apply (IH (S q) (tau_bump (tau_field_recb tg mt q tt) R) (scons a' Es) (scons a Et) res).
      * intros i d' hi. have h := hL (S i) d' hi. now rw -plus_n_Sm in h.
      * intros i. exact (hEs i).
      * intros i. exact (hEt i).
      * apply tau_env_rel_scons; [exact rel|]. intros hrc. unfold tau_field_recb in hrc.
        unfold sfield_link in link. revert hrc link.
        destruct (classify_ifield _ _ _ _ _ tt); intros hrc link; try discriminate. exact (fstS link).
      * exact okr.
      * intros p e hp hpe hfix0 hcl. destruct (Nat.eq_dec p q) as [->|ne'].
        -- rw hq in hpe. injection hpe as <-.
           have e0 : S q - 1 - q = 0 by lia. rw e0. cbn [scons].
           destruct (hfix q d hq hfix0) as [ett hno]. fold tt in ett.
           unfold sfield_link in link. rw ett in link.
           rw (no_ind_occ_fixed tg xpredT _ _ q _ hno) in link.
           pose proof (h := transpS (fun X => X ∈ _) (sym (fstS link)) (sndS link)).
           refine (transpS (fun X => a' ∈ X) _ h).
           apply (interp_noccur gt w _ xpredT); [|intros i hi; discriminate].
           intros k _. rw noccur_between_nested_map_names. apply closedn_noccur_between.
           apply (closed_upwards (k := 0)); [exact hcl|lia].
        -- have hp' : p < q by lia.
           have e0 : S q - 1 - p = S (q - 1 - p) by lia. rw e0. cbn [scons].
           exact (capinv p e hp' hpe hfix0 hcl).
Qed.


Lemma tau_sfields_corr L : forall q R Es Et res,
  (forall i d, nth_error L i = Some d -> nth_error Tc (q + i) = Some d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) -> (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  tau_env_rel R Es Et ->
  tau_fields_okb tg mt q R (nested_constructor_fields tg (mvp_instance md) o
    (mvp_fields (mvp_original_field rest kn tg md fo) q L res)) (map rn c.(cstr_indices)) = true ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg md fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q L
    (nested_constructor_fields tg (mvp_instance md) o (mvp_fields (mvp_original_field rest kn tg md fo) q L res))
    c.(cstr_indices) (map rn c.(cstr_indices)) Es Et.
Proof.
  apply (tau_sfields_corr_of (mvp_instance md) o (mvp_original_field rest kn tg md fo) (mvp_fixedb rest kn tg md fo)).
  - exact tau_field_corr.
  - intros q d Δ ind' u' args' s' hq hdec hm.
    have hin : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hq).
    destruct (tau_rec_arg_facts b c d Δ ind' u' args' s' hb hc hin hdec hm) as [_ [hargs [hocc hso]]].
    split; [exact hargs|split; [exact hso|]].
    rw /mvp_original_field hocc mvp_view_of_term_target. reflexivity.
  - intros q d hq hfx.
    destruct (andb_prop _ _ hfx) as [hnokn hnone].
    destruct (mvp_occurrence rest kn tg md fo q (decl_type d)) as [ik|] eqn:hocc; [discriminate|].
    destruct (tau_field_facts q d hq) as [_ htg]. destruct (andb_prop _ _ htg) as [hnotg _].
    split; [by rw /mvp_original_field hocc mvp_view_of_term_target|].
    exact (no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg).
  - intros t ht. exact (mvp_indices_okb_spec kn tg md idx b c t hb hc ht).
Qed.

End TCtor.

(** ** Parameters and the inductive semantics (G6b) *)

Context (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = np).

Lemma tau_ptel_target : ptel mt = ptel md.
Proof. rw /ptel mt_params. now rw (mvp_params_context md hpa). Qed.

Lemma tau_penv_transfer pv j : penv gs w md pv j ≡ penv gt w mt pv j.
Proof.
  unfold penv. rw tau_ptel_target. apply ST.tenv_assumptions; [| |reflexivity]; rw /ptel forallb_rev; exact hpa.
Qed.

Section TBody.
Context (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b)
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let b' := nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md| (mvp_params md) i
  (mvp_original_body rest kn tg md b).

Lemma tau_body_target : nth_error mt.(ind_bodies) i = Some b'.
Proof. exact (mt_orig i b hb). Qed.

(** Run 138 (L6): [tau_sctors_corr] generalised in place over the
    constructor views: the compiled constructors are [map F b.(ind_ctors)],
    whose fields are [mvp_fields (fvc c)] over sort annotations [ssc c] with
    the source field types; the per-field facts are those of
    [tau_sfields_corr_of]. *)
Lemma tau_sctors_corr_of (inst : Instance.t) (oo : nat) (F : constructor_body -> constructor_body)
  (fvc : constructor_body -> nat -> term -> nested_field_view) (fvxc : constructor_body -> nat -> term -> bool)
  (ssc : constructor_body -> context) (resc : constructor_body -> nat -> list term)
  (hF : forall c, In c b.(ind_ctors) ->
     List.rev (F c).(cstr_args) = nested_constructor_fields tg inst oo (mvp_fields (fvc c) 0 (ssc c) (resc c)) /\
     map decl_type (ssc c) = map decl_type (List.rev c.(cstr_args)) /\
     (F c).(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices) /\
     tau_fields_okb tg mt 0 [] (List.rev (F c).(cstr_args)) (F c).(cstr_indices) = true)
  (hcorr : forall c, In c b.(ind_ctors) -> forall q d Es, nth_error (List.rev c.(cstr_args)) q = Some d ->
     (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
     (forall p e, p < q -> nth_error (List.rev c.(cstr_args)) p = Some e -> fvxc c p e.(decl_type) ->
        closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (nested_map_names (mvp_rename kn tg) e.(decl_type))) ->
     interp gs w Es d.(decl_type) ≡ interp g' w Es (nested_field_target tg inst oo (fvc c q d.(decl_type))))
  (hrec : forall c, In c b.(ind_ctors) -> forall q d Δ ind' u' args' s', nth_error (List.rev c.(cstr_args)) q = Some d ->
     PCUICInductiveRenaming.decompose_prods d.(decl_type) Sort.sProp = (Δ, tInd ind' u' args', s') ->
     ind'.(inductive_mind) = kn ->
     forallb (no_ind_occ kn) args' /\ src_occb kn tg #|md.(ind_bodies)| d.(decl_type) /\
     nested_field_target tg inst oo (fvc c q d.(decl_type)) = nested_map_names (mvp_rename kn tg) d.(decl_type))
  (hfix : forall c, In c b.(ind_ctors) -> forall q d, nth_error (List.rev c.(cstr_args)) q = Some d -> fvxc c q d.(decl_type) ->
     nested_field_target tg inst oo (fvc c q d.(decl_type)) = nested_map_names (mvp_rename kn tg) d.(decl_type) /\
     no_ind_occ tg (nested_map_names (mvp_rename kn tg) d.(decl_type)))
  (hidx : forall c, In c b.(ind_ctors) -> forall t, In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) :
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map F b.(ind_ctors)).
Proof.
  assert (gen : forall Cs, (forall x, In x Cs -> In x b.(ind_ctors)) ->
    sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn Cs (map F Cs)); [|exact (gen _ (fun x h => h))].
  induction Cs as [|c Cs IH]; intros hsub; cbn [map sctors_corr]; [constructor|].
  split; [|apply IH; intros x hx; apply hsub; now right].
  have hc : In c b.(ind_ctors) by (apply hsub; now left).
  destruct (hF c hc) as (eargs & ety & eidx & okb).
  have etys := mvp_fields_types tg inst oo (fvc c) (resc c) _ _ 0 ety.
  rw eargs eidx in okb |- *.
  erewrite tau_fields_okb_types in okb; [|exact etys].
  eapply sfields_corr_types; [exact (eq_sym etys)|].
  apply (tau_sfields_corr_of c Bs hl inst oo (fvc c) (fvxc c) (hcorr c hc) (hrec c hc) (hfix c hc) (hidx c hc)
    (List.rev c.(cstr_args)) 0 [] _ _ _).
  - intros j d hj. exact hj.
  - intros j. exact (tau_penv_transfer Bs j).
  - intros j. reflexivity.
  - apply tau_env_rel_nil. intros j. exact (tau_penv_transfer Bs j).
  - exact okb.
  - intros p e hp. exfalso. lia.
Qed.

Lemma tau_sctors_corr : sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) b'.(ind_ctors).
Proof.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  have hctors := proj1 (forallb_forall _ _) (orig_okb i b' (nth_error_Some_length hb) tau_body_target).
  revert hctors.
  cbn [b' nested_declaration_body ind_ctors mvp_original_body nbv_constructors nbv_sort].
  rw map_map.
  set (F := fun x : constructor_body => nested_declaration_constructor tg (mvp_instance md)
    #|mvp_originals rest kn tg md| (mvp_params md) i (ind_sort b) (mvp_original_constructor rest kn tg md x)).
  intros hctors.
  pose (fo := fun c : constructor_body => mvp_first_occ rest kn (List.rev c.(cstr_args))).
  apply (tau_sctors_corr_of (mvp_instance md) #|mvp_originals rest kn tg md| F
    (fun c => mvp_original_field rest kn tg md (fo c)) (fun c => mvp_fixedb rest kn tg md (fo c))
    (fun c => mvp_orig_sorts rest kn tg md (fo c) 0 (List.rev c.(cstr_args)))
    (fun c q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
  - intros c hc.
    have okb := hctors (F c) (in_map F _ _ hc).
    (* G7e (E4): only the sort annotations of the occurrence fields differ
       from the source field list; the semantic checks read the types. *)
    have ety := mvp_orig_sorts_types rest kn tg md (fo c) 0 (List.rev c.(cstr_args)).
    have eidx : (F c).(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
    { rw /F /= ST.nested_fields_result skipn_app skipn_all2; [by rw mvp_params_at_length /mvp_params List.length_rev length_map|].
      by rw mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0. }
    split; [by rw /F /= List.rev_involutive|split; [exact (ety hxf)|split; [exact eidx|exact okb]]].
  - intros c hc. exact (tau_field_corr b hbin c hc Bs hl fit).
  - intros c hc q d Δ ind' u' args' s' hq hdec hm.
    have hin : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hq).
    destruct (tau_rec_arg_facts b c d Δ ind' u' args' s' hbin hc hin hdec hm) as [_ [hargs [hocc hso]]].
    split; [exact hargs|split; [exact hso|]].
    rw /mvp_original_field hocc mvp_view_of_term_target. reflexivity.
  - intros c hc q d hq hfx.
    destruct (andb_prop _ _ hfx) as [hnokn hnone].
    destruct (mvp_occurrence rest kn tg md (fo c) q (decl_type d)) as [ik|] eqn:hocc; [discriminate|].
    destruct (tau_field_facts b hbin c hc q d hq) as [_ htg]. destruct (andb_prop _ _ htg) as [hnotg _].
    split; [by rw /mvp_original_field hocc mvp_view_of_term_target|].
    exact (no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg).
  - intros c hc t ht. exact (mvp_indices_okb_spec kn tg md idx b c t hbin hc ht).
Qed.

(** Run 138 (L6): [tau_ind_sem_transfer] generalised in place over the
    target body [bt] and its constructor correspondence (the old statement
    is the instance at [b'], [tau_sctors_corr]). *)
Theorem tau_ind_sem_transfer_of (bt : one_inductive_body) (hbt : nth_error mt.(ind_bodies) i = Some bt)
  (hsc : sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) bt.(ind_ctors))
  (hasm : forall c, In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args))) Is :
  Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  intros hsort ci.
  have dt : declared_minductive Σt tg mt by (rw /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rw mt_univ; exact mono).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  have Asl : #|Bs| = ind_npars md by rw hnp.
  refine (tau_source_realization Σt gt modeled wfr eq_refl tg mt xpredT sht dt φ v valid [] instt caps nopi Bs Bsl fit
    gs md [] Bs Asl i b bt hbt eq_refl ci hsort _ kn Is hsc).
  intros k c hk.
  have hass := hasm c (nth_error_In _ _ hk).
  split; [exact (proj1 (forallb_assumption_spec _) hass)|].
  apply ST.context_assumptions_forallb. rw -forallb_rev. exact hass.
Qed.

Theorem tau_ind_sem_transfer Is : Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  apply (tau_ind_sem_transfer_of b' tau_body_target tau_sctors_corr).
  intros c hc.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  move: deps => /forallb_forall /(_ _ hbin) /forallb_forall /(_ _ hc) hdeps.
  exact (mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps).
Qed.

End TBody.

End TContainerG.

(** ** Run 71: the old instance ([mt := mvp_compile rest kn tg md]).
    Its hypotheses ([copy], [keys_consistent], [keys_levels], [blk],
    [certs], [caps_copies]) give the block equations, the per-key facts
    and the per-copy realization [kx_real] of Section [TContainerG]. *)
Section TCompileInst.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hg0 : genv_ok g0) (gt : genv) (hgt : genv_ok gt)
  (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let g' := tau_target_genv_at gt tg mt caps.
Context (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md cmd) (global_levels univs))
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (blk : tau_block_okb tg mt = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.
Context (certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
      #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|).

Lemma tau_compile_mt_copy k cmd b bc : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  nth_error cmd.(ind_bodies) b = Some bc -> bc.(ind_indices) = [] ->
  ∑ B, nth_error mt.(ind_bodies) (#|md.(ind_bodies)| + (mvp_base rest kn tg md k + b)) = Some B ×
    List.rev B.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md k).
Proof.
  intros hk hc hb hidx.
  have hbody := mvp_compile_body (ft:=ft) (hxf:=hxf) rest kn tg md k cmd b bc hk hc hb.
  eexists; split; [exact hbody|].
  cbn. rw /nested_body_indices /nested_binders_context /NestedMvpCompile.mvp_copy_indices hidx /= app_nil_r List.rev_involutive.
  reflexivity.
Qed.

Lemma tau_compile_orig_okb i b' : i < #|md.(ind_bodies)| -> nth_error mt.(ind_bodies) i = Some b' ->
  forallb (fun cd => tau_fields_okb tg mt 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices)) b'.(ind_ctors) = true.
Proof.
  intros _ hb. destruct (andb_prop _ _ blk) as [_ hblk].
  exact (proj1 (forallb_forall _ _) hblk b' (nth_error_In _ _ hb)).
Qed.

Lemma tau_compile_kx_args k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  sigT (fun ue : option LevelSet.t => mvp_ue_ok ue (global_levels univs) /\
    mvp_args_capb_mt ue rest tg md mt (mvp_key_caps rest kn tg md k) k cmd = true).
Proof.
  intros hin hcmd.
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (_ & hargs & _).
  exists (mvp_key_ue rest kn k cmd tg md). split; [exact (mvp_key_ue_ok rest kn k cmd tg md _ (keys_levels k cmd hin hcmd))|].
  rw /mt mvp_args_capb_mt_eq. exact hargs.
Qed.

Lemma tau_compile_kx_real k cmd b J Bs cs Is : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  mvp_icontainer cmd = true -> #|k.2| = ind_npars cmd ->
  nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some J -> #|Bs| = np -> pars_fit gt mt w Bs ->
  #|cs| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs J (cs ++ Is) ≡
  iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs cs)) k.2) Is.
Proof.
  intros hin hcmd hic hlen hnth hl fit csl csfit.
  have cert := certs _ _ hin hcmd.
  have capscopies := caps_copies _ _ b J hin hcmd hnth.
  destruct k as [[C ui] k2]. cbn [fst snd] in *.
  have hlk : lookup_global rest C = Some (InductiveDecl cmd).
  { exact (mvp_keys_lookup0 _ _ _ _ _ _ hin hcmd). }
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cmd) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cmd xpredT := mvp_icontainer_iblock_shape cmd xpredT hic.
  set (capsk := mvp_key_caps rest kn tg md (C, ui, k2)) in *.
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (cu & hargs & _).
  cbn [fst snd] in hargs, cert, cu.
  set (ue := mvp_key_ue rest kn (C, ui, k2) cmd tg md) in *.
  have hlv := keys_levels _ _ hin hcmd.
  have hueg : mvp_ue_ok ue (global_levels univs) := mvp_key_ue_ok rest kn _ cmd tg md _ hlv.
  have hue : mvp_ue_ok ue (global_ext_levels (Σt, φ)).
  { apply mvp_key_ue_ok. intros lv hlv0. apply LevelSet.union_spec. right. exact (hlv lv hlv0). }
  have htel : mvp_cap_tel_wb ue rest mvp_wx capsk = true := mvp_args_capb_telescope ue rest tg md kn _ _ _ hargs.
  have capfree := tau_caps_free univs retro rest tg g0 (hup:=hup) (hpxs:=hpxs) wfr modeled0 ftg φ ue hueg capsk htel.
  have hF2 := tau_key_args_of_capb univs retro rest kn tg md g0 (hup:=hup) (hpxs:=hpxs) wfr modeled0 ftg φ ue hueg capsk (C, ui, k2) cmd hass hargs.
  cbn [fst snd] in hF2.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rw /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rw -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = np := TauSource.tau_target_npars rest kn tg md.
  have dc : declared_minductive Σt C cmd.
  { rw /declared_minductive /lookup_env /=. right. exact (lookup_global_Some_if_In _ _ _ hlk). }
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cmd) ui.
  { have h0 := keys_consistent _ _ hin hcmd. cbn [fst snd] in h0. rw mono in h0.
    have h1 : consistent_instance_ext (Σt, Monomorphic_ctx) (ind_universes cmd) ui.
    { refine (weakening_env_consistent_instance _ _ _ _ _ _ h0).
      apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
      exists [(tg, InductiveDecl mt)]. reflexivity. }
    exact (consistent_instance_ext_mono_ext Σt φ _ ui h1). }
  set (m := #|capsk|) in *.
  have ctl : #|map nb_type capsk| = m by rw length_map.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  pose (Ecap := tau_cap_env gt mt v [] m Bs cs).
  pose (Ks := map (interp g' w Ecap) k2).
  have hKs : #|Ks| = ind_npars cmd by rw /Ks length_map.
  assert (fitK : pars_fit gt cmd (subst_instance_valuation ui v) Ks).
  { exact (tau_key_pars_fit_any Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid m _ Bs cs
      ctl csl Bsl fit capfree csfit ue hue ui cu cmd k2 count hF2). }
  assert (hpen : forall i, i < ind_npars cmd ->
     penv gt (subst_instance_valuation ui v) cmd Ks i ≡ interp g' w Ecap (nth i (List.rev k2) (tRel 0))).
  { intros i hi. unfold penv, ptel.
    have hKl : #|Ks| = #|ind_params cmd| by rw hKs count.
    have hi' : i < #|ind_params cmd| by rw count.
    refine (trans (tenv_assumption_context gt _ cmd.(ind_params) junk Ks (bodies_assumption_context _ hpar0) hKl i hi') _).
    rw /Ks -map_rev.
    rw (nth_indep _ ∅ (interp g' w Ecap (tRel 0))); [rw length_map List.length_rev; lia|].
    rw (map_nth (interp g' w Ecap)). reflexivity. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  assert (hXs : forall j bj γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some bj ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w bj.(ind_sort)).
  { intros j bj γ hp hbj.
    have hbt := mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md j bj hbj.
    assert (hE : forall i, Ecap (m + i) ≡ penv gt w mt Bs i).
    { intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (m + i) m); [lia|].
      replace (m + i - m) with i by lia. reflexivity. }
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid Bs Bsl fit
      Ecap m j _ hE hbt.
    cbn [ind_sort nested_declaration_body mvp_original_body] in hs.
    move: hs. rw hnpt /np hp /mvp_hole_ref hp /mvp_instance eu mono. cbn. exact (fun x => x). }
  assert (hXP : forall n j bj γ, (forall i, γ (n + i) ≡ penv gt w mt Bs i) -> nth_error md.(ind_bodies) j = Some bj ->
     interp g' w γ (mvp_hole_ref tg md n j) ∈ interp_sort w bj.(ind_sort)).
  { intros n j bj γ hE hbj.
    have hbt := mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md j bj hbj.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid Bs Bsl fit
      γ n j _ hE hbt.
    cbn [ind_sort nested_declaration_body mvp_original_body] in hs.
    have e : tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args (ind_npars mt) n) = mvp_hole_ref tg md n j.
    { rw /mvp_hole_ref (TauSource.tau_target_npars rest kn tg md). reflexivity. }
    rw -e. exact hs. }
  assert (hPs : forall γ, forallb is_assumption md.(ind_params) -> forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) ->
     (forall i, γ i ≡ penv gt w mt Bs i) -> sat_ctx gt v γ md.(ind_params)).
  { intros γ ha hcu hγp.
    have emt : mt.(ind_params) = md.(ind_params).
    { rw /mt. cbn [mvp_compile nested_declaration_block ind_params]. exact (tau_params_context md ha). }
    assert (hts : tsat gt w (List.rev md.(ind_params)) junk Bs).
    { pose proof fit as fit0. destruct fit0 as [_ fit1]. rw firstn_all2 in fit1; [lia|]. unfold ptel in fit1. rw emt in fit1. exact fit1. }
    have hall : Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) md.(ind_params).
    { apply Forall_forall. intros d hd. split; [|exact (proj1 (forallb_forall _ _) hcu d hd)].
      have := proj1 (forallb_forall _ _) ha d hd. rw /is_assumption. by destruct (decl_body d). }
    refine (tau_tsat_sat_ctx_g gt hgt [] v _ γ Bs hall hts _).
    intros i. refine (trans (hγp i) _). unfold penv, ptel. rw emt. reflexivity. }
  pose proof (tb := tau_icopies_corr gt hgt tg mt caps nopi sht C cmd xpredT v ui [] cu utl _ m k2 _ Ks Bs cs
    hlen ctl csl Bsl capfree csfit hpen
    (mvp_beta_xokw ue rest) (fun D X γ x A hD h => tau_xokw_mem univs retro rest kn tg md g0 gt caps (hup:=hup) modeled wfr modeled0 ftg φ v valid ue hueg [] D X γ x A hD h) (mvp_nokdb rest tg md) (tau_nok_sound univs retro rest kn tg md g0 hg0 gt caps tgof modeled wfr modeled0 ftg φ v valid hXs (penv gt w mt Bs) hXP hPs) blk cert).
  have cc : forall b' j', nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cmd) b' = Some j' -> caps j' = m.
  { intros b' j' h. exact (caps_copies _ cmd b' j' hin hcmd h). }
  exact (tau_copy_realization Σt gt modeled wfr eq_refl C cmd xpredT ishc tg mt xpredT sht dt φ v valid ui (container_model_decl Σt gt modeled C cmd dc φ ui instc v valid)
    [] instt caps nopi _ m Ks Bs cs cc csl hKs fitK Bsl fit b J Is tb hnth).
Qed.

Lemma tau_compile_kx_cu k cmd : In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
  closedu_instance 0 k.1.2 = true.
Proof. intros hin hcmd. exact (proj1 (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd)). Qed.

Lemma tau_compile_kx_ccl : mvp_caps_closedb rest kn tg md = true.
Proof. exact (proj2 (proj2 (mvp_copy_capb_spec rest kn tg md copy))). Qed.

Context (deps : mvp_deps_capb rest kn tg md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (capsok : mvp_caps_okb rest kn tg md) (idx : mvp_indices_okb kn tg md)
  (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = np).
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.

(** The generic [tau_ind_sem_transfer] at the old instance gives the old
    statement (sanity check of the instantiation). *)
Lemma tau_compile_ind_sem_transfer i b (hb : nth_error md.(ind_bodies) i = Some b) Bs (hl : #|Bs| = np)
  (fit : pars_fit gt mt w Bs) Is : Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  have hpars : mt.(ind_params) = nested_binders_context (mvp_params md) by reflexivity.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  exact (tau_ind_sem_transfer univs retro rest kn tg md g0 gt hgt caps mt hpars
    (TauSource.tau_target_npars rest kn tg md) eq_refl (mvp_compile_original_body rest kn tg md) tau_compile_mt_copy
    tgof modeled wfr modeled0 ftg sht mono φ v valid nopi tau_compile_orig_okb
    tau_compile_kx_cu tau_compile_kx_args tau_compile_kx_ccl tau_compile_kx_real
    deps fok bnd capsok idx hpa hnp i b hb Bs hl fit Is).
Qed.

End TCompileInst.


End TauSourceG.
End ModelNestedTauSourceG.
