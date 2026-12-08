(* Distributed under the terms of the MIT license. *)
(** * Run 140: [kbx_tau] from a born model of the emitted block (L6b + insertion of the target). *)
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

From MetaRocq.SetModel Require Import NestedMvpMutualizeKKModel ModelNestedKKBornFoldIx.

Set Default Goal Selector "!".

Module ModelNestedBornKbx (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import FX := ModelNestedKKBornFoldIx.ModelNestedKKBornFoldIx Z C.
Import FX.BX FX.BX.BF FX.BX.BF.KE FX.BX.BF.KE.KM FX.BX.BF.KE.KM.E FX.BX.BF.KE.KM.E.TauGenv FX.BX.BF.KE.KM.E.L.

(** [G] at [kn], [gT] elsewhere. *)
Definition genv_over (kn : kername) (G gT : genv) : genv :=
  mk_genv (fun c => if c == kn then G.(g_const) c else gT.(g_const) c)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_ind) ind else gT.(g_ind) ind)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_ctor) ind else gT.(g_ctor) ind)
    (fun ind => if ind.(inductive_mind) == kn then G.(g_branch) ind else gT.(g_branch) ind).

Lemma genv_over_ok kn G gT : genv_ok G -> genv_ok gT -> genv_ok (genv_over kn G gT).
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]].
  split; [|split; [|split]]; intros; cbn; destruct (_ == kn); auto.
Qed.

Lemma genv_over_off kn G gT : genv_agree (fun c => negb (kn == c)) (genv_over kn G gT) gT.
Proof.
  have e : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [by rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros; cbn; rw e //; reflexivity.
Qed.

Lemma genv_over_at kn G gT (P : kername -> bool) :
  genv_agree (fun c => P c && negb (kn == c)) gT G -> genv_agree P (genv_over kn G gT) G.
Proof.
  intros [hc [hi [hk hb]]].
  have e : forall c, (c == kn) = false -> negb (kn == c).
  { intros c h. destruct (eqb_spec kn c) as [->|]; [by rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; intros; cbn;
    (destruct (_ == kn) eqn:h; [reflexivity|]); [apply hc|apply hi|apply hk|apply hb]; rw H e //.
Qed.

(** L6b plus the insertion of the target: a model [g2] of the born block
    [md2] over [d'] (agreeing with [g] off [kn]) gives the [kbx_tau]
    conclusion for [md'] whenever [md2] is the pre-environment pass of
    [md'] itself (the non-uniform pass is the identity).  Run 169: the
    model is explicit ([g2] at [kn], the target step elsewhere). *)
Theorem born_kbx_insert {cf : checker_flags} univs retro d' kn (md' md1 md2 mt : mutual_inductive_body)
  (ncs : list (term × mvp_nc)) (g : genv) :
  let tg := mvp_target_name d' kn in
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro d' ->
  fresh_global kn d' ->
  on_udecl univs md'.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs d' retro, md'.(ind_universes)) kn md' ->
  mvp_nocase_block kn md' -> mvp_zeta_block kn md' = Some md1 ->
  mvp_norm_block_g mvp_nfl_on (mvp_norm_lk d' kn md1) ncs kn md1 = Some md2 ->
  md'.(ind_bodies) <> [] -> md'.(ind_universes) = Monomorphic_ctx -> md'.(ind_variance) = None ->
  closedu_mindb md1 -> closedu_mindb md2 ->
  (forall i b, nth_error md'.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: d') retro)) md' b) ->
  (forall i b, nth_error md1.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md1) :: d') retro)) md1 b) ->
  realized_env_model (mk_global_env univs d' retro) g ->
  realized_env_model (mk_global_env univs ((tg, InductiveDecl mt) :: d') retro) (block_step g tg mt) ->
  forall g2 : genv, realized_env_model (mk_global_env univs ((kn, InductiveDecl md2) :: d') retro) g2 ->
  genv_agree (fun c => negb (kn == c)) g2 g ->
  realized_env_model
    (mk_global_env univs ((kn, InductiveDecl md') :: (tg, InductiveDecl mt) :: d') retro)
    (genv_over kn (zeta_genv g2 kn md') (block_step g tg mt)).
Proof.
  intros tg hu hrest fkn hud hon hnc hz hn ne mono hnov cl1 cl2 clA cl1' IH RT g2 R2 ag2.
  have RA := born_pass_model mvp_nfl_on univs retro d' kn md' md1 md2 ncs g g2 hu hrest fkn IH R2 ag2
               hud hon hnc hz hn ne mono hnov cl1 cl2 clA cl1'.
  set (G := zeta_genv g2 kn md') in RA.
  set (gT := block_step g tg mt) in RT.
  have tne : tg <> kn := mvp_target_name_neq d' kn.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  (* [G] and [gT] agree on the names of [d'] other than [kn] *)
  assert (hGg : genv_agree (fun c => negb (kn == c)) G g).
  { destruct ag2 as [hc [hi [hk hb]]]. split; [|split; [|split]]; intros *; intros h; cbn; [now apply hc|now apply hi|now apply hk|].
    rw /branch_of. have -> : (inductive_mind ind == kn) = false.
    { destruct (eqb_spec (inductive_mind ind) kn) as [e|]; [by rw e eqb_refl in h|reflexivity]. }
    now apply hb. }
  pose proof (sndS (block_step_target_of g tg mt)) as hgT.
  assert (hag : genv_agree (declared_name (mk_global_env univs ((kn, InductiveDecl md') :: d') retro))
               (genv_over kn G gT) G).
  { apply genv_over_at. apply genv_agree_sym.
    apply (genv_agree_trans _ _ g).
    - exact (genv_agree_weaken _ _ _ _ (fun c h => proj2 (andP h)) hGg).
    - refine (genv_agree_weaken _ _ _ _ _ hgT). intros c h. move/andP: h => [hd hk].
      destruct (eqb_spec tg c) as [<-|]; [|reflexivity]. exfalso.
      destruct (kk_declared_name_cons_inv _ _ _ _ _ _ hd) as [e|h']; [by rw e eqb_refl in hk|].
      exact (declared_name_fresh univs retro tg d' tg ftg h' eq_refl). }
  have NI := new_ind_model_insert univs retro kn md' (tg, InductiveDecl mt) d' G (genv_over kn G gT) tne hag
               (new_ind_model_of_realized _ _ kn RA).
  refine (env_model_cons_ind univs retro kn md' ((tg, InductiveDecl mt) :: d') gT _ _ RT _ (genv_over_off kn G gT) NI).
  - constructor; [exact tne|exact fkn].
  - exact (genv_over_ok kn G gT (rm_ok _ _ RA) (rm_ok _ _ RT)).
Qed.

(** Run 169: the zeta and normalisation passes keep the number of bodies. *)
Lemma born_zn_length nfl lk ncs kn (md' md1 md2 : mutual_inductive_body) :
  mvp_zeta_block kn md' = Some md1 -> mvp_norm_block_g nfl lk ncs kn md1 = Some md2 ->
  #|md2.(ind_bodies)| = #|md'.(ind_bodies)|.
Proof.
  intros hz hn.
  have [_ [_ [_ [_ [_ [_ [_ [_ e1]]]]]]]] := mvp_zeta_block_inv kn md' md1 hz.
  have [_ [_ _ e2 _ _]] := mvp_norm_block_g_inv nfl lk ncs kn md1 md2 hn.
  rw -(Forall2_length (mvp_omapi_Forall2 _ _ _ _ e2)). exact (eq_sym (Forall2_length (mvp_omapi_Forall2 _ _ _ _ e1))).
Qed.

End ModelNestedBornKbx.
