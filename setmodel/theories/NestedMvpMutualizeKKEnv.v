(* Distributed under the terms of the MIT license. *)
(** * Run 82: the whole-environment fold of the KK insertion layout.

    [mvp_kk_env_model]: under [mvp_kk_lastb] (below the newest declaration
    no block nests through a replaced name), the KK image Σ′ of
    [top :: pre ++ base] is well formed (at [mvp_true_pc]) and has a
    realized model, given a model of the KK image of the base suffix.

    The fold is by induction on [pre], invariant: wf (production criterion)
    of Σ′, [extends Σ Σ′] and a realized model ([mvp_kk_env_plain]); each
    step is [mvp_kk_env_step] (constant / kept fixed / replaced).  The top
    is either such a step, or the renamed kept block, re-checked by
    [mvp_k_keptb_stdp] ([mvp_kk_wf_kept_chk]), whose τ step is then taken at
    [mvp_true_pc].

    The per-step checks ([mvp_kk_stepb], folded by [mvp_kk_envb]) are
    decidable booleans over the KK prefix: freshness of the name in Σ′rest
    (a source name may collide with a generated target name), the τ-step
    checks of the (renamed) block, and, for a renamed block, the re-check.
    Not read by any gate. *)
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ConsistencySpec ModelTypedOccurrences ModelNestedTau ModelNestedNewInd.
From MetaRocq.SetModel Require Import SupportedSpec SupportedNestedSpec NestedMvpIContainer
  NestedMvpCompile NestedMvpTarget NestedMvpInfer ModelNestedGenv ModelNestedEnv NestedMvpMutualize
  NestedMvpMutualizeK NestedMvpMutualizePos NestedMvpMutualizeKLast NestedMvpMutualizeKKeptP
  NestedMvpMutualizeKK NestedMvpMutualizeKKModel.
Set Default Goal Selector "!".

(** ** The decidable per-step checks *)

Definition mvp_kk_freshb (kn : kername) (d : global_declarations) : bool :=
  forallb (fun x => negb (eqb kn x.1)) d.

Lemma mvp_kk_freshb_spec kn d : mvp_kk_freshb kn d -> fresh_global kn d.
Proof.
  move=> /forallb_forall h. apply Forall_forall => x hx.
  have := h x hx. case: (eqb_spec kn x.1) => // ne _. intros e. apply ne. congruence.
Qed.


Module NestedMvpMutualizeKKEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Import KM := NestedMvpMutualizeKKModel.NestedMvpMutualizeKKModel Z C.
Import KM.E KM.E.TauGenv KM.E.L.

Section KKEnvB.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (cs : list kername).
Local Abbreviation mk := (@mvp_mutualize_kk hxf ft cs).

Definition mvp_kk_stepb (rest : global_declarations) (x : kername × global_decl) : bool :=
  let d' := (mk rest).1 in
  let ρ := (mk rest).2 in
  mvp_kk_freshb x.1 d' &&
  match x.2 with
  | ConstantDecl _ => true
  | InductiveDecl md =>
    let kn := x.1 in
    let md' := mvp_kk_ren ρ kn md in
    let tg := mvp_target_name d' kn in
    mvp_s2_keys_okb d' kn tg md' &&
    mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md') :: d') Retroknowledge.empty)) md' &&
    mvp_tbl_fok d' tg md' kn && mvp_nested_cap_okb d' kn md' &&
    (if mvp_k_nestsb (map fst ρ) kn md
     then negb (mvp_k_replb cs kn md) && mvp_k_keptb_stdp (mk_global_env univs d' retro) kn md'
     else true)
  end.

Fixpoint mvp_kk_envb (pre base : global_declarations) : bool :=
  match pre with
  | [] => true
  | x :: pre' => mvp_kk_stepb (pre' ++ base) x && mvp_kk_envb pre' base
  end.

End KKEnvB.

Definition mvp_kk_axP (x : kername × global_decl) : Prop :=
  match x.2 with ConstantDecl cb => cb.(cst_quot) = None -> cb.(cst_body) <> None | _ => True end.

Section KKEnv.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (cs : list kername).
Local Abbreviation mk := (@mvp_mutualize_kk hxf ft cs).

#[local] Instance mvp_kke_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.
#[local] Instance mvp_kke_true_pst : @PositivityStable mvp_true_pc.
Proof. constructor; intros; exact tt. Qed.

Definition mvp_kk_fixP (rest : global_declarations) (x : kername × global_decl) : Prop :=
  match x.2 with InductiveDecl md => mvp_k_nestsb (map fst (mk rest).2) x.1 md = false | _ => True end.


(** One step below the top: a constant, a kept block fixed by the aliases,
    or a replaced block fixed by the aliases. *)
Lemma mvp_kk_env_step univs retro rest x {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  mvp_kk_fixP rest x ->
  mvp_kk_stepb univs retro cs rest x ->
  mvp_kk_axP x ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (x :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk rest).1 retro) ->
  extends (mk_global_env univs rest retro) (mk_global_env univs (mk rest).1 retro) ->
  forall g, realized_env_model (mk_global_env univs (mk rest).1 retro) g ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk (x :: rest)).1 retro) ×
  extends (mk_global_env univs (x :: rest) retro) (mk_global_env univs (mk (x :: rest)).1 retro) ×
  ∑ g', realized_env_model (mk_global_env univs (mk (x :: rest)).1 retro) g'.
Proof.
  destruct x as [kn [cb|md]]; intros hfix hst hax wfs wf0 ext g IH;
    move: hst; rw /mvp_kk_stepb; cbn [fst snd]; move=> /andP [/mvp_kk_freshb_spec fkn hst].
  - have [w e] := mvp_kk_wf_const cs univs retro rest kn cb wfs wf0 ext fkn.
    split; [exact w|]. split; [exact e|].
    eexists. exact (mvp_kk_model_const cs univs retro rest kn cb g w hax IH).
  - move: hst => /andP [/andP [/andP [/andP [hs2 clo] htbl] hck] _].
    have md'e : mvp_kk_ren (mk rest).2 kn md = md by rw /mvp_kk_ren (hfix : mvp_k_nestsb (map fst (mk rest).2) kn md = false).
    have wfs' := wfs. destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
    have onI : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
        (mk_global_env univs (mk rest).1 retro, md.(ind_universes)) kn md.
    { exact (@PCUICWeakeningEnvTyp.weakening_on_global_decl pcuic_positivity_criterion mvp_kke_pst _ _ (lift_typing typing)
        _ (mk_global_env univs (mk rest).1 retro) _ kn (InductiveDecl md)
        (PCUICWeakeningEnvTyp.weaken_env_prop_typing (gcc := structural_guard_checker_correct))
        (PCUICWeakeningEnvTyp.weaken_arities_prop_typing (gcc := structural_guard_checker_correct))
        ((hu, hd) : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro)) wf0 ext on). }
    have hud' : on_udecl univs (mvp_kk_ren (mk rest).2 kn md).(ind_universes) by rw md'e; exact hud.
    have onI' : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
        (mk_global_env univs (mk rest).1 retro, (mvp_kk_ren (mk rest).2 kn md).(ind_universes)) kn
        (mvp_kk_ren (mk rest).2 kn md) by rw md'e; exact onI.
    case hr: (mvp_k_replb cs kn md).
    + have [_ R] := mvp_kk_model_repl (pc := pcuic_positivity_criterion) cs univs retro rest kn md g
        hr wf0 (fun _ _ _ _ _ h => h) IH hud' fkn onI' clo htbl hck hs2.
      move: hs2 hck. rw md'e. set tg := mvp_target_name (mk rest).1 kn. move=> hs2.
      rw mvp_nested_cap_okb_r30_eq /mvp_nested_cap_okb_r30 /mvp_nested_cap_checksb /mvp_nested_transfer_okb -/tg.
      move=> /andP [/andP [/andP [/andP [/andP [hchk _] _] _] _] _].
      move: hchk => /andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [/andP [hshape hblk] hpa] hfo] hcv] hord] hsorts] hcopy] hdeps] hidx] _].
      have hsrc : mvp_source_okb md
        := mvp_source_okb_of_shape md hshape (mvp_fields_closed_typed univs retro (mk rest).1 kn md wf0 fkn hud onI).
      have [_ [w [e _]]] := mvp_kk_wf_repl cs univs retro rest kn md hr hfix wfs wf0 ext fkn
        hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
      split; [exact w|]. split; [exact e|]. eexists; exact R.
    + have R := mvp_kk_model_kept (pc := pcuic_positivity_criterion) (pst := mvp_kke_pst) (hup := hup) (hpxs := hpxs) cs univs retro rest kn md g
        hr hs2 wf0 (fun _ _ _ _ _ h => h) fkn IH hud' onI' clo htbl hck.
      have [w e] := mvp_kk_wf_kept_fixed cs univs retro rest kn md hr hfix wfs wf0 ext fkn.
      split; [exact w|]. split; [exact e|]. eexists; exact R.
Qed.

Lemma mvp_kk_wf_tail univs retro x rest :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (x :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro).
Proof. intros [hu hd]. depelim hd. split; assumption. Qed.

Lemma mvp_kk_axf_tail univs retro x rest :
  axiom_free (mk_global_env univs (x :: rest) retro) ->
  axiom_free (mk_global_env univs rest retro) /\
  mvp_kk_axP x.
Proof. rw /axiom_free /= => h. inversion h; subst. split; [assumption|]. destruct x as [? []]; assumption. Qed.

(** The fold below the top: every block of [pre] is plain w.r.t. a list
    [R] containing the replaced names. *)
Lemma mvp_kk_env_plain univs retro base (g0 : genv) {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf}
  (R : list kername) :
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mk base).1 retro) ->
  realized_env_model (mk_global_env univs (mk base).1 retro) g0 ->
  forall pre,
  incl (mvp_k_repl cs (pre ++ base)) R -> forallb (mvp_kk_plainb R) pre ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (pre ++ base) retro) ->
  axiom_free (mk_global_env univs (pre ++ base) retro) ->
  mvp_kk_envb univs retro cs pre base ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk (pre ++ base)).1 retro) ×
  extends (mk_global_env univs (pre ++ base) retro) (mk_global_env univs (mk (pre ++ base)).1 retro) ×
  ∑ g, realized_env_model (mk_global_env univs (mk (pre ++ base)).1 retro) g.
Proof.
  intros wfb extb Rb. induction pre as [|x pre IHp]; cbn [app]; intros inc hpl wfs haf hb.
  - split; [exact wfb|]. split; [exact extb|]. exists g0; exact Rb.
  - move: hpl hb; cbn [forallb mvp_kk_envb]; move=> /andP [hpx hpl] /andP [hst hb].
    have inc' : incl (mvp_k_repl cs (pre ++ base)) R
      := fun k hk => inc k (mvp_k_repl_app cs [x] (pre ++ base) k hk).
    have [haf' hax] := mvp_kk_axf_tail univs retro x (pre ++ base) haf.
    have hfix : mvp_kk_fixP (pre ++ base) x.
    { destruct x as [kn [cb|md]]; [exact I|]. cbn [mvp_kk_fixP fst snd]. move: hpx. rw /mvp_kk_plainb /=. case hn: mvp_k_nestsb => //= _.
      refine (mvp_kk_nestsb_mono _ _ kn md _ hn). intros k. rw mvp_kk_dom. exact (inc' k). }
    have [w [e [g Rg]]] := IHp inc' hpl (mvp_kk_wf_tail univs retro x _ wfs) haf' hb.
    exact (mvp_kk_env_step univs retro (pre ++ base) x hfix hst hax wfs w e g Rg).
Qed.

(** The whole-environment fold.  Below the newest declaration no block
    nests through a replaced name ([mvp_kk_lastb]); the newest one may, and
    is then the renamed kept block re-checked over Σ′rest. *)
Theorem mvp_kk_env_model univs retro base (g0 : genv) kn dtop pre
  {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let decls := (kn, dtop) :: pre ++ base in
  mvp_kk_lastb cs decls ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk base).1 retro) ->
  extends (mk_global_env univs base retro) (mk_global_env univs (mk base).1 retro) ->
  realized_env_model (mk_global_env univs (mk base).1 retro) g0 ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs decls retro) ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_kk_envb univs retro cs ((kn, dtop) :: pre) base ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk decls).1 retro) ×
  ∑ g, realized_env_model (mk_global_env univs (mk decls).1 retro) g.
Proof.
  intros decls hl wfb extb Rb wfs haf hb.
  move: hl; rw /decls /mvp_kk_lastb; cbn [tl]; rw forallb_app => /andP [hpl _].
  have inc : incl (mvp_k_repl cs (pre ++ base)) (mvp_k_repl cs ((kn, dtop) :: pre ++ base))
    := fun k hk => mvp_k_repl_app cs [(kn, dtop)] (pre ++ base) k hk.
  move: hb; cbn [mvp_kk_envb]; move=> /andP [hst hb].
  have [haf' hax] := mvp_kk_axf_tail univs retro (kn, dtop) (pre ++ base) haf.
  have [w [e [g Rg]]] := mvp_kk_env_plain univs retro base g0 _ wfb extb Rb pre inc hpl
    (mvp_kk_wf_tail univs retro _ _ wfs) haf' hb.
  have fixed : mvp_kk_fixP (pre ++ base) (kn, dtop) ->
      wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk decls).1 retro) ×
      ∑ g, realized_env_model (mk_global_env univs (mk decls).1 retro) g.
  { intros hfix. have [w' [_ R']] := mvp_kk_env_step univs retro (pre ++ base) (kn, dtop) hfix hst hax wfs w e g Rg.
    split; [exact (wf_production_transfer mvp_true_pc_accepts _ w')|exact R']. }
  destruct dtop as [cb|md]; [exact (fixed I)|].
  case hn: (mvp_k_nestsb (map fst (mk (pre ++ base)).2) kn md); [|exact (fixed hn)].
  move: hst; rw /mvp_kk_stepb; cbn [fst snd]; rw hn.
  move=> /andP [/mvp_kk_freshb_spec fkn /andP [/andP [/andP [/andP [hs2 clo] htbl] hck] /andP [/negbTE hr hk]]].
  have wfs' : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: pre ++ base) retro) := wfs. destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  have wT := mvp_kk_wf_kept_chk (hup := hup) cs univs retro (pre ++ base) kn md hr w fkn hud on hk.
  split; [exact wT|].
  have [hu' hd'] : wf (positivity_criterion := mvp_true_pc)
      (mk_global_env univs ((kn, InductiveDecl (mvp_kk_ren (mk (pre ++ base)).2 kn md)) :: (mk (pre ++ base)).1) retro)
    by move: wT; rw /decls /= (mvp_kk_step_kept cs _ _ kn md hr).
  depelim hd'. destruct o as [_ ud' hud' onI'].
  eexists.
  exact (mvp_kk_model_kept (pc := mvp_true_pc) (pst := mvp_kke_true_pst) (hup := hup) (hpxs := hpxs) cs univs retro (pre ++ base) kn md g
    hr hs2 w mvp_true_pc_accepts fkn Rg hud' onI' clo htbl hck).
Qed.

End KKEnv.

End NestedMvpMutualizeKKEnv.
