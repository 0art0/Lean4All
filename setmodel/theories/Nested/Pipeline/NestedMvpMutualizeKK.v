(* Distributed under the terms of the MIT license. *)
(** * Run 80 (V2, design K, layout KK): keep the replaced block above its target

    [mvp_mutualize_kk] is [mvp_mutualize_k] except at a replaced block [kn]:
    the compiled block is added under [tg := mvp_target_name d' kn] and the
    (renamed) source block is {e kept} on top of it, under its own name:

      K  : Σ′ = ... :: (tg, compile md') :: d'
      KK : Σ′ = ... :: (kn, md') :: (tg, compile md') :: d'

    Later blocks are still renamed by ρ (kn ↦ tg).  On the real environment
    Σ′ = [ρ typing; arity_relevant; convSpec0; tg; Σ1].

    Why.  With the replaced block present, every declaration of Σ′rest that is
    fixed by ρ is the source declaration over an {e extension} of its source
    prefix ([extends] compares lookups per name, and the targets are fresh
    names).  So OBL-C (constants) and the kept/replaced blocks fixed by ρ are
    obtained by plain environment weakening
    ([PCUICWeakeningEnvTyp.weakening_on_global_decl]); only a block that ρ
    actually renames (on the real environment: the newest one, [typing]) is
    re-checked ([mvp_k_keptb_stdp]).

    - [mvp_kk_step], [mvp_mutualize_kk], unfolding lemmas;
    - [mvp_kk_ext_cons_fresh], [mvp_kk_ext_cons_same]: the [extends] invariant;
    - [mvp_kk_wf_weaken]: one weakening step (constant or block);
    - [mvp_kk_wf_const], [mvp_kk_wf_kept_fixed], [mvp_kk_wf_repl]: the steps,
      carrying wf of Σ′ and [extends Σ Σ′]; [mvp_kk_wf_kept_chk]: the newest
      (renamed) block, re-checked, at [mvp_true_pc].

    Restriction (decidable, per step): a block taken by weakening must be fixed
    by the aliases ([mvp_rename_mib (mvp_rho ρ) md = md], e.g. through
    [mvp_k_block_fixed]).  Not read by any gate. *)
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWfUniverses
  PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpBodyCheck ModelNestedGenv
  NestedMvpConv NestedMvpConvD NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizePos
  NestedMvpMutualizeKLast NestedMvpMutualizeKCheck NestedMvpMutualizeKKept
  NestedMvpMutualizeKKeptP.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpMutualizeKLast.NestedMvpMutualizeKWf.
Set Default Goal Selector "!".

(** ** The translation KK *)

Section MutualizeKK.
Context {hxf : mvp_hxf} {ft : mvp_ftab}.

(** Only a block that uses a replaced name as a container is renamed onto
    the aliases; every other declaration, constants included, is kept
    verbatim (the replaced block stays in Σ′, so mentions of it stay valid). *)
Definition mvp_kk_ren (ρ : list (kername × kername)) (kn : kername) (md : mutual_inductive_body)
  : mutual_inductive_body :=
  if mvp_k_nestsb (map fst ρ) kn md then mvp_rename_mib (mvp_rho ρ) md else md.

Definition mvp_kk_step (d' : global_declarations) (ρ : list (kername × kername)) (cs : list kername)
  (kn : kername) (md : mutual_inductive_body) : global_declarations × list (kername × kername) :=
  let md' := mvp_kk_ren ρ kn md in
  if mvp_k_replb cs kn md then
    let tg := mvp_target_name d' kn in
    ((kn, InductiveDecl md') :: (tg, InductiveDecl (mvp_compile d' kn tg md')) :: d', (kn, tg) :: ρ)
  else ((kn, InductiveDecl md') :: d', ρ).

Fixpoint mvp_mutualize_kk (cs : list kername) (decls : global_declarations)
  : global_declarations × list (kername × kername) :=
  match decls with
  | [] => ([], [])
  | (kn, ConstantDecl cb) :: rest =>
    let r := mvp_mutualize_kk cs rest in ((kn, ConstantDecl cb) :: r.1, r.2)
  | (kn, InductiveDecl md) :: rest =>
    let r := mvp_mutualize_kk cs rest in mvp_kk_step r.1 r.2 cs kn md
  end.

Definition mvp_env_kk (decls : global_declarations) : global_declarations :=
  (mvp_mutualize_kk (mvp_k_conts decls) decls).1.

Lemma mvp_kk_step_repl cs d' ρ kn md :
  mvp_k_replb cs kn md ->
  mvp_kk_step d' ρ cs kn md =
  ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) ::
   (mvp_target_name d' kn,
    InductiveDecl (mvp_compile d' kn (mvp_target_name d' kn) (mvp_kk_ren ρ kn md))) :: d',
   (kn, mvp_target_name d' kn) :: ρ).
Proof. intros h. by rw /mvp_kk_step h. Qed.

Lemma mvp_kk_step_kept cs d' ρ kn md :
  mvp_k_replb cs kn md = false ->
  mvp_kk_step d' ρ cs kn md = ((kn, InductiveDecl (mvp_kk_ren ρ kn md)) :: d', ρ).
Proof. intros h. by rw /mvp_kk_step h. Qed.

(** The alias domain is the list of replaced names, as for K. *)
Lemma mvp_kk_dom cs decls : map fst (mvp_mutualize_kk cs decls).2 = mvp_k_repl cs decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [reflexivity|exact IH|].
  rw /mvp_kk_step. case: mvp_k_replb => /=; by rw IH.
Qed.

(** The replaced block itself is fixed by the aliases of its prefix when it
    mentions none of them (on the real environment ρ is empty there). *)
Lemma mvp_kk_norepl cs decls :
  mvp_k_repl cs decls = [] -> (mvp_mutualize_kk cs decls).2 = [] /\ (mvp_mutualize_kk cs decls).1 = decls.
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [easy|intros h; destruct (IH h) as [e1 e2]; by rw e1 e2|].
  case hr: mvp_k_replb => //= h. destruct (IH h) as [e1 e2].
  rw /mvp_kk_step /mvp_kk_ren hr e1 e2 mvp_rename_mib_nil. case: mvp_k_nestsb; by split.
Qed.

End MutualizeKK.

(** ** The [extends] invariant *)

Lemma mvp_kk_ext_cons_fresh univs retro d d' x :
  extends (mk_global_env univs d retro) (mk_global_env univs d' retro) ->
  extends (mk_global_env univs d retro) (mk_global_env univs (x :: d') retro).
Proof.
  move=> [hu hd hr]. split; [exact hu| |exact hr].
  intros c. destruct (hd c) as [ds e]. cbn in *. rw e.
  case: (c == x.1); [exists (x.2 :: ds); reflexivity|exists ds; reflexivity].
Qed.

Lemma mvp_kk_ext_cons_same univs retro d d' kn dc :
  fresh_global kn d' ->
  extends (mk_global_env univs d retro) (mk_global_env univs d' retro) ->
  extends (mk_global_env univs ((kn, dc) :: d) retro) (mk_global_env univs ((kn, dc) :: d') retro).
Proof.
  move=> f [hu hd hr]. split; [exact hu| |exact hr].
  have hnil : lookup_globals d' kn = [].
  { apply lookup_globals_nil. exact (proj1 (mvp_fresh_global_In _ _) f). }
  intros c. destruct (hd c) as [ds e]. cbn in *.
  destruct (c == kn) eqn:hc.
  - have -> : c = kn by apply (eqb_eq c kn); exact hc.
    move: (hd kn) => [ds' e']. cbn in e'. rw hnil in e'.
    destruct ds'; [|discriminate]. cbn in e'. rw hnil -e'. by exists [].
  - exists ds. exact e.
Qed.

Lemma mvp_kk_ext_refl univs retro d :
  extends (mk_global_env univs d retro) (mk_global_env univs d retro).
Proof. apply extends_refl. Qed.

(** ** The wf steps *)

Section WfKK.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags}.
#[local] Instance mvp_kk_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.

(** One step by weakening: a declaration of the source, checked over its
    source prefix [ds], is added on top of any well-formed extension [d0]. *)
Lemma mvp_kk_wf_weaken univs retro ds d0 kn dc :
  let Σs := mk_global_env univs ds retro in
  let Σ0 := mk_global_env univs d0 retro in
  wf (positivity_criterion := pcuic_positivity_criterion) Σs ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> extends Σs Σ0 ->
  fresh_global kn d0 -> on_udecl univs (universes_decl_of_decl dc) ->
  on_global_decl (pc := pcuic_positivity_criterion) (lift_typing typing) (Σs, universes_decl_of_decl dc) kn dc ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, dc) :: d0) retro).
Proof.
  intros Σs Σ0 wfs wf0 ext f hud on.
  pose proof (@PCUICWeakeningEnvTyp.weakening_on_global_decl pcuic_positivity_criterion mvp_kk_pst _ _ (lift_typing typing) Σs Σ0 _ kn dc
    (PCUICWeakeningEnvTyp.weaken_env_prop_typing (gcc := structural_guard_checker_correct))
    (PCUICWeakeningEnvTyp.weaken_arities_prop_typing (gcc := structural_guard_checker_correct)) wfs wf0 ext on) as on'.
  destruct wf0 as [hu hd]. split; [exact hu|]. constructor; [exact hd|].
  constructor; [exact f|exact hud|exact on'].
Qed.

(** The step of a whole source declaration by weakening, carrying the
    invariant [extends Σ Σ′]. *)
Lemma mvp_kk_wf_weaken_ext univs retro ds d0 kn dc :
  let Σs := mk_global_env univs ds retro in
  let Σ0 := mk_global_env univs d0 retro in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, dc) :: ds) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 -> extends Σs Σ0 ->
  fresh_global kn d0 ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, dc) :: d0) retro) ×
  extends (mk_global_env univs ((kn, dc) :: ds) retro) (mk_global_env univs ((kn, dc) :: d0) retro).
Proof.
  intros Σs Σ0 wfs wf0 ext f.
  destruct wfs as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  split.
  - exact (mvp_kk_wf_weaken univs retro ds d0 kn dc (hu, hd) wf0 ext f hud on).
  - exact (mvp_kk_ext_cons_same univs retro ds d0 kn dc f ext).
Qed.

(** The decidable condition of the layout (replacing R_K and O-POS of K):
    below the newest declaration no block uses a replaced name as a
    container.  Constants and blocks mentioning replaced names otherwise
    are unconstrained, since the replaced blocks stay in Σ′. *)
Definition mvp_kk_plainb (R : list kername) (d : kername × global_decl) : bool :=
  match d.2 with InductiveDecl md => negb (mvp_k_nestsb R d.1 md) | ConstantDecl _ => true end.

Definition mvp_kk_lastb (cs : list kername) (decls : global_declarations) : bool :=
  forallb (mvp_kk_plainb (mvp_k_repl cs decls)) (tl decls).

Lemma mvp_kk_nestsb_mono R R' kn md : (forall k, In k R -> In k R') ->
  mvp_k_nestsb R' kn md = false -> mvp_k_nestsb R kn md = false.
Proof.
  intros sub h. apply (proj2 (mvp_k_nestsb_spec R kn md)). intros c hc hR.
  exact (proj1 (mvp_k_nestsb_spec R' kn md) h c hc (sub c hR)).
Qed.

(** The condition gives the [nestsb] premise of every step below the top. *)
Lemma mvp_kk_plain_of_lastb cs d d1 kn md rest :
  mvp_kk_lastb cs (d :: d1 ++ (kn, InductiveDecl md) :: rest) ->
  mvp_k_nestsb (map fst (mvp_mutualize_kk cs rest).2) kn md = false.
Proof.
  rw /mvp_kk_lastb /= => /forallb_forall h.
  have hin : In (kn, InductiveDecl md) (d1 ++ (kn, InductiveDecl md) :: rest) by apply in_or_app; right; left.
  have := h _ hin. rw /mvp_kk_plainb /=. case hn: mvp_k_nestsb => //= _.
  refine (mvp_kk_nestsb_mono _ _ kn md _ hn). intros k. rw mvp_kk_dom => hk.
  apply (mvp_k_repl_app cs (d :: d1) ((kn, InductiveDecl md) :: rest)).
  exact (mvp_k_repl_app cs [(kn, InductiveDecl md)] rest k hk).
Qed.

Context (cs : list kername).
Local Abbreviation mk := (mvp_mutualize_kk cs).

(** OBL-C discharged: a constant is the source constant over an extension. *)
Theorem mvp_kk_wf_const univs retro rest kn cb :
  let d' := (mk rest).1 in
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  extends (mk_global_env univs rest retro) (mk_global_env univs d' retro) ->
  fresh_global kn d' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk ((kn, ConstantDecl cb) :: rest)).1 retro) ×
  extends (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
    (mk_global_env univs (mk ((kn, ConstantDecl cb) :: rest)).1 retro).
Proof. intros d' wfs wf0 ext f. exact (mvp_kk_wf_weaken_ext univs retro rest d' kn _ wfs wf0 ext f). Qed.

(** A kept block fixed by the aliases: weakening. *)
Theorem mvp_kk_wf_kept_fixed univs retro rest kn md :
  let d' := (mk rest).1 in
  mvp_k_replb cs kn md = false -> mvp_k_nestsb (map fst (mk rest).2) kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs d' retro) ->
  extends (mk_global_env univs rest retro) (mk_global_env univs d' retro) ->
  fresh_global kn d' ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  extends (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' hr hfix wfs wf0 ext f.
  rw /= (mvp_kk_step_kept cs _ _ kn md hr) /mvp_kk_ren hfix.
  exact (mvp_kk_wf_weaken_ext univs retro rest d' kn _ wfs wf0 ext f).
Qed.

(** A replaced block fixed by the aliases: the target [tg] is added by the
    compile step (its [on_inductive] premise over Σ′rest is the source one,
    weakened), then the source block on top of it by weakening. *)
Theorem mvp_kk_wf_repl univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let tg := mvp_target_name d' kn in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md -> mvp_k_nestsb (map fst (mk rest).2) kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  extends (mk_global_env univs rest retro) Σ0 ->
  fresh_global kn d' ->
  mvp_source_okb md -> mvp_block_okb md -> forallb is_assumption md.(ind_params) ->
  mvp_indexed_capb d' kn tg md ->
  mvp_fields_okb d' kn tg md -> mvp_copies_validb d' kn tg md ->
  mvp_order_capb d' kn tg md -> mvp_copy_sorts_okb d' kn tg md -> mvp_copy_capb d' kn tg md ->
  mvp_deps_capb d' kn tg md -> mvp_s2_keys_okb d' kn tg md = true ->
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs ((tg, InductiveDecl (mvp_compile d' kn tg md)) :: d') retro) ×
  wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  extends (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg
     (mvp_compile d' kn tg md) ×
   (supported_decl tg (mvp_compile d' kn tg md) /\ plain_decl tg (mvp_compile d' kn tg md)) ×
   (forall sel, iblock_shape (mvp_compile d' kn tg md) sel)).
Proof.
  intros d' tg Σ0 hr hfix wfs wf0 ext fkn hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have ftg : fresh_global tg d' := mvp_target_name_fresh d' kn.
  have ne : kn <> tg by (intros e; exact (mvp_target_name_neq d' kn (eq_sym e))).
  have wfs' := wfs. destruct wfs' as [hu hd]. depelim hd. destruct o as [_ ud hud on].
  have onI : on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md.
  { exact (@PCUICWeakeningEnvTyp.weakening_on_global_decl pcuic_positivity_criterion mvp_kk_pst _ _ (lift_typing typing)
      _ Σ0 _ kn (InductiveDecl md)
      (PCUICWeakeningEnvTyp.weaken_env_prop_typing (gcc := structural_guard_checker_correct))
      (PCUICWeakeningEnvTyp.weaken_arities_prop_typing (gcc := structural_guard_checker_correct))
      ((hu, hd) : wf (positivity_criterion := pcuic_positivity_criterion) (mk_global_env univs rest retro)) wf0 ext on). }
  have [wtg [onT shp]] := mvp_compiled_target_environment_gen (gcc := structural_guard_checker_correct)
    (pst := mvp_kk_pst) (wd := true)
    univs retro d' kn tg md wf0 (fun _ _ _ h => h) hud fkn ftg ne onI hsrc hblk hpa hidx hfo hcv hord hsorts hcopy hdeps hs2.
  have ext' : extends (mk_global_env univs rest retro)
      (mk_global_env univs ((tg, InductiveDecl (mvp_compile d' kn tg md)) :: d') retro)
    := mvp_kk_ext_cons_fresh univs retro rest d' (tg, InductiveDecl (mvp_compile d' kn tg md)) ext.
  have fkn' : fresh_global kn ((tg, InductiveDecl (mvp_compile d' kn tg md)) :: d').
  { constructor; [cbn; intros e; exact (ne (eq_sym e))|exact fkn]. }
  have [w2 e2] := mvp_kk_wf_weaken_ext univs retro rest _ kn (InductiveDecl md) wfs wtg (ext' hxf ft) fkn'.
  rw /= (mvp_kk_step_repl cs _ _ kn md hr) /mvp_kk_ren hfix.
  split; [exact wtg|]. split; [exact w2|]. split; [exact e2|]. exact (onT, shp).
Qed.

(** The newest block, renamed by the aliases: re-checked over Σ′rest by the
    extended checker ([mvp_k_keptb_stdp]); the result at [mvp_true_pc]. *)
Theorem mvp_kk_wf_kept_chk univs retro rest kn md {hup : mvp_up_sound univs.2} :
  let d' := (mk rest).1 in
  let md' := mvp_kk_ren (mk rest).2 kn md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
    (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_k_keptb_stdp Σ0 kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr wfr f hud onS hk.
  rw /= (mvp_kk_step_kept cs _ _ kn md hr) /=.
  change (mvp_kk_ren (mk rest).2 kn md) with md'.
  have [ρ' e] : ∑ ρ', md' = mvp_rename_mib (mvp_rho ρ') md.
  { rw /md' /mvp_kk_ren. case: mvp_k_nestsb; [by exists (mk rest).2|exists []; by rw mvp_rename_mib_nil]. }
  clearbody md'. subst md'.
  have hupΣ : mvp_up_sound (global_constraints Σ0) := hup.
  have hlka := mvp_ext_lookup_spec (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn (mvp_rename_mib (mvp_rho ρ') md).
  have wfa := @mvp_k_wfa _ _ structural_guard_checker_correct _ Σ0 kn (mvp_rename_mib (mvp_rho ρ') md) wfr _ _ (fun _ => eq_refl) hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) hk f hud.
  have hs : forall i b, nth_error (mvp_rename_mib (mvp_rho ρ') md).(ind_bodies) i = Some b -> mvp_k_sorts_ok Σ0 (mvp_rename_mib (mvp_rho ρ') md) b
    := fun i b hi => mvp_k_sorts_ok_of_source (mk_global_env univs rest retro, md.(ind_universes)) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn md _ eq_refl onS i b hi
         (mvp_k_keptb_nsp (cf := cf) _ _ _ _ _ _ _ _ _ hk hi).
  have onI := @mvp_k_on_inductive _ _ structural_guard_checker_correct _ Σ0 kn (mvp_rename_mib (mvp_rho ρ') md) wfr _ _ (fun _ => eq_refl) hlka hupΣ _ _
    (mvp_k_cvp_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) (fun _ h => h) wfa
    (mvp_k_cvp_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (arities_env (Σ0, (mvp_rename_mib (mvp_rho ρ') md).(ind_universes)) kn (mvp_rename_mib (mvp_rho ρ') md)) wfa _ hlka (hup := hupΣ) _) hk hs.
  have [hu hd] : wf (positivity_criterion := mvp_true_pc) Σ0
    := wf_production_transfer mvp_true_pc_accepts _ wfr.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onI].
Qed.

End WfKK.
