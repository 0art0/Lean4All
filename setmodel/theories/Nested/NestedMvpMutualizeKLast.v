(* Distributed under the terms of the MIT license. *)
(** * Run 77 (V2, design K): the O-POS restriction and the permissive wf steps

    O-POS.  Production positivity ([npa_nested]) only accepts a nested
    occurrence through a single-body container.  The block replacing a
    container is mutual (the container and its copies), so a {e kept} block
    nesting through a {e replaced} container does not satisfy
    [on_inductive (pc := pcuic_positivity_criterion)] over Σ′.  Its own
    step can use the permissive criterion [mvp_true_pc] (the τ step accepts
    any [pc] with [accepts_production_positivity pc]), but every later step
    asks for [wf (pcuic_positivity_criterion)] of its prefix.  Restriction
    (i), decided in run 77: such a block must be the newest declaration of
    the environment.

    - [mvp_k_nestsb R kn md]: [md] nests through a name of [R];
    - [mvp_k_posb cs R d]: [d] is not a kept block nesting through [R];
    - [mvp_k_lastb cs decls]: every declaration but the newest is [mvp_k_posb]
      for [R := mvp_k_repl cs decls].  Linear, structural, no fuel;
    - [mvp_k_okb cs decls := mvp_k_condb cs decls && mvp_k_lastb cs decls], the
      full condition of design K (R_K and O-POS);
    - [mvp_k_lastb_spec], [mvp_k_lastb_tail], [mvp_k_lastb_prefix]: the older
      declarations, and the older prefixes, are free of such blocks.

    The permissive wf steps (OBL-B at [mvp_true_pc]):
    - [mvp_k_wf_kept_tp]: a kept block over Σ′rest, its [on_inductive] at
      [mvp_true_pc]; the result is [wf] at [mvp_true_pc];
    - [mvp_k_wf_repl_tp]: [mvp_k_wf_repl] at [pc := mvp_true_pc].

    Only the new V2 path is restricted; not read by any gate. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMvpCompile NestedMvpTarget
  NestedMvpInfer NestedSupportedTarget ModelNestedBlockRealization NestedMvpBodyCheck ModelNestedGenv
  NestedMvpMutualize NestedMvpMutualizeK NestedMvpMutualizeKWf NestedMvpMutualizePos.
Set Default Goal Selector "!".

(** ** O-POS, restriction (i) *)

Definition mvp_k_nestsb (R : list kername) (kn : kername) (md : mutual_inductive_body) : bool :=
  existsb (fun c => existsb (eqb c) R) (mvp_k_nest_mib kn md).

Definition mvp_k_posb (cs R : list kername) (d : kername × global_decl) : bool :=
  match d.2 with
  | InductiveDecl md => mvp_k_replb cs d.1 md || negb (mvp_k_nestsb R d.1 md)
  | ConstantDecl _ => true
  end.

Definition mvp_k_lastb (cs : list kername) (decls : global_declarations) : bool :=
  forallb (mvp_k_posb cs (mvp_k_repl cs decls)) (tl decls).

Definition mvp_k_okb (cs : list kername) (decls : global_declarations) : bool :=
  mvp_k_condb cs decls && mvp_k_lastb cs decls.

Lemma mvp_k_nestsb_spec R kn md :
  mvp_k_nestsb R kn md = false <-> (forall c, In c (mvp_k_nest_mib kn md) -> ~ In c R).
Proof.
  rw /mvp_k_nestsb. split.
  - intros h c hc hR. move: h => /negP; apply. apply/existsb_exists. exists c. split; [exact hc|].
    apply/existsb_exists. exists c. split; [exact hR|]. apply eqb_refl.
  - intros h. apply/negP => /existsb_exists [c [hc /existsb_exists [c' [hR e]]]].
    rw -(eqb_eq _ _ e) in hR. exact (h c hc hR).
Qed.

(** Every declaration older than the newest one is not a kept block nesting
    through a replaced container. *)
Lemma mvp_k_lastb_spec cs decls : mvp_k_lastb cs decls ->
  forall kn md, In (kn, InductiveDecl md) (tl decls) -> mvp_k_replb cs kn md = false ->
  forall c, In c (mvp_k_nest_mib kn md) -> ~ In c (mvp_k_repl cs decls).
Proof.
  rw /mvp_k_lastb => /forallb_forall h kn md hin hr.
  apply/mvp_k_nestsb_spec. move: (h _ hin). rw /mvp_k_posb /= hr /=.
  by case: mvp_k_nestsb.
Qed.

Lemma mvp_k_lastb_tail cs d decls : mvp_k_lastb cs (d :: decls) ->
  forall kn md, In (kn, InductiveDecl md) decls -> mvp_k_replb cs kn md = false ->
  mvp_k_nestsb (mvp_k_repl cs (d :: decls)) kn md = false.
Proof.
  intros h kn md hin hr. apply/mvp_k_nestsb_spec. exact (mvp_k_lastb_spec cs _ h kn md hin hr).
Qed.

(** The restriction is inherited by the older prefixes: in a prefix, every
    declaration (the newest one included) is free of such blocks, for the
    replaced names of the whole environment. *)
Lemma mvp_k_lastb_prefix cs d decls : mvp_k_lastb cs (d :: decls) ->
  forallb (mvp_k_posb cs (mvp_k_repl cs (d :: decls))) decls.
Proof. by rw /mvp_k_lastb. Qed.

Lemma mvp_k_okb_spec cs decls : mvp_k_okb cs decls <-> mvp_k_condb cs decls /\ mvp_k_lastb cs decls.
Proof. rw /mvp_k_okb. split; [move=> /andP //|move=> [-> ->] //]. Qed.

(** ** The permissive wf steps *)

Section WfKTp.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (cs : list kername).
Local Abbreviation mk := (mvp_mutualize_k cs).

(** OBL-B at [mvp_true_pc]: a kept block over Σ′rest.  The prefix is taken
    at [pcuic_positivity_criterion], as the τ step asks for it. *)
Theorem mvp_k_wf_kept_tp univs retro rest kn md :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := mvp_true_pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr wfr f hud onI.
  have [hu hd] : wf (positivity_criterion := mvp_true_pc) Σ0
    := wf_production_transfer mvp_true_pc_accepts _ wfr.
  rw /= (mvp_k_step_kept cs _ _ kn md hr) /=.
  split; [exact hu|]. constructor; [exact hd|]. constructor; [exact f|exact hud|exact onI].
Qed.

(** The kept step at the strict criterion is the same step at [mvp_true_pc]. *)
Corollary mvp_k_wf_kept_tp_of univs retro rest kn md :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr wfr f hud onI.
  exact (mvp_k_wf_kept_tp univs retro rest kn md hr wfr f hud
    (mvp_on_inductive_true_pc _ _ _ _ onI)).
Qed.

Theorem mvp_k_wf_repl_tp univs retro rest kn md {hup : mvp_up_sound univs.2} {hpxs : mvp_px_sound hxf} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let tg := mvp_target_name d' kn in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  on_udecl univs md.(ind_universes) ->
  fresh_global kn d' ->
  on_inductive (pc := mvp_true_pc) (lift_typing typing) (Σ0, md.(ind_universes)) kn md' ->
  mvp_source_okb md' -> mvp_block_okb md' -> forallb is_assumption md'.(ind_params) ->
  mvp_indexed_capb d' kn tg md' ->
  mvp_fields_okb d' kn tg md' -> mvp_copies_validb d' kn tg md' ->
  mvp_order_capb d' kn tg md' -> mvp_copy_sorts_okb d' kn tg md' -> mvp_copy_capb d' kn tg md' ->
  mvp_deps_capb d' kn tg md' -> mvp_s2_keys_okb d' kn tg md' = true ->
  mvp_rho (mk ((kn, InductiveDecl md) :: rest)).2 kn = tg ×
  wf (positivity_criterion := pcuic_positivity_criterion)
    (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro) ×
  (on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing) (Σ0, md.(ind_universes)) tg
     (mvp_k_block cs rest kn md) ×
   (supported_decl tg (mvp_k_block cs rest kn md) /\ plain_decl tg (mvp_k_block cs rest kn md)) ×
   (forall sel, iblock_shape (mvp_k_block cs rest kn md) sel)).
Proof.
  intros d' md' tg Σ0 hr wfr hud fkn onI.
  exact (mvp_k_wf_repl (pc := mvp_true_pc) (pst := mvp_true_pc_stable) cs univs retro rest kn md hr wfr
    mvp_true_pc_accepts hud fkn onI).
Qed.

End WfKTp.
