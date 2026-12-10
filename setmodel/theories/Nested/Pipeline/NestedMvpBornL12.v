(* Distributed under the terms of the MIT license. *)
(** * Run 122 (T1): the born acceptance where a β-field may follow a born field

    The acceptance [mvp_born_okb_gul13] (NestedMvpBornL11.v) refuses a
    container constructor with a β-field after its first born field, by
    the first conjunct of the born lead check and by the β-field test of
    the key and entry checks, which reads the field domains without the
    born fields.  Run 121 proved the constructor typing without that
    restriction ([born_ctor_typed_gb_mtb], NestedMvpBornCtorB.v); run 122
    its table forms (NestedMvpBornMtB.v).  This file gives the matching
    acceptance:

    - [mvp_container_capb_atl_lb], [mvp_container_capb_lb_l],
      [mvp_copy_capb_lb_l]: the entry check of NestedMvpBornLx.v whose
      β part is the born-aware key check [mvp_beta_key_okb_gb]
      (NestedMvpBornFields.v) at the born view of the n3 walk
      ([mvp_born_fb_n3], NestedMvpBornChecksN3.v);
    - [mvp_born_keyb_mtgb]: the key check [mvp_born_keyb_mtg]
      (NestedMvpBornLp.v) with the same replacement;
    - [mvp_born_okb_gulb]: the acceptance [mvp_born_okb_gulx] with these
      and with the lead conjunct [mvp_born_ctorsb_n3x2]
      (NestedMvpBornLeadGx2.v), which omits "no β-field after the first
      born field"; its inversion [mvp_born_okb_gulb_inv];
    - at the run 121 oracles: [mvp_born_okb_gul14b] (β alternatives read
      in the born block), [mvp_born_okb_gul14s] (in the block of the
      share), and [mvp_born_okb_gul14]: the run 121 acceptance
      [mvp_born_okb_gul13] first, the new ones only when it fails
      (additive and lazy); [mvp_born_okb_gul14_of_gul13],
      [mvp_born_okb_gul14_inv];
    - the consumers at the run 121 oracles: [born_ctor_idx_any_lv12_mtb],
      [born_ctor_typed_lv12_mtb], [born_ctor_any_typed_lv12_mtb].

    The two families are not mixed: a table accepted by
    [mvp_born_okb_gul13] is read by the consumers of NestedMvpBornL11.v,
    a table accepted by a new arm by those of this file.

    Nothing here is wired into the gate.  No new hypothesis, no fuel. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICClosed PCUICTyping
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet.
From MetaRocq.SetModel Require Import SupportedNestedSpec
  NestedMutualDeclarations NestedMutualSyntax NestedMutualChecking
  NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpShare NestedMvpBorn NestedMvpBornChecks NestedMvpConv
  NestedMvpBornIxC NestedMvpBornIxW NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareChecks NestedMvpBornChecksN3
  NestedMvpBornLevels NestedMvpBornIxAll NestedMvpBetaChain NestedMvpBornSortEq NestedMvpBornUp
  NestedMvpArgsMt NestedMvpArgUp NestedMvpArgSOpen NestedMvpArgSOpenZ NestedMvpBornN5
  NestedMvpRechainD NestedMvpRechainTyping NestedMvpArgSOpenZ11 NestedMvpSrcArity NestedMvpArgSOpenZ12
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP NestedMvpBornLp NestedMvpConvRup2 NestedMvpBornL10 NestedMvpBetaMt NestedMvpBornMt NestedMvpConvD10 NestedMvpBornL11
  NestedMvpBornFields NestedMvpBornMtB NestedMvpBornLeadGx2.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornMtB.NestedMvpBornCtorB.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require Import NestedMvpLateG.
Import MetaRocq.SetModel.Nested.NestedMvpLateG.NestedMvpS2L.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
From MetaRocq.SetModel Require Import NestedMutualChecking NestedStagedTyping NestedInductiveRenaming NestedMvpTyping
  NestedMvpNorm NestedMvpNormPass NestedMvpNctConv NestedMvpXOracle.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section LB.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).
Context (icv : context -> Sort.t -> term -> term -> bool).
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).
(* Run 122 (T2, class c6): the open-argument oracle of the β-field test, a
   function of the universe option of the key (NestedMvpBetaX.v); the
   gate's oracle is [mvp_xoko Σ]. *)
Context (xof : option LevelSet.t -> list term -> term -> term -> bool).

(** The born-aware β part of the entry and key checks: the born view of a
    constructor is the one of the n3 walk. *)
Definition mvp_beta_key_okb_n3b (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  mvp_beta_key_okb_gbx ue Σ target md (xof ue) lic lsc (mvp_born_fb_n3 sb Σ target md T k.1.1 cmd k caps)
    (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd.

Definition mvp_container_capb_atl_lb (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if acb ue mt caps k cmd then
  if mvp_rec_ctors_okb_n3 sb Σ target md T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_xb Σ lic k.1.1 cmd then
  if mvp_copy_indices_xb Σ icv ue k cmd then mvp_beta_key_okb_n3b T ue k cmd mt caps
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_lb_inv T ue k cmd mt caps : mvp_container_capb_atl_lb T ue k cmd mt caps ->
  [/\ closedu_instance 0 k.1.2, acb ue mt caps k cmd, mvp_rec_ctors_okb_n3 sb Σ target md T k caps cmd &
      mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)] /\
  [/\ mvp_lead_xb Σ lic k.1.1 cmd, mvp_copy_indices_xb Σ icv ue k cmd & mvp_beta_key_okb_n3b T ue k cmd mt caps].
Proof.
  rw /mvp_container_capb_atl_lb.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_xb => //. by case: mvp_copy_indices_xb.
Qed.

Definition mvp_container_capb_lb_l (L : LevelSet.t) (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_lb T None k cmd mt caps then true
  else mvp_container_capb_atl_lb T (Some L) k cmd mt caps.

Lemma mvp_container_capb_lb_l_ue L T k cmd mt caps : mvp_container_capb_lb_l L T k cmd mt caps ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_lb T ue k cmd mt caps }.
Proof.
  rw /mvp_container_capb_lb_l.
  destruct (mvp_container_capb_atl_lb T None k cmd mt caps) eqn:e.
  - intros _. exists None. split; [now left|exact e].
  - intros h. exists (Some L). split; [now right|exact h].
Qed.

Definition mvp_copy_capb_lb_l (L : LevelSet.t) (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lb_l L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Lemma mvp_copy_capb_lb_l_entry L b e cmd : mvp_copy_capb_lb_l L b -> In e b.(bsh_T) -> mvp_container Σ e.1 = Some cmd ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_lb b.(bsh_T) ue e.1 cmd b.(bsh_mt) e.2 }.
Proof.
  rw /mvp_copy_capb_lb_l => /andP [/andP [/forallb_forall h _] _] he hc.
  move: (h e he). rw hc. exact (mvp_container_capb_lb_l_ue _ _ _ _ _ _).
Qed.

(** The key check of NestedMvpBornLp.v with the born-aware β part, the β
    alternatives read in a block [mtc]. *)
(** Run 151: the per-key lifted-reference check [s2] is a parameter
    ([mvp_born_keyb_mtgb_s]); the run 66 check is the instance at the
    strict check [mvp_s2_key_okb], the born route of the final acceptance
    reads it at the late sort check [lsc] ([mvp_s2_key_okb_l],
    NestedMvpS2L.v; [mvp_born_keyb_bgb_p]). *)
Definition mvp_born_keyb_mtgb_s (s2 : mvp_key -> mutual_inductive_body -> bool)
  (mtc : mutual_inductive_body) (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_order_gb lsc ue Σ target k.1.1 k cmd then
      if s2 k cmd then mvp_beta_key_okb_n3b b.(bsh_T) ue k cmd mtc caps
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

Definition mvp_born_keyb_mtgb (mtc : mutual_inductive_body) (b : mvp_bshared) : bool :=
  mvp_born_keyb_mtgb_s (mvp_s2_key_okb Σ target mvp_ssw) mtc b.

Lemma mvp_born_keyb_mtgb_s_mono (s1 s2 : mvp_key -> mutual_inductive_body -> bool)
  (h : forall k cmd, s1 k cmd -> s2 k cmd) mtc b :
  mvp_born_keyb_mtgb_s s1 mtc b -> mvp_born_keyb_mtgb_s s2 mtc b.
Proof.
  rw /mvp_born_keyb_mtgb_s. move/forallb_forall => hb. apply/forallb_forall => k hk.
  move: (hb k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  destruct mvp_icontainer_nu; [|done]. destruct (_ =? _); [|done]. destruct mvp_order_gb; [|done].
  destruct (s1 k cmd) eqn:e1; [by rw (h _ _ e1)|done].
Qed.

Lemma mvp_born_keyb_mtgb_s_in s2 mtc b k cmd : mvp_born_keyb_mtgb_s s2 mtc b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  let caps := mvp_bcaps b.(bsh_T) k in
  let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
  [/\ icontainer_nu_spec cmd, cmd.(ind_npars) = #|k.2|, mvp_order_gb lsc ue Σ target k.1.1 k cmd = true, s2 k cmd &
      mvp_beta_key_okb_n3b b.(bsh_T) ue k cmd mtc caps = true].
Proof.
  unfold mvp_born_keyb_mtgb_s. move/forallb_forall => h hin hc. move: (h k hin). rw hc. cbv zeta.
  destruct (mvp_icontainer_nu cmd) eqn:e1; [|done]. destruct (Nat.eqb_spec cmd.(ind_npars) #|k.2|) as [e2|]; [|done].
  destruct (mvp_order_gb lsc _ Σ target k.1.1 k cmd); [|done]. destruct (s2 k cmd); [|done].
  intros hb. split; [exact (proj1 (mvp_icontainer_nu_spec cmd) e1)|exact e2|reflexivity|reflexivity|exact hb].
Qed.

Lemma mvp_born_keyb_mtgb_in mtc b k cmd : mvp_born_keyb_mtgb mtc b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  let caps := mvp_bcaps b.(bsh_T) k in
  let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
  [/\ icontainer_nu_spec cmd, cmd.(ind_npars) = #|k.2|, mvp_order_gb lsc ue Σ target k.1.1 k cmd = true, mvp_s2_key_okb Σ target mvp_ssw k cmd &
      mvp_beta_key_okb_n3b b.(bsh_T) ue k cmd mtc caps = true].
Proof. exact (mvp_born_keyb_mtgb_s_in _ mtc b k cmd). Qed.

Definition mvp_born_keyb_shgb (b : mvp_bshared) : bool := mvp_born_keyb_mtgb b.(bsh_sh).(msh_mt) b.
Definition mvp_born_keyb_bgb (b : mvp_bshared) : bool := mvp_born_keyb_mtgb b.(bsh_mt) b.
Definition mvp_born_keyb_bgb_p (b : mvp_bshared) : bool :=
  mvp_born_keyb_mtgb_s (mvp_s2_key_okb_l lsc target mvp_ssw) b.(bsh_mt) b.

Lemma mvp_born_keyb_bgb_p_of (hle : mvp_lsc_le Σ lsc) b : mvp_born_keyb_bgb b -> mvp_born_keyb_bgb_p b.
Proof.
  exact (mvp_born_keyb_mtgb_s_mono (mvp_s2_key_okb Σ target mvp_ssw) (mvp_s2_key_okb_l lsc target mvp_ssw)
    (fun k cmd => mvp_s2_key_okb_l_of lsc target Σ hle mvp_ssw k cmd) b.(bsh_mt) b).
Qed.

(** The acceptance [mvp_born_okb_gulx] (NestedMvpBornLx.v) with the lead
    conjunct [mvp_born_ctorsb_n3x2] and the born-aware entry check; the
    key conjunct is a parameter. *)
Definition mvp_born_okb_gulb (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) lk oki cv (b : mvp_bshared) : bool :=
  let L := Lf b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3x2 sb lic lsc Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if kb b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_lb_l L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

(** The conjuncts of the acceptance. *)
Lemma mvp_born_okb_gulb_inv kb Lf lk oki cv b : mvp_born_okb_gulb kb Lf lk oki cv b ->
  [/\ mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T),
      mvp_born_allb_n3u sb Σ target md lk oki cv (Some (Lf b.(bsh_T))) b,
      mvp_born_ctorsb_n3x2 sb lic lsc Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T),
      mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) &
      kb b] /\
  [/\ mvp_copies_validb_bsh Σ kn target md b, mvp_copy_capb_lb_l (Lf b.(bsh_T)) b &
      mvp_origs_validb_bsh kn target md b].
Proof.
  rw /mvp_born_okb_gulb. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3x2 => //.
  case: mvp_born_consb_t => //. case: (kb b) => //. case: mvp_copies_validb_bsh => //.
  by case: mvp_copy_capb_lb_l.
Qed.

Lemma mvp_born_okb_gulb_copy kb Lf lk oki cv b :
  mvp_born_okb_gulb kb Lf lk oki cv b -> mvp_copy_capb_lb_l (Lf b.(bsh_T)) b.
Proof. by move/mvp_born_okb_gulb_inv => [_ [_ h _]]. Qed.

End LB.

Section Acc12.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Local Abbreviation lic10 := (mvp_lic_p (mvp_copy_cvy10 Σ) Σ).
Local Abbreviation lsc10 := (mvp_lsc_p (mvp_copy_cvy10 Σ) Σ).

(** The born-aware acceptance at the run 121 oracles, for a key check
    [kb]. *)
Definition mvp_born_okb_gul14k (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulb sb Σ kn target md acb (mvp_copy_dv10 Σ) lic10 lsc10 (mvp_xoko Σ) kb Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy10 Σ) b.

Definition mvp_born_okb_gul14b : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul14k (mvp_born_keyb_bgb sb Σ target md lic10 lsc10 (mvp_xoko Σ)).

Definition mvp_born_okb_gul14s : (mvp_btab -> LevelSet.t) -> mvp_bshared -> bool :=
  mvp_born_okb_gul14k (mvp_born_keyb_shgb sb Σ target md lic10 lsc10 (mvp_xoko Σ)).

(** Additive and lazy: the run 121 acceptance first, the born-aware ones
    only when it fails (the key check at the born block first). *)
Definition mvp_born_okb_gul14 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  if mvp_born_okb_gul13 sb Σ kn target md acb Lf b then true else
  if mvp_born_okb_gul14b Lf b then true else mvp_born_okb_gul14s Lf b.

Lemma mvp_born_okb_gul14_of_gul13 Lf b : mvp_born_okb_gul13 sb Σ kn target md acb Lf b -> mvp_born_okb_gul14 Lf b.
Proof. rw /mvp_born_okb_gul14. by move=> ->. Qed.

Lemma mvp_born_okb_gul14_of_gul14b Lf b : mvp_born_okb_gul14b Lf b -> mvp_born_okb_gul14 Lf b.
Proof. rw /mvp_born_okb_gul14. move=> ->. by destruct mvp_born_okb_gul13. Qed.

Lemma mvp_born_okb_gul14_of_gul14s Lf b : mvp_born_okb_gul14s Lf b -> mvp_born_okb_gul14 Lf b.
Proof. rw /mvp_born_okb_gul14. move=> ->. destruct mvp_born_okb_gul13; [done|]. by destruct mvp_born_okb_gul14b. Qed.

(** An accepted table is accepted by the run 121 acceptance, or passes
    every conjunct of the born-aware acceptance with the key check at one
    of the two blocks. *)
Lemma mvp_born_okb_gul14_inv Lf b : mvp_born_okb_gul14 Lf b ->
  (mvp_born_okb_gul13 sb Σ kn target md acb Lf b = true) +
  {kb : mvp_bshared -> bool &
    (mvp_born_okb_gul14k kb Lf b = true) ×
    ((kb = mvp_born_keyb_bgb sb Σ target md lic10 lsc10 (mvp_xoko Σ)) + (kb = mvp_born_keyb_shgb sb Σ target md lic10 lsc10 (mvp_xoko Σ)))}.
Proof.
  rw /mvp_born_okb_gul14.
  destruct (mvp_born_okb_gul13 sb Σ kn target md acb Lf b) eqn:e13; [intros _; left; reflexivity|].
  destruct (mvp_born_okb_gul14b Lf b) eqn:e14 => h; right.
  - eexists. split; [exact e14|]. left. reflexivity.
  - eexists. split; [exact h|]. right. reflexivity.
Qed.
End Acc12.

(** ** The consumers at the run 121 oracles *)
Section Consumers12.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv12_mtb kn target md ik keys T :=
  born_ctor_idx_any_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.

Definition born_ctor_typed_lv12_mtb kn target md ik keys T :=
  born_ctor_typed_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.

Definition born_ctor_any_typed_lv12_mtb kn target md ik keys T :=
  born_ctor_any_typed_mtb (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv10 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv10 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy10 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy10 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy10 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
End Consumers12.
