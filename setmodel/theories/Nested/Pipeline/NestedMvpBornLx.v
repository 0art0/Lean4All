(** * Run 118 (D117-2): the per-entry acceptance, parametric in the lead oracle

    The per-entry cap [mvp_container_capb_atl_gx] (NestedMvpBornGx.v) tests
    the lead restriction of a container ([mvp_lead_yb], NestedMvpTarget.v)
    with the hard-coded conversion oracles [mvp_copy_cv Σ], then
    [mvp_copy_cvy Σ] (the δβ oracle [mvp_cv_d2]).  On the real block of
    [typing] some copies ([All_def_body_c], ..) are refused there and
    accepted with the certified oracle [mvp_copy_dv8]
    (NestedMvpArgSOpenZ14.v).

    Section Copy of NestedMvpCtorTyping.v and the sections of
    NestedMvpBornIdx / Ctor / Old now take the oracle of the lead check as
    an implicit parameter [cvl], with its soundness in every extension of
    the environment ([mvp_cvx_sound]) and the fact that it accepts whatever
    [mvp_copy_cvy] accepts ([mvp_cvy_le]); their former statements are the
    instances at [mvp_copy_cvy D], found by hints.

    This file restates the acceptance chain of NestedMvpBornGx.v with two
    more parameters, the lead oracle [lcv] and the key check [kb]:

    - [mvp_lead_xb lcv Σ C cmd] is the old test [mvp_lead_yb], or (lazy
      [if], evaluated only where the old one fails) the lead test with
      [lcv];
    - the β part of the entry test has one more lazy alternative, read
      only where the two old ones fail: [mvp_beta_key_okb_wylr lcv]
      (NestedMvpCtorTyping.v), the same field test with the β-lead test
      taken with [lcv] instead of [mvp_copy_cvy];
    - [mvp_container_capb_atl_lx], [mvp_container_capb_lx_l],
      [mvp_copy_capb_lx_l], [mvp_born_okb_gulx] are the definitions of
      NestedMvpBornGx.v with that test; in [mvp_born_okb_gulx] the key
      conjunct [mvp_born_keyb_n3] is a parameter [kb] (run 118, D117-3:
      a cheaper equivalent test is substituted for it,
      [mvp_born_okb_gulx_kb]).

    Old implies new for every [lcv]: [mvp_lead_xb_of_yb],
    [mvp_container_capb_atl_lx_of_gx], [mvp_copy_capb_lx_l_of_gx],
    [mvp_born_okb_gulx_of_guex].  Inversions:
    [mvp_lead_xb_inv] (the lead test holds with [lcv] when [lcv] is above
    [mvp_copy_cvy]), [mvp_container_capb_atl_lx_inv],
    [mvp_copy_capb_lx_l_entry], [mvp_born_okb_gulx_copy].

    The instance at the certified oracles is [mvp_born_okb_gul8]: index
    oracle [mvp_copy_dv8], lead oracle and born-field index oracle
    [mvp_copy_cvy8 Σ := mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv8 Σ)]
    (the born-field index test [mvp_born_ixcv_at_n3a] was already
    parametric in its oracle; its soundness [mvp_born_ixcvb_a_sound]
    takes any sound oracle, here [mvp_copy_cvy8_sound]).

    Consumers (Section SoundLx): for an entry of an accepted table,
    [copy_lead_gulx] gives the hypothesis [hlead] of the consumer theorems
    at [lcv]; [copy_subslet_tgt_gulx_n15], [copy_ix_facts_gulx],
    [copy_ix_wb_gulx] are the statements of NestedMvpBornGxS.v;
    [born_ctor_idx_any_lv8], [born_ctor_typed_lv8],
    [born_ctor_any_typed_lv8] are the typing theorems of the born copies at
    [cvx := mvp_copy_cv8], [cvl := mvp_copy_cvy8].

    Nothing here is wired into the gate.  No new typing rule, hypothesis or
    axiom. *)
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
  NestedMvpBornN12 NestedMvpArgSOpenZ13 NestedMvpBornN14 NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 NestedMvpBornGxS NestedMvpConvRup NestedMvpBornGx NestedMvpILead
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLeadGx.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section LX.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).
Context (icv : context -> Sort.t -> term -> term -> bool).
(* Run 119: the lead test at an abstract instance check [lic], the late
   fields at an abstract sort check [lsc] (NestedMvpLateG.v). *)
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).

Definition mvp_lead_xb (C : kername) (cmd : mutual_inductive_body) : bool :=
  if mvp_lead_yb mvp_yx Σ C cmd then true else mvp_copy_lead_gb lic C cmd.

Lemma mvp_lead_xb_of_yb C cmd : mvp_lead_yb mvp_yx Σ C cmd -> mvp_lead_xb C cmd.
Proof. rw /mvp_lead_xb. by move=> ->. Qed.

Lemma mvp_lead_xb_inv (hle : mvp_lic_le Σ lic) C cmd : mvp_lead_xb C cmd -> mvp_copy_lead_gb lic C cmd.
Proof.
  rw /mvp_lead_xb. destruct (mvp_lead_yb mvp_yx Σ C cmd) eqn:e.
  - intros _. exact (mvp_copy_lead_gb_mono _ _ hle C cmd (mvp_lead_yb_cvy mvp_yx Σ C cmd e)).
  - intros h. exact h.
Qed.

Definition mvp_container_capb_atl_lx (T : mvp_btab) (ue : option LevelSet.t) (k : mvp_key)
  (cmd : mutual_inductive_body) (mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if closedu_instance 0 k.1.2 then
  if acb ue mt caps k cmd then
  if mvp_rec_ctors_okb_n3 sb Σ target md T k caps cmd then
  if mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0) then
  if mvp_lead_xb k.1.1 cmd then
  if mvp_copy_indices_xb Σ icv ue k cmd then
    if mvp_beta_key_okb_y ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd then true
    else if (if mvp_bx then
      mvp_beta_key_okb_wyl ue Σ target md mvp_yx (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
    else false) then true
    else mvp_beta_key_okb_wylr_g lic lsc ue Σ target md (mvp_beta_alt_mt ue Σ target md mt caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
  else false else false else false else false else false else false.

Lemma mvp_container_capb_atl_lx_inv T ue k cmd mt caps : mvp_container_capb_atl_lx T ue k cmd mt caps ->
  closedu_instance 0 k.1.2 /\ acb ue mt caps k cmd /\ mvp_lead_xb k.1.1 cmd /\ mvp_copy_indices_xb Σ icv ue k cmd.
Proof.
  rw /mvp_container_capb_atl_lx.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_xb => //. by case: mvp_copy_indices_xb.
Qed.

Lemma mvp_container_capb_atl_lx_of_gx T ue k cmd mt caps :
  mvp_container_capb_atl_gx sb Σ target md acb icv T ue k cmd mt caps -> mvp_container_capb_atl_lx T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_gx /mvp_container_capb_atl_lx /mvp_lead_xb.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //. case: mvp_lead_yb => //. case: mvp_copy_indices_xb => //.
  case: mvp_beta_key_okb_y => //. case: mvp_bx => //. by move=> ->.
Qed.

Definition mvp_container_capb_lx_l (L : LevelSet.t) (T : mvp_btab) (k : mvp_key) (cmd mt : mutual_inductive_body) (caps : list nested_binder) : bool :=
  if mvp_container_capb_atl_lx T None k cmd mt caps then true
  else mvp_container_capb_atl_lx T (Some L) k cmd mt caps.

Lemma mvp_container_capb_lx_l_ue L T k cmd mt caps : mvp_container_capb_lx_l L T k cmd mt caps ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_lx T ue k cmd mt caps }.
Proof.
  rw /mvp_container_capb_lx_l.
  destruct (mvp_container_capb_atl_lx T None k cmd mt caps) eqn:e.
  - intros _. exists None. split; [now left|exact e].
  - intros h. exists (Some L). split; [now right|exact h].
Qed.

Lemma mvp_container_capb_lx_l_of_gx L T k cmd mt caps :
  mvp_container_capb_gx_l sb Σ target md acb icv L T k cmd mt caps -> mvp_container_capb_lx_l L T k cmd mt caps.
Proof.
  rw /mvp_container_capb_gx_l /mvp_container_capb_lx_l.
  destruct (mvp_container_capb_atl_gx sb Σ target md acb icv T None k cmd mt caps) eqn:e.
  - by rw (mvp_container_capb_atl_lx_of_gx _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_atl_lx_of_gx _ _ _ _ _ _ h). by case: mvp_container_capb_atl_lx.
Qed.

Definition mvp_copy_capb_lx_l (L : LevelSet.t) (b : mvp_bshared) : bool :=
  forallb (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_lx_l L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) b.(bsh_T) &&
  mvp_copies_recb_sh target md #|b.(bsh_sh).(msh_origs)| b.(bsh_cps) &&
  mvp_caps_closedb_k Σ kn target md b.(bsh_sh).(msh_ik).

Lemma mvp_copy_capb_lx_l_entry L b e cmd : mvp_copy_capb_lx_l L b -> In e b.(bsh_T) -> mvp_container Σ e.1 = Some cmd ->
  { ue : option LevelSet.t | (ue = None \/ ue = Some L) /\ mvp_container_capb_atl_lx b.(bsh_T) ue e.1 cmd b.(bsh_mt) e.2 }.
Proof.
  rw /mvp_copy_capb_lx_l => /andP [/andP [/forallb_forall h _] _] he hc.
  move: (h e he). rw hc. exact (mvp_container_capb_lx_l_ue _ _ _ _ _ _).
Qed.

Lemma mvp_copy_capb_lx_l_of_gx L b :
  mvp_copy_capb_gx_l sb Σ kn target md acb icv L b -> mvp_copy_capb_lx_l L b.
Proof.
  rw /mvp_copy_capb_gx_l /mvp_copy_capb_lx_l => /andP [/andP [/forallb_forall h h2] h3]. rw h2 h3 !andbT.
  apply/forallb_forall => e he. move: (h e he). destruct mvp_container; [|done].
  exact (mvp_container_capb_lx_l_of_gx _ _ _ _ _ _).
Qed.

(** The acceptance [mvp_born_okb_guex] (NestedMvpBornGx.v) with the
    parametric per-entry cap, and with the key conjunct as a parameter. *)
Definition mvp_born_okb_gulx (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) lk oki cv (b : mvp_bshared) : bool :=
  let L := Lf b.(bsh_T) in
  if mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T) then
  if mvp_born_allb_n3u sb Σ target md lk oki cv (Some L) b then
  if mvp_born_ctorsb_n3x sb lic lsc Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) then
  if kb b then
  if mvp_copies_validb_bsh Σ kn target md b then
  if mvp_copy_capb_lx_l L b then mvp_origs_validb_bsh kn target md b
  else false else false else false else false else false else false else false.

Lemma mvp_born_okb_gulx_of_guex Lf lk oki cv b :
  mvp_born_okb_guex sb Σ kn target md acb icv Lf lk oki cv b ->
  mvp_born_okb_gulx (mvp_born_keyb_n3 sb Σ kn target md) Lf lk oki cv b.
Proof.
  rw /mvp_born_okb_guex /mvp_born_okb_gulx. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //.
  destruct (mvp_born_ctorsb_n3 sb Σ target md _ _) eqn:ec; [|done]. rw (mvp_born_ctorsb_n3x_of sb lic lsc Σ target md _ _ ec).
  case: mvp_born_consb_t => //. case: mvp_born_keyb_n3 => //. case: mvp_copies_validb_bsh => //.
  destruct (mvp_copy_capb_gx_l sb Σ kn target md acb icv _ b) eqn:e; [|done].
  by rw (mvp_copy_capb_lx_l_of_gx _ _ e).
Qed.

Lemma mvp_born_okb_gulx_copy kb Lf lk oki cv b :
  mvp_born_okb_gulx kb Lf lk oki cv b -> mvp_copy_capb_lx_l (Lf b.(bsh_T)) b.
Proof.
  rw /mvp_born_okb_gulx. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3x => //.
  case: mvp_born_consb_t => //. case: (kb b) => //. case: mvp_copies_validb_bsh => //.
  by case: mvp_copy_capb_lx_l.
Qed.

(** The conjuncts of the acceptance. *)
Lemma mvp_born_okb_gulx_inv kb Lf lk oki cv b : mvp_born_okb_gulx kb Lf lk oki cv b ->
  [/\ mvp_bixk_closedb_n2 sb Σ target md b.(bsh_T),
      mvp_born_allb_n3u sb Σ target md lk oki cv (Some (Lf b.(bsh_T))) b,
      mvp_born_ctorsb_n3x sb lic lsc Σ target md b.(bsh_sh).(msh_keys) b.(bsh_T),
      mvp_born_consb_t Σ md b.(bsh_sh).(msh_keys) b.(bsh_T) &
      kb b] /\
  [/\ mvp_copies_validb_bsh Σ kn target md b, mvp_copy_capb_lx_l (Lf b.(bsh_T)) b &
      mvp_origs_validb_bsh kn target md b].
Proof.
  rw /mvp_born_okb_gulx. cbv zeta.
  case: mvp_bixk_closedb_n2 => //. case: mvp_born_allb_n3u => //. case: mvp_born_ctorsb_n3x => //.
  case: mvp_born_consb_t => //. case: (kb b) => //. case: mvp_copies_validb_bsh => //.
  by case: mvp_copy_capb_lx_l.
Qed.

(** The key conjunct may be replaced by any test implying it on a table
    whose copies are valid. *)
Lemma mvp_born_okb_gulx_kb (kb1 kb2 : mvp_bshared -> bool) Lf lk oki cv b :
  (mvp_copies_validb_bsh Σ kn target md b -> kb1 b -> kb2 b) ->
  mvp_born_okb_gulx kb1 Lf lk oki cv b -> mvp_born_okb_gulx kb2 Lf lk oki cv b.
Proof.
  move=> hk /mvp_born_okb_gulx_inv [[h1 h2 h3 h4 h5] [h6 h7 h8]].
  rw /mvp_born_okb_gulx. cbv zeta. rw h1 h2 h3 h4 (hk h6 h5) h6 h7. exact h8.
Qed.

End LX.

(** The certified oracles. *)
Section L8.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

(** The δβ oracle of the gate, or the certified oracle. *)
Definition mvp_copy_cvy8 (Σ : global_declarations) : context -> Sort.t -> term -> term -> bool :=
  mvp_cv_or (mvp_copy_cvy Σ) (mvp_copy_dv8 Σ).

Lemma mvp_cvy_le_or (Σ : global_declarations) (cv : context -> Sort.t -> term -> term -> bool) :
  mvp_cvy_le Σ (mvp_cv_or (mvp_copy_cvy Σ) cv).
Proof. intros Γ s T B h. exact (mvp_cv_or_l _ _ _ _ _ _ h). Qed.

Lemma mvp_cvy_le_cvy8 (Σ : global_declarations) : mvp_cvy_le Σ (mvp_copy_cvy8 Σ).
Proof. exact (mvp_cvy_le_or Σ _). Qed.

Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

(** The acceptance at the certified oracles: index oracle [mvp_copy_dv8],
    lead oracle and born-field index oracle [mvp_copy_cvy8]. *)
Definition mvp_born_okb_gul8 (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv8 Σ) (mvp_lead_cvic (mvp_copy_cvy8 Σ) Σ) (mvp_lsc0 Σ) kb Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy8 Σ) b.

Lemma mvp_born_okb_gul8_of_gue8 Lf b :
  mvp_born_okb_gue8 sb Σ kn target md acb Lf (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy8 Σ) b ->
  mvp_born_okb_gul8 (mvp_born_keyb_n3 sb Σ kn target md) Lf b.
Proof. exact (mvp_born_okb_gulx_of_guex sb Σ kn target md acb _ _ _ Lf _ _ _ b). Qed.
End L8.

Section WithOrcL.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.

Lemma mvp_cvx_sound_cvy8 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0) :
  mvp_cvx_sound Σ0 (mvp_copy_cvy8 Σ0.(declarations)).
Proof.
  intros φ. apply mvp_cv_or_sound.
  - exact (mvp_cvx_sound_at (mvp_cvx_sound := mvp_cvx_sound_copy_cvy Σ0 wfΣ0) φ).
  - exact (mvp_cv_d8_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
      (mvp_poly_inst_sound (Σ0, φ)) Σ0.(declarations)).
Qed.

(** The same, in the form of the hypothesis of [mvp_born_ixcvb_a_sound]
    (NestedMvpBornIxAll.v), the soundness of the born-field index test. *)
Lemma mvp_copy_cvy8_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (φ : universes_decl) : mvp_cv_sound (Σ0, φ) (mvp_copy_cvy8 Σ0.(declarations)).
Proof. exact (mvp_cvx_sound_cvy8 Σ0 wfΣ0 φ). Qed.

(** The consumer theorems at the certified oracles: index test with
    [mvp_copy_cv8], lead test with [mvp_copy_cvy8]. *)
Section Consumers8.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv8 kn target md ik keys T :=
  born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_cvic Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_cvic _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc0 Σ0.(declarations)) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv8 kn target md ik keys T :=
  born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_cvic Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_cvic _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc0 Σ0.(declarations)) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv8 kn target md ik keys T :=
  born_ctor_any_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lead_cvic (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_cvic Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_cvic _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc0 Σ0.(declarations)) Σ0 kn target md ik keys T wfΣ0.
End Consumers8.

Section SoundLx.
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

Section Entry.
Context (icv : context -> Sort.t -> term -> term -> bool)
  (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (hicv : forall φ : universes_decl, mvp_cv_sound (Σ0, φ) icv)
  (hlic : mvp_lic_le D lic).
Context (sb : bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ))
  (hcap : mvp_copy_capb_lx_l sb D kn target md (mvp_acb_n15 D kn target md) icv lic lsc (Lf b.(bsh_T)) b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

(** The hypothesis [hlead] of the consumer theorems at [lic]. *)
Lemma copy_lead_gulx : mvp_copy_lead_gb lic e.1.1.1 cmd.
Proof.
  destruct (mvp_copy_capb_lx_l_entry sb D kn target md _ _ _ _ _ b e cmd hcap he hcm) as [ue [_ hatl]].
  destruct (mvp_container_capb_atl_lx_inv sb D target md _ _ _ _ _ _ _ _ _ _ hatl) as [_ [_ [hl _]]].
  exact (mvp_lead_xb_inv D lic hlic _ _ hl).
Qed.

Lemma copy_subslet_tgt_gulx_n15 (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof.
  destruct (mvp_copy_capb_lx_l_entry sb D kn target md _ _ _ _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_lx_inv sb D target md _ _ _ _ _ _ _ _ _ _ hatl) as [_ [hargs _]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  exact (copy_subslet_tgt_n15 (hup := hup) (hpxs := hpxs) Σ0 kn target md cps wfΣ0 hud fkn ftg onI hblk hpa (mvp_indexed_capb_asmb _ _ _ _ hidx)
    hcps0 ue hueo e.1 cmd hico hcm hcons e.2 b.(bsh_mt) hmt0r hargs wfΣt).
Qed.

(** The index telescopes of the container of an accepted entry. *)
Lemma copy_ix_facts_gulx b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  intros hb.
  destruct (mvp_copy_capb_lx_l_entry sb D kn target md _ _ _ _ _ b e cmd hcap he hcm) as [ue [hue' hatl]].
  destruct (mvp_container_capb_atl_lx_inv sb D target md _ _ _ _ _ _ _ _ _ _ hatl) as [_ [_ [_ hix]]].
  have hueo : mvp_ue_ok ue (global_ext_levels Σ).
  { destruct hue' as [->| ->]; [exact I|exact hue]. }
  destruct (mvp_copy_indices_xb_inv D icv ue e.1 cmd hix) as [h|h].
  - exact (copy_ix_facts (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
  - exact (copy_ix_facts_x (hup := hup) Σ0 md wfΣ0 ue hueo e.1 cmd hcm hcons icv (hicv _) (hicv _) b0 bc hb
      (mvp_copy_indices_wb_spec _ _ _ _ _ _ h b0 bc hb)).
Qed.

(** The hypothesis [hcix] of the consumer theorems at the single oracle. *)
Lemma copy_ix_wb_gulx :
  {ue | (ue = None \/ ue = Some (Lf b.(bsh_T))) /\
        mvp_copy_indices_wb mvp_wx (mvp_cv_or (mvp_copy_cv D) icv) ue D e.1 cmd}.
Proof.
  destruct (mvp_copy_capb_lx_l_entry sb D kn target md _ _ _ _ _ b e cmd hcap he hcm) as [ue [hueo hat]].
  exists ue. split; [exact hueo|].
  destruct (mvp_container_capb_atl_lx_inv sb D target md _ _ _ _ _ _ _ _ _ _ hat) as [_ [_ [_ hx]]].
  exact (mvp_copy_indices_xb_or D icv ue e.1 cmd hx).
Qed.
End Entry.

(** From the acceptance at the certified oracles. *)
Section Ok8.
Context (sb : bool) (kb : mvp_bshared -> bool) (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared)
  (hmt0r : mvp_mt0_r mt b.(bsh_mt))
  (hue : mvp_ue_ok (Some (Lf b.(bsh_T))) (global_ext_levels Σ)).
Context (hok : mvp_born_okb_gul8 sb D kn target md (mvp_acb_n15 D kn target md) kb Lf b).
Context (e : mvp_key * list nested_binder) (he : In e b.(bsh_T))
  (cmd : mutual_inductive_body)
  (hico : mvp_ico cmd e.1) (hcm : mvp_container D e.1 = Some cmd)
  (hcons : consistent_instance_ext Σ cmd.(ind_universes) e.1.1.2).

Let hcap := mvp_born_okb_gulx_copy sb D kn target md _ _ _ _ kb Lf _ _ _ b hok.

Theorem copy_lead_gul8_ok : mvp_copy_lead_cvb (mvp_copy_cvy8 D) D e.1.1.1 cmd.
Proof. exact (copy_lead_gulx _ _ _ (mvp_lic_le_cvic _ _ (mvp_cvy_le_cvy8 D)) sb Lf b hcap e he cmd hcm). Qed.

Theorem copy_subslet_tgt_gul8_n15_ok (wfΣt : wf Σt.1) :
  subslet Σt (md.(ind_params) ,,, nested_binders_context e.2) (List.rev e.1.2) cmd.(ind_params)@[e.1.1.2].
Proof. exact (copy_subslet_tgt_gulx_n15 _ _ _ sb Lf b hmt0r hue hcap e he cmd hico hcm hcons wfΣt). Qed.

Theorem copy_ix_facts_gul8_ok b0 bc : nth_error cmd.(ind_bodies) b0 = Some bc ->
  (forall d, In d bc.(ind_indices) -> d.(decl_body) = None) × closedn_ctx 0 (mvp_key_indices e.1 bc) ×
  (forallb (fun d => wf_universes (Σ0, cmd.(ind_universes)) d.(decl_type)) bc.(ind_indices)) ×
  wf_local Σ (mvp_key_indices e.1 bc) ×
  (mvp_ctx_check_app (lookup_global D) mvp_poly_inst [] bc.(ind_indices) ->
   mvp_key_indices e.1 bc = subst_instance e.1.1.2 bc.(ind_indices)).
Proof.
  exact (copy_ix_facts_gulx _ _ _ (mvp_copy_dv8_sound Σ0 wfΣ0) sb Lf b hue hcap e he cmd hcm hcons b0 bc).
Qed.

Theorem copy_ix_wb_gul8_ok :
  {ue | (ue = None \/ ue = Some (Lf b.(bsh_T))) /\ mvp_copy_indices_wb mvp_wx (mvp_copy_cv8 D) ue D e.1 cmd}.
Proof. exact (copy_ix_wb_gulx _ _ _ sb Lf b hcap e he cmd hcm). Qed.
End Ok8.
End SoundLx.
End WithOrcL.
