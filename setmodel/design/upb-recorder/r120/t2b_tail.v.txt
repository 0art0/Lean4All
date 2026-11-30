
(** ** The acceptance with the key check read at the born block *)
Section AccMt.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

(** The key check of run 119 ([mvp_born_keyb_mtg], NestedMvpBornLp.v) with
    the alternatives of the beta test read in the born block [bsh_mt]
    instead of the block of the share [msh_mt]. *)
Definition mvp_born_keyb_bg (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (b : mvp_bshared) : bool :=
  mvp_born_keyb_mtg sb Σ target md lic lsc b.(bsh_mt) b.

Lemma mvp_born_keyb_bg_mono (lic1 lic2 : context -> list term -> context -> bool) (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s) b :
  mvp_born_keyb_bg lic1 lsc1 b -> mvp_born_keyb_bg lic2 lsc2 b.
Proof. exact (mvp_born_keyb_mtg_mono sb Σ target md lic1 lic2 lsc1 lsc2 hi hs _ b). Qed.

(** The run 120 acceptance with this key check. *)
Definition mvp_born_okb_gul10b (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv9 Σ)
    (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)
    (mvp_born_keyb_bg (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)) Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy9 Σ) b.

(** Additive and lazy: the run 120 acceptance first, the born-block form
    only when it fails. *)
Definition mvp_born_okb_gul11 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  if mvp_born_okb_gul10 sb Σ kn target md acb Lf b then true else mvp_born_okb_gul10b Lf b.

Lemma mvp_born_okb_gul11_of_gul10 Lf b : mvp_born_okb_gul10 sb Σ kn target md acb Lf b -> mvp_born_okb_gul11 Lf b.
Proof. rw /mvp_born_okb_gul11. by move=> ->. Qed.

Lemma mvp_born_okb_gul11_of_gul9 Lf b : mvp_born_okb_gul9 sb Σ kn target md acb Lf b -> mvp_born_okb_gul11 Lf b.
Proof. move=> h. exact (mvp_born_okb_gul11_of_gul10 Lf b (mvp_born_okb_gul10_of_gul9 sb Σ kn target md acb Lf b h)). Qed.

Lemma mvp_born_okb_gul11_of_gul10b Lf b : mvp_born_okb_gul10b Lf b -> mvp_born_okb_gul11 Lf b.
Proof. rw /mvp_born_okb_gul11. move=> ->. by destruct mvp_born_okb_gul10. Qed.

(** An accepted table passes every conjunct of the acceptance, with the
    key check at one of the two blocks. *)
Lemma mvp_born_okb_gul11_inv Lf b : mvp_born_okb_gul11 Lf b ->
  {kb : mvp_bshared -> bool &
    (mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv9 Σ)
       (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ) kb Lf
       (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy9 Σ) b = true) ×
    ((kb = mvp_born_keyb_shg sb Σ target md (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)) +
     (kb = mvp_born_keyb_bg (mvp_lic_p (mvp_copy_cvy9 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy9 Σ) Σ)))}.
Proof.
  rw /mvp_born_okb_gul11. destruct (mvp_born_okb_gul10 sb Σ kn target md acb Lf b) eqn:e => h.
  - eexists. split; [exact e|]. left. reflexivity.
  - eexists. split; [exact h|]. right. reflexivity.
Qed.
End AccMt.

(** ** The consumer theorems at the run 120 oracles, at a reference block *)
Section Consumers10Mt.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv10_mt kn target md ik keys T :=
  born_ctor_idx_any_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv10_mt kn target md ik keys T :=
  born_ctor_typed_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv10_mt kn target md ik keys T :=
  born_ctor_any_typed_mt (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv9 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv9 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy9 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy9 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy9 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
End Consumers10Mt.
