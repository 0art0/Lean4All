(** * Run 119 (D118-3, D118-4, D118-6): the born acceptance with the
    projection-aware lead check, the inferring late-field check and the
    general order test

    The acceptance [mvp_born_okb_gulx] (NestedMvpBornLx.v) is parametric in
    the instance check [lic] of the lead tests, in the sort check [lsc] of
    the late fields and in the key check [kb].  This file gives

    - the instance check [mvp_lic_p cv Σ]: the gate's [mvp_lead_cvic cv Σ],
      or (lazy [if]) [mvp_inst_check_cvpi] (NestedMvpInferP.v), the same
      check over the inference [mvp_infer_cvp] with a projection case;
      sound ([mvp_lic_sound_p], by [type_Proj]) and above the gate's
      ([mvp_lic_le_p]);
    - the sort check [mvp_lsc_p cv Σ]: the strict [mvp_check] of the gate,
      or (lazy [if]) the type inferred by [mvp_infer_cvp] is literally the
      expected sort; sound ([mvp_lsc_sound_p]) and above the gate's;
    - the key check [mvp_born_keyb_mtg lic lsc]: [mvp_born_keyb_mtx] with
      the order test [mvp_order_gb] and the β key
      [mvp_beta_key_okb_wylx_g] (NestedMvpLateG.v); old implies new
      ([mvp_born_keyb_mtg_of_mtx]), conjuncts [mvp_born_keyb_mtg_in];
    - monotonicity of every check in [lic] and [lsc]
      ([mvp_born_okb_gulx_mono]);
    - the acceptance [mvp_born_okb_gul9] at the certified oracle
      [mvp_copy_cvy8], implied by [mvp_born_okb_gul8x]
      ([mvp_born_okb_gul9_of_gul8x]);
    - the consumer theorems at these checks ([born_ctor_idx_any_lv9],
      [born_ctor_typed_lv9], [born_ctor_any_typed_lv9]).

    No new hypothesis, no fuel: [mvp_infer_cvp] is structural. *)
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
  NestedMvpBornTyping NestedMvpBornIdx NestedMvpBornCtor NestedMvpBornOld NestedMvpBornLx NestedMvpBornKeyS NestedMvpLateG NestedMvpBornLeadGx NestedMvpInferP.
Import MetaRocq.SetModel.Nested.NestedMutualChecking.NestedMutualTyping MetaRocq.SetModel.Nested.Pipeline.NestedMvpSrcArity.NestedMvpCopyArity MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornGxS.NestedMvpBornN15.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornN14.NestedMvpBornN13 MetaRocq.SetModel.Nested.Pipeline.NestedMvpBornChecks.NestedMvpBornLeadX.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** ** The two checks *)
Section Checks.
Context {orc : mvp_orc}.

Definition mvp_lic_p (cv : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations) :
  context -> list term -> context -> bool :=
  fun Γ ts Δ => if mvp_lead_cvic cv Σ Γ ts Δ then true
    else mvp_inst_check_cvpi (lookup_global Σ) mvp_poly_inst cv Γ ts Δ.

Definition mvp_lsc_p (cv : context -> Sort.t -> term -> term -> bool) (Σ : global_declarations) :
  context -> term -> Sort.t -> bool :=
  fun Γ T s => if mvp_lsc0 Σ Γ T s then true
    else match mvp_infer_cvp (lookup_global Σ) mvp_poly_inst cv Γ T with
         | Some T0 => T0 == tSort s
         | None => false
         end.

Lemma mvp_lic_p_of cv Σ Γ ts Δ : mvp_lead_cvic cv Σ Γ ts Δ -> mvp_lic_p cv Σ Γ ts Δ.
Proof. rw /mvp_lic_p. by move=> ->. Qed.

Lemma mvp_lsc_p_of cv Σ Γ T s : mvp_lsc0 Σ Γ T s -> mvp_lsc_p cv Σ Γ T s.
Proof. rw /mvp_lsc_p. by move=> ->. Qed.

Lemma mvp_lic_le_p Σ cv (h : mvp_cvy_le Σ cv) : mvp_lic_le Σ (mvp_lic_p cv Σ).
Proof. intros Γ ts Δ e. apply mvp_lic_p_of. exact (mvp_lic_le_cvic Σ cv h Γ ts Δ e). Qed.

Lemma mvp_lsc_le_p Σ cv : mvp_lsc_le Σ (mvp_lsc_p cv Σ).
Proof. intros Γ T s e. exact (mvp_lsc_p_of cv Σ Γ T s e). Qed.

Lemma mvp_lic_sound_p {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cvx_sound Σ0 cv) :
  mvp_lic_sound Σ0 (mvp_lic_p cv Σ0.(declarations)).
Proof.
  intros φ Γ ts Δ h hw hu hΔ. rw /mvp_lic_p in h.
  destruct (mvp_lead_cvic cv Σ0.(declarations) Γ ts Δ) eqn:e.
  - exact (mvp_lic_sound_cvic Σ0 wfΣ0 cv hcv φ Γ ts Δ e hw hu hΔ).
  - exact (mvp_inst_check_cvpi_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
      (mvp_poly_inst_sound (Σ0, φ)) cv (hcv φ) Γ ts Δ h hw hu hΔ).
Qed.

Lemma mvp_lsc_sound_p {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect} (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} (wfΣ0 : wf Σ0)
  (cv : context -> Sort.t -> term -> term -> bool) (hcv : mvp_cvx_sound Σ0 cv) :
  mvp_lsc_sound Σ0 (mvp_lsc_p cv Σ0.(declarations)).
Proof.
  intros φ Γ T s h hw hu. rw /mvp_lsc_p in h.
  destruct (mvp_lsc0 Σ0.(declarations) Γ T s) eqn:e.
  - exact (mvp_lsc_sound_lsc0 Σ0 φ Γ T s e hw hu).
  - destruct (mvp_infer_cvp (lookup_global Σ0.(declarations)) mvp_poly_inst cv Γ T) as [T0|] eqn:ei; [|discriminate].
    apply eqb_eq in h. subst T0.
    exact (mvp_infer_cvp_sound (lookup_global Σ0.(declarations)) mvp_poly_inst (Σ0, φ) wfΣ0 (fun _ => eq_refl)
      (mvp_poly_inst_sound (Σ0, φ)) cv (hcv φ) T Γ _ ei hw hu).
Qed.
End Checks.

(** ** Monotonicity in the two checks *)
Section Mono.
Context {cf : checker_flags} {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (lic1 lic2 : context -> list term -> context -> bool) (lsc1 lsc2 : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, lic1 Γ ts Δ -> lic2 Γ ts Δ) (hs : forall Γ T s, lsc1 Γ T s -> lsc2 Γ T s).

Lemma mvp_late_lt_allb_mono ue Σ target md alt fd m cd k cmd :
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc1 ue Σ target cmd k A) alt fd m cd k false 0 A) = true ->
  mvp_ctors_allb cmd (fun A => mvp_beta_fieldsb_wl ue Σ target md (mvp_late_lt_g lsc2 ue Σ target cmd k A) alt fd m cd k false 0 A) = true.
Proof.
  move/(mvp_ctors_allb_spec cmd _) => h. apply/(mvp_ctors_allb_spec cmd _) => bc c hb hc.
  exact (mvp_beta_fieldsb_wl_mono ue Σ target md _ _ (fun q d => mvp_late_lt_g_mono lsc1 lsc2 hs ue Σ target cmd k _ q d) _ _ _ _ _ _ _ _ (h bc c hb hc)).
Qed.

Lemma mvp_beta_key_okb_wylr_g_mono ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylr_g lic1 lsc1 ue Σ target md alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylr_g lic2 lsc2 ue Σ target md alt fd m cd k cmd = true.
Proof.
  rw /mvp_beta_key_okb_wylr_g.
  destruct (mvp_ctors_allb cmd _) eqn:e1; [|discriminate].
  rw (mvp_late_lt_allb_mono ue Σ target md alt fd m cd k cmd e1).
  destruct fd; [|discriminate]. destruct mvp_extb; [|discriminate].
  exact (mvp_blead_gb_mono lic1 lic2 hi target k cmd).
Qed.

Lemma mvp_beta_key_okb_wylx_g_mono ue Σ target md alt fd m cd k cmd :
  mvp_beta_key_okb_wylx_g lic1 lsc1 ue Σ target md alt fd m cd k cmd = true ->
  mvp_beta_key_okb_wylx_g lic2 lsc2 ue Σ target md alt fd m cd k cmd = true.
Proof.
  rw /mvp_beta_key_okb_wylx_g. case: mvp_beta_key_okb_wyl => //.
  exact (mvp_beta_key_okb_wylr_g_mono ue Σ target md alt fd m cd k cmd).
Qed.

Lemma mvp_lead_xb_mono Σ C cmd : mvp_lead_xb Σ lic1 C cmd -> mvp_lead_xb Σ lic2 C cmd.
Proof. rw /mvp_lead_xb. case: mvp_lead_yb => //. exact (mvp_copy_lead_gb_mono _ _ hi C cmd). Qed.

Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Lemma mvp_born_ctorsb_n3x_mono keys T :
  mvp_born_ctorsb_n3x sb lic1 lsc1 Σ target md keys T -> mvp_born_ctorsb_n3x sb lic2 lsc2 Σ target md keys T.
Proof.
  rw /mvp_born_ctorsb_n3x. move/forallb_forall => h. apply forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  move/forallb_forall => hb. apply forallb_forall => bc hbc. move: (hb bc hbc) => /forallb_forall hc.
  apply forallb_forall => c hcc. move: (hc c hcc) => /andP [h1 ->]. rw andb_true_r.
  move: h1. rw /mvp_born_leadb_n3x. case: mvp_born_leadb_n3 => //.
  exact (mvp_born_leadb_gx_mono lic1 lic2 lsc1 lsc2 hi hs target _ cmd k _ _ bc c).
Qed.

Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).
Context (icv : context -> Sort.t -> term -> term -> bool).

Lemma mvp_container_capb_atl_lx_mono T ue k cmd mt caps :
  mvp_container_capb_atl_lx sb Σ target md acb icv lic1 lsc1 T ue k cmd mt caps ->
  mvp_container_capb_atl_lx sb Σ target md acb icv lic2 lsc2 T ue k cmd mt caps.
Proof.
  rw /mvp_container_capb_atl_lx.
  case: closedu_instance => //. case: acb => //. case: mvp_rec_ctors_okb_n3 => //.
  case: mvp_ctors_allb => //.
  destruct (mvp_lead_xb Σ lic1 k.1.1 cmd) eqn:e; [|done]. rw (mvp_lead_xb_mono Σ k.1.1 cmd e).
  case: mvp_copy_indices_xb => //. case: mvp_beta_key_okb_y => //.
  case: (if mvp_bx then _ else false) => //.
  move=> h. by rw (mvp_beta_key_okb_wylr_g_mono _ _ _ _ _ _ _ _ _ _ h).
Qed.

Lemma mvp_container_capb_lx_l_mono L T k cmd mt caps :
  mvp_container_capb_lx_l sb Σ target md acb icv lic1 lsc1 L T k cmd mt caps ->
  mvp_container_capb_lx_l sb Σ target md acb icv lic2 lsc2 L T k cmd mt caps.
Proof.
  rw /mvp_container_capb_lx_l.
  destruct (mvp_container_capb_atl_lx sb Σ target md acb icv lic1 lsc1 T None k cmd mt caps) eqn:e.
  - by rw (mvp_container_capb_atl_lx_mono _ _ _ _ _ _ e).
  - move=> h. rw (mvp_container_capb_atl_lx_mono _ _ _ _ _ _ h). by case: mvp_container_capb_atl_lx.
Qed.

Lemma mvp_copy_capb_lx_l_mono L b :
  mvp_copy_capb_lx_l sb Σ kn target md acb icv lic1 lsc1 L b -> mvp_copy_capb_lx_l sb Σ kn target md acb icv lic2 lsc2 L b.
Proof.
  rw /mvp_copy_capb_lx_l => /andP [/andP [/forallb_forall h h2] h3]. rw h2 h3 !andbT.
  apply/forallb_forall => e he. move: (h e he). destruct mvp_container; [|done].
  exact (mvp_container_capb_lx_l_mono _ _ _ _ _ _).
Qed.

Lemma mvp_born_okb_gulx_mono kb Lf lk oki cv b :
  mvp_born_okb_gulx sb Σ kn target md acb icv lic1 lsc1 kb Lf lk oki cv b ->
  mvp_born_okb_gulx sb Σ kn target md acb icv lic2 lsc2 kb Lf lk oki cv b.
Proof.
  move=> /mvp_born_okb_gulx_inv [[h1 h2 h3 h4 h5] [h6 h7 h8]].
  rw /mvp_born_okb_gulx. cbv zeta.
  rw h1 h2 (mvp_born_ctorsb_n3x_mono _ _ h3) h4 h5 h6 (mvp_copy_capb_lx_l_mono _ _ h7). exact h8.
Qed.
End Mono.

(** ** The key check with the general order test *)
Section KeyG.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool).

Definition mvp_born_keyb_mtg (mtc : mutual_inductive_body) (b : mvp_bshared) : bool :=
  forallb (fun k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
      if mvp_icontainer_nu cmd then if cmd.(ind_npars) =? #|k.2| then
      if mvp_order_gb lsc ue Σ target k.1.1 k cmd then
      if mvp_s2_key_okb Σ target mvp_ssw k cmd then
        mvp_beta_key_okb_wylx_g lic lsc ue Σ target md (mvp_beta_alt_mt ue Σ target md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      else false else false else false else false
    | None => true end) (mvp_bkeys b.(bsh_T)).

Lemma mvp_born_keyb_mtg_in mtc b k cmd : mvp_born_keyb_mtg mtc b -> In k (mvp_bkeys b.(bsh_T)) ->
  mvp_container Σ k = Some cmd ->
  let caps := mvp_bcaps b.(bsh_T) k in
  let ue := if mvp_container_capb_atl_n3 sb Σ target md b.(bsh_T) None k cmd b.(bsh_mt) caps then None else Some (mvp_levels md cmd) in
  [/\ icontainer_nu_spec cmd, cmd.(ind_npars) = #|k.2|, mvp_order_gb lsc ue Σ target k.1.1 k cmd = true, mvp_s2_key_okb Σ target mvp_ssw k cmd &
      mvp_beta_key_okb_wylx_g lic lsc ue Σ target md (mvp_beta_alt_mt ue Σ target md mtc caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd = true].
Proof.
  unfold mvp_born_keyb_mtg. move/forallb_forall => h hin hc. move: (h k hin). rw hc. cbv zeta.
  destruct (mvp_icontainer_nu cmd) eqn:e1; [|done]. destruct (Nat.eqb_spec cmd.(ind_npars) #|k.2|) as [e2|]; [|done].
  destruct (mvp_order_gb lsc _ Σ target k.1.1 k cmd); [|done]. destruct (mvp_s2_key_okb Σ target mvp_ssw k cmd); [|done].
  intros hb. split; [exact (proj1 (mvp_icontainer_nu_spec cmd) e1)|exact e2|reflexivity|reflexivity|exact hb].
Qed.

Definition mvp_born_keyb_shg (b : mvp_bshared) : bool := mvp_born_keyb_mtg b.(bsh_sh).(msh_mt) b.
End KeyG.

Section KeyOf.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2} {hxf : mvp_hxf}.
Context (sb : bool) (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** Old implies new: from the key check at a lead oracle [lcv] to the one
    at any checks above [mvp_lead_cvic lcv Σ] and the strict sort check. *)
Lemma mvp_born_keyb_mtg_of_mtx lcv (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, mvp_lead_cvic lcv Σ Γ ts Δ -> lic Γ ts Δ) (hs : forall Γ T s, mvp_lsc0 Σ Γ T s -> lsc Γ T s) mtc b :
  mvp_born_keyb_mtx sb Σ target md lcv mtc b -> mvp_born_keyb_mtg sb Σ target md lic lsc mtc b.
Proof.
  unfold mvp_born_keyb_mtx, mvp_born_keyb_mtg. move/forallb_forall => h. apply/forallb_forall => k hk.
  move: (h k hk). destruct (mvp_container Σ k) as [cmd|]; [|done]. cbv zeta.
  destruct (mvp_icontainer_nu cmd); [|done]. destruct (cmd.(ind_npars) =? #|k.2|); [|done].
  destruct (mvp_copy_orderb Σ k.1.1 cmd) eqn:eo; [|done]. rw (mvp_order_gb_of lsc _ Σ target k.1.1 k cmd eo).
  destruct (mvp_s2_key_okb Σ target mvp_ssw k cmd); [|done].
  move=> hb.
  eapply (mvp_beta_key_okb_wylx_g_mono (mvp_lead_cvic lcv Σ) lic (mvp_lsc0 Σ) lsc hi hs).
  exact (mvp_beta_key_okb_wylx_g_of_x lcv (mvp_lsc0 Σ) _ Σ target md _ _ _ _ k cmd hb).
Qed.

Lemma mvp_born_keyb_shg_of_shx lcv (lic : context -> list term -> context -> bool) (lsc : context -> term -> Sort.t -> bool)
  (hi : forall Γ ts Δ, mvp_lead_cvic lcv Σ Γ ts Δ -> lic Γ ts Δ) (hs : forall Γ T s, mvp_lsc0 Σ Γ T s -> lsc Γ T s) b :
  mvp_born_keyb_shx sb Σ target md lcv b -> mvp_born_keyb_shg sb Σ target md lic lsc b.
Proof. exact (mvp_born_keyb_mtg_of_mtx lcv lic lsc hi hs _ b). Qed.

(** ** The acceptance at the certified oracle *)
Context {cf : checker_flags}.
Context (acb : option LevelSet.t -> mutual_inductive_body -> list nested_binder -> mvp_key -> mutual_inductive_body -> bool).

Definition mvp_born_okb_gul9 (Lf : mvp_btab -> LevelSet.t) (b : mvp_bshared) : bool :=
  mvp_born_okb_gulx sb Σ kn target md acb (mvp_copy_dv8 Σ)
    (mvp_lic_p (mvp_copy_cvy8 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy8 Σ) Σ)
    (mvp_born_keyb_shg sb Σ target md (mvp_lic_p (mvp_copy_cvy8 Σ) Σ) (mvp_lsc_p (mvp_copy_cvy8 Σ) Σ)) Lf
    (lookup_global Σ) mvp_poly_inst (mvp_copy_cvy8 Σ) b.

Lemma mvp_born_okb_gul9_of_gul8x Lf b : mvp_born_okb_gul8x sb Σ kn target md acb Lf b -> mvp_born_okb_gul9 Lf b.
Proof.
  rw /mvp_born_okb_gul8x /mvp_born_okb_gul8 /mvp_born_okb_gul9 => h.
  apply (mvp_born_okb_gulx_mono (mvp_lead_cvic (mvp_copy_cvy8 Σ) Σ) _ (mvp_lsc0 Σ) _
    (mvp_lic_p_of (mvp_copy_cvy8 Σ) Σ) (mvp_lsc_p_of (mvp_copy_cvy8 Σ) Σ)).
  refine (mvp_born_okb_gulx_kb sb Σ kn target md acb _ _ _ _ _ Lf _ _ _ b _ h).
  intros _. exact (mvp_born_keyb_shg_of_shx _ _ _ (mvp_lic_p_of (mvp_copy_cvy8 Σ) Σ) (mvp_lsc_p_of (mvp_copy_cvy8 Σ) Σ) b).
Qed.
End KeyOf.

(** ** The consumer theorems at these checks *)
Section Consumers9.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) {hup : mvp_up_sound (global_constraints Σ0)} {hpxs : mvp_px_sound hxf} (wfΣ0 : wf Σ0).

Definition born_ctor_idx_any_lv9 kn target md ik keys T :=
  born_ctor_idx_any (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_typed_lv9 kn target md ik keys T :=
  born_ctor_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
Definition born_ctor_any_typed_lv9 kn target md ik keys T :=
  born_ctor_any_typed (pst := pst) (gcc := gcc) (hup := hup) (hpxs := hpxs)
    (cvx := mvp_copy_cv8 Σ0.(declarations)) (hcvx := mvp_cvx_sound_cv8 Σ0 wfΣ0)
    (lic := mvp_lic_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlic := mvp_lic_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlic_of := mvp_lic_le_p _ _ (mvp_cvy_le_cvy8 Σ0.(declarations)))
    (lsc := mvp_lsc_p (mvp_copy_cvy8 Σ0.(declarations)) Σ0.(declarations))
    (hlsc := mvp_lsc_sound_p Σ0 wfΣ0 _ (mvp_cvx_sound_cvy8 Σ0 wfΣ0))
    (hlsc_of := mvp_lsc_le_p _ _) Σ0 kn target md ik keys T wfΣ0.
End Consumers9.
