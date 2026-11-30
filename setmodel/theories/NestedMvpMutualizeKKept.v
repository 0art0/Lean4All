(** * R1′, OBL-B by re-checking: the kept step of S2 under the checker

    Run 78.  The kept block, renamed by [mvp_rho], is re-checked over Σ′rest
    by [mvp_k_keptb] ([NestedMvpMutualizeKCheck]); the only fact taken from
    the source block is its universe side condition [check_ind_sorts], which
    reads constraints and argument sorts only (both unchanged by renaming,
    and the global universes are shared).  No typing derivation is
    transported.  Composed with [mvp_k_wf_kept_tp] this gives the well
    formedness of Σ′ after a kept step. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault PCUICWfUniverses
  PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpInfer NestedMvpConv NestedMvpConvD NestedMvpConvUpN NestedMvpMutualize
  NestedMvpMutualizeK NestedMvpMutualizePos NestedMvpMutualizeKLast NestedMvpMutualizeKCheck.
Set Default Goal Selector "!".

(** The conversion oracle of the check: the gate's delta oracle, with the
    lifted-type fallback ([mvp_late_cve] at [ex := true] uses the same two),
    then the nested lifted-argument step [mvp_cv_upnd]
    ([NestedMvpConvUpN.v], needed since [BasicAst.def] is template), then
    (run 157) the lifted-type fallback after one unfolding of the inferred
    type [mvp_cv_d2ul] (needed by [type_Nat], whose argument [Σ.1] has type
    [global_env_ext]). *)
Definition mvp_k_cv {orc : mvp_orc} (lk : kername -> option global_decl) (decls : global_declarations)
  : context -> Sort.t -> term -> term -> bool :=
  fun Γ s T B => mvp_cv_d2 lk mvp_poly_inst decls Γ s T B || mvp_cv_d2u lk mvp_poly_inst decls Γ s T B
    || mvp_cv_upnd lk mvp_poly_inst Γ s T B || mvp_cv_d2ul lk mvp_poly_inst decls Γ s T B.

Lemma mvp_k_cv_sound {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} (Σ : global_env_ext) (wfΣ : wf Σ) lk
  (hlk : forall k, lk k = lookup_env Σ.1 k) {hup : mvp_up_sound (global_constraints Σ.1)} decls :
  mvp_cv_sound Σ (mvp_k_cv lk decls).
Proof.
  intros Γ s T B. unfold mvp_k_cv.
  destruct (mvp_cv_d2 lk mvp_poly_inst decls Γ s T B) eqn:h1; cbn; intros h.
  - exact (mvp_cv_d2_sound lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) decls Γ s T B h1).
  - destruct (mvp_cv_d2u lk mvp_poly_inst decls Γ s T B) eqn:h2; cbn in h.
    + exact (mvp_cv_d2u_sound lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) decls Γ s T B h2).
    + destruct (mvp_cv_upnd lk mvp_poly_inst Γ s T B) eqn:h3; cbn in h.
      * exact (mvp_cv_upnd_sound lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) Γ s T B h3).
      * exact (mvp_cv_d2ul_sound lk mvp_poly_inst Σ wfΣ hlk (@mvp_poly_inst_sound _ Σ) (hup := hup) decls Γ s T B h).
Qed.

(** The check at its standard oracles over an environment [Σ0]. *)
Definition mvp_k_keptb_std {orc : mvp_orc} {cf : checker_flags} (Σ0 : global_env) (kn : kername)
  (md : mutual_inductive_body) : bool :=
  let d := Σ0.(declarations) in
  mvp_k_keptb (lookup_global d) (mvp_ext_lookup d kn md) (mvp_k_cv (lookup_global d) d)
    (mvp_k_cv (mvp_ext_lookup d kn md) d) (wf_universes (Σ0, md.(ind_universes))) kn md.

Lemma mvp_k_keptb_nsp {orc : mvp_orc} {cf : checker_flags} lk0 lka cv0 cva wfu kn md i b :
  mvp_k_keptb lk0 lka cv0 cva wfu kn md -> nth_error md.(ind_bodies) i = Some b ->
  ~~ Sort.is_sprop b.(ind_sort).
Proof.
  move=> /andP [_ hb] hi.
  have := mvp_k_forallb_mapi _ _ _ _ hb hi. unfold mvp_k_bodyb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [_ _] _] _] hsp] _] _] _]. exact hsp.
Qed.

Section KKept.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf} {cf : checker_flags} (cs : list kername).
#[local] Instance mvp_kk_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.
Local Abbreviation mk := (mvp_mutualize_k cs).

(** OBL-B discharged by the check: the kept step keeps Σ′ well formed. *)
Theorem mvp_k_wf_kept_chk univs retro rest kn md {hup : mvp_up_sound univs.2} :
  let d' := (mk rest).1 in
  let md' := mvp_rename_mib (mvp_rho (mk rest).2) md in
  let Σ0 := mk_global_env univs d' retro in
  mvp_k_replb cs kn md = false ->
  wf (positivity_criterion := pcuic_positivity_criterion) Σ0 ->
  fresh_global kn d' -> on_udecl univs md.(ind_universes) ->
  on_inductive (pc := pcuic_positivity_criterion) (lift_typing typing)
    (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_k_keptb_std Σ0 kn md' ->
  wf (positivity_criterion := mvp_true_pc) (mk_global_env univs (mk ((kn, InductiveDecl md) :: rest)).1 retro).
Proof.
  intros d' md' Σ0 hr wfr f hud onS hk.
  have hupΣ : mvp_up_sound (global_constraints Σ0) := hup.
  have hlka := mvp_ext_lookup_spec (Σ0, md'.(ind_universes)) kn md'.
  have wfa := @mvp_k_wfa _ _ structural_guard_checker_correct _ Σ0 kn md' wfr _ _ (fun _ => eq_refl) hupΣ _ _
    (mvp_k_cv_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (Σ0, md'.(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) hk f hud.
  have hs : forall i b, nth_error md'.(ind_bodies) i = Some b -> mvp_k_sorts_ok Σ0 md' b
    := fun i b hi => mvp_k_sorts_ok_of_source (mk_global_env univs rest retro, md.(ind_universes)) (Σ0, md'.(ind_universes)) kn md _ eq_refl onS i b hi
         (mvp_k_keptb_nsp (cf := cf) _ _ _ _ _ _ _ _ _ hk hi).
  have onI := @mvp_k_on_inductive _ _ structural_guard_checker_correct _ Σ0 kn md' wfr _ _ (fun _ => eq_refl) hlka hupΣ _ _
    (mvp_k_cv_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (Σ0, md'.(ind_universes)) wfr _ (fun _ => eq_refl) (hup := hupΣ) _) _ (fun _ h => h) (fun _ h => h) wfa
    (mvp_k_cv_sound (pst := mvp_kk_pst) (gcc := structural_guard_checker_correct) (arities_env (Σ0, md'.(ind_universes)) kn md') wfa _ hlka (hup := hupΣ) _) hk hs.
  exact (mvp_k_wf_kept_tp cs univs retro rest kn md hr wfr f hud onI).
Qed.

End KKept.
