(* Distributed under the terms of the MIT license. *)
(** Substitutions agree on a context of proofs, including local definitions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICEquality PCUICTyping PCUICCumulativitySpec PCUICIrrelevantFields PCUICSubstCongr
  PCUICInstDef PCUICInstConv PCUICInstTyp PCUICSigmaCalculus PCUICClosedTyp
  PCUICContextConversionTyp PCUICSubslet PCUICSubstitution PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
#[local] Remove Hints pcuic_positivity_criterion : typeclass_instances.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".

Section ProofSubstitution.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma rename_rshiftk_inst_annotated k t ρ : (rename (rshiftk k) t).[ρ] = t.[↑^k ∘s ρ].
Proof using Type. rw rename_inst inst_assoc. apply inst_ext. now rw ren_rshiftk. Qed.

Lemma usubst_compose_annotated {Ξ Δ Δ2 σ ρ} :
  usubst Ξ σ Δ -> usubst Δ ρ Δ2 -> usubst Ξ (σ ∘s ρ) Δ2.
Proof using Type.
  intros hσ hρ x decl hn b hb.
  assert (ec : forall t, t.[↑^(S x) ∘s σ].[ρ] = t.[↑^(S x) ∘s (σ ∘s ρ)]).
  { intro t. rw inst_assoc. apply inst_ext. now rw subst_compose_assoc. }
  destruct (hσ x decl hn b hb) as [(x' & decl' & ex & hn' & hb' & ht')|er].
  - destruct (decl_body decl') as [b'|] eqn:eb'; cbn in hb'; [|discriminate].
    injection hb' as hb'.
    destruct (hρ x' decl' hn' b' eb') as [(x2 & decl2 & ex2 & hn2 & hb2 & ht2)|er2].
    + left. exists x2, decl2. unfold subst_compose at 1. rw ex. cbn.
      repeat split; [exact ex2|exact hn2| |].
      * rw hb2. f_equal. rw -ec -hb'.
        exact (eq_sym (rename_rshiftk_inst_annotated (S x') b' ρ)).
      * rw ht2. rw -ec -ht'. now rw rename_rshiftk_inst_annotated.
    + right. unfold subst_compose at 1. rw ex. cbn. rw er2.
      rw -ec -hb'. exact (eq_sym (rename_rshiftk_inst_annotated (S x') b' ρ)).
  - right. unfold subst_compose at 1. rw er. exact (ec b).
Qed.

Lemma well_subst_compose_annotated {Ξ Δ Δ2 σ ρ} :
  wf_local Σ Δ2 -> Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ2 ⊢ ρ : Δ -> Σ ;;; Δ2 ⊢ σ ∘s ρ : Ξ.
Proof using wfΣ gc gcc positivity_stable.
  intros w2 [hσ uσ] hρ. split; [|exact (usubst_compose_annotated uσ hρ.2)].
  intros x decl hn. unfold subst_compose at 1.
  pose proof (type_inst w2 hρ (hσ x decl hn)) as h. now rw inst_assoc in h.
Qed.

Lemma well_subst_identity {Γ} : wf_local Σ Γ -> Σ ;;; Γ ⊢ ids : Γ.
Proof using Type.
  intro hw. split.
  - intros x decl hn. rw subst_ids. exact (type_Rel Σ Γ x decl hw hn).
  - intros x decl hn b hb. left. exists x, decl.
    split; [reflexivity|]. split; [exact hn|]. rw hb. cbn. split.
    + f_equal. sigma. reflexivity.
    + sigma. reflexivity.
Qed.

Lemma well_subst_alpha_identity {Γ Δ} :
  eq_context_upto_names Γ Δ -> wf_local Σ Δ -> Σ ;;; Δ ⊢ ids : Γ.
Proof using Type.
  intros he hw. split.
  - intros x decl hn. rw subst_ids.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' hd]].
    destruct hd; exact (type_Rel Σ _ _ _ hw hn').
  - intros x decl hn b hb.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' hd]].
    destruct hd; cbn in hb; [discriminate|]. injection hb as <-.
    left. eexists x, _.
    match type of hn' with nth_error _ _ = Some ?d => instantiate (1 := d) end.
    split; [reflexivity|]. split; [exact hn'|]. cbn. split;
      [f_equal; sigma; reflexivity|sigma; reflexivity].
Qed.

Lemma typing_alpha_context {Γ Δ t T} :
  eq_context_upto_names Γ Δ -> wf_local Σ Δ ->
  Σ ;;; Γ |- t : T -> Σ ;;; Δ |- t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros he hw ht. pose proof (h := type_inst hw (well_subst_alpha_identity he hw) ht).
  now rw !subst_ids in h.
Qed.

Lemma wf_local_alpha_context {Γ Δ} :
  eq_context_upto_names Γ Δ -> wf_local Σ Γ -> wf_local Σ Δ.
Proof using wfΣ gc gcc positivity_stable.
  intro he. induction he as [|d d' Γ Δ hd he ih]; intro hw; [exact hw|].
  destruct (All_local_env_tip hw) as [hw0 hj].
  pose proof (hw' := ih hw0). apply All_local_env_snoc; [exact hw'|].
  destruct hd; cbn in hj |- *;
    match goal with H : eq_binder_annot ?na ?na' |- _ =>
      assert (hr : na.(binder_relevance) = na'.(binder_relevance)) by exact H end;
    rw -hr.
  all: eapply lift_typing_impl; [exact hj|];
    intros t U ht; exact (typing_alpha_context he hw' ht).
Qed.

Lemma well_subst_shift {Γ Ξ} :
  wf_local Σ (Γ ,,, Ξ) -> Σ ;;; Γ ,,, Ξ ⊢ ↑^#|Ξ| : Γ.
Proof using Type.
  intro hw.
  assert (hn : forall x decl, nth_error Γ x = Some decl ->
    nth_error (Γ ,,, Ξ) (#|Ξ| + x) = Some decl).
  { intros x decl hx. rw nth_error_app_ge; [lia|]. replace (#|Ξ| + x - #|Ξ|) with x by lia. exact hx. }
  split.
  - intros x decl hx. unfold shiftk.
    eapply meta_conv; [exact (type_Rel Σ _ _ _ hw (hn _ _ hx))|].
    sigma. apply inst_ext. intro k. cbn. unfold shift, shiftk, ren. f_equal; lia.
  - intros x decl hx b hb. left. exists (#|Ξ| + x), decl.
    split; [reflexivity|]. split; [exact (hn _ _ hx)|]. rw hb. cbn. split.
    + f_equal. sigma. apply inst_ext. intro k. cbn. unfold shift, shiftk, ren. f_equal; lia.
    + sigma. apply inst_ext. intro k. cbn. unfold shift, shiftk, ren. f_equal; lia.
Qed.

Lemma well_subst_tail {Γ d σ Δ} :
  Σ ;;; Δ ⊢ σ : Γ ,, d -> Σ ;;; Δ ⊢ (↑ ∘s σ) : Γ.
Proof using Type.
  intros [ht hu]. split.
  - intros x decl hn. specialize (ht (S x) decl hn).
    sigma in ht. sigma. exact ht.
  - intros x decl hn b hb.
    specialize (hu (S x) decl hn b hb).
    sigma in hu. sigma. exact hu.
Qed.

Lemma well_subst_def_conv {Γ Δ na sd b A σ} :
  wf_local Σ (Γ ,, vdef na sd b A) -> wf_local Σ Δ ->
  Σ ;;; Δ ⊢ σ : Γ ,, vdef na sd b A ->
  cumulSpec0 typing Σ Δ Conv (σ 0) b.[↑ ∘s σ] A.[↑ ∘s σ].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hΔ hσ.
  assert (hc : cumulSpec0 typing Σ (Γ ,, vdef na sd b A) Conv (tRel 0)
    (lift0 1 b) (lift0 1 A)).
  { eapply cumul_rel with (decl := vdef na sd b A); [exact hw|reflexivity|reflexivity]. }
  pose proof (hh := cumulSpec0_inst hΔ hσ (wf_local_closed_context hw) hc).
  sigma in hh. exact hh.
Qed.

Lemma proof_context_substitutions {Γ Ξ Δ σ τ} :
  assumptions_prop Ξ -> wf_local Σ (Γ ,,, Ξ) -> wf_local Σ Δ ->
  Σ ;;; Δ ⊢ σ : Γ ,,, Ξ -> Σ ;;; Δ ⊢ τ : Γ ,,, Ξ ->
  (forall x, #|Ξ| <= x -> σ x = τ x) ->
  conv_subst (Σ := Σ) (Γ ,,, Ξ) (Γ ,,, Ξ) σ τ Δ Δ.
Proof using wfΣ gc gcc positivity_stable.
  induction Ξ as [|[na [b|] A sd] Ξ ih] in σ, τ |- *;
    intros hp hw hΔ hσ hτ heq.
  - refine {| cs_wf := hΔ; cs_wf' := hΔ; cs_srcwf := hw;
              cs_left := hσ; cs_right := hτ;
              cs_cc := cumul_ctx_pb_refl hΔ; cs_src := cumul_ctx_pb_refl hw |}.
    intros x decl hn. rw -(heq x ltac:(cbn; lia)).
    apply cumul_Refl. exact (hσ.1 x decl hn).
  - pose proof (hw0 := (All_local_env_tip hw).1).
    pose proof (hj := (All_local_env_tip hw).2).
    pose proof (Forall_inv hp) as hd. pose proof (Forall_inv_tail hp) as hp0.
    pose proof (hσ0 := well_subst_tail hσ).
    pose proof (hτ0 := well_subst_tail hτ).
    assert (heq0 : forall x, #|Ξ| <= x -> (↑ ∘s σ) x = (↑ ∘s τ) x).
    { intros x hx. cbn. apply heq. cbn. lia. }
    pose proof (hconv := ih _ _ hp0 hw0 hΔ hσ0 hτ0 heq0).
    pose proof (hA := unlift_TypUniv hj).
    pose proof (hb := unlift_TermTyp hj).
    pose proof (hAσ := type_inst hΔ hσ0 hA).
    pose proof (hAc := typing_subst_congr hA _ _ _ _ _ hconv).
    pose proof (hbc := typing_subst_congr hb _ _ _ _ _ hconv).
    pose proof (hσb := well_subst_def_conv hw hΔ hσ).
    pose proof (hτb := well_subst_def_conv hw hΔ hτ).
    refine {| cs_wf := hΔ; cs_wf' := hΔ; cs_srcwf := hw;
              cs_left := hσ; cs_right := hτ;
              cs_cc := cumul_ctx_pb_refl hΔ; cs_src := cumul_ctx_pb_refl hw |}.
    intros [|x] decl hn.
    + cbn in hn. injection hn as <-. cbn. sigma.
      eapply cumul_Trans; [exact (wf_local_closed_context hΔ)|exact hσb|].
      eapply cumul_Trans; [exact (wf_local_closed_context hΔ)|exact hbc|].
      eapply cumul_Cumul; [apply cumul_Sym; exact hτb|exact hAσ|].
      apply cumul_Sym. exact hAc.
    + pose proof (hc := cs_conv _ _ _ _ _ _ hconv x decl hn). sigma in hc. sigma. exact hc.
  - pose proof (hw0 := (All_local_env_tip hw).1).
    pose proof (hj := (All_local_env_tip hw).2).
    pose proof (Forall_inv hp) as hd. pose proof (Forall_inv_tail hp) as hp0.
    assert (hsd : sd = sSProp) by exact (hd eq_refl). subst sd.
    pose proof (hσ0 := well_subst_tail hσ).
    pose proof (hτ0 := well_subst_tail hτ).
    assert (heq0 : forall x, #|Ξ| <= x -> (↑ ∘s σ) x = (↑ ∘s τ) x).
    { intros x hx. cbn. apply heq. cbn. lia. }
    pose proof (hconv := ih _ _ hp0 hw0 hΔ hσ0 hτ0 heq0).
    pose proof (hA := unlift_TypUniv hj).
    pose proof (hAσ := type_inst hΔ hσ0 hA).
    pose proof (hAc := typing_subst_congr hA _ _ _ _ _ hconv).
    pose proof (ha := hσ.1 0 _ eq_refl).
    pose proof (ha' := hτ.1 0 _ eq_refl).
    cbn in ha, ha'. sigma in ha. sigma in ha'.
    assert (ha'' : Σ ;;; Δ |- τ 0 : A.[↑ ∘s σ]).
    { eapply type_Cumul; [exact ha'|exact hAσ|]. apply cumul_Sym. exact hAc. }
    refine {| cs_wf := hΔ; cs_wf' := hΔ; cs_srcwf := hw;
              cs_left := hσ; cs_right := hτ;
              cs_cc := cumul_ctx_pb_refl hΔ; cs_src := cumul_ctx_pb_refl hw |}.
    intros [|x] decl hn.
    + cbn in hn. injection hn as <-. cbn. sigma.
      eapply cumul_PI; [exact ha|exact ha''|].
      exists sSProp. split; [exact hAσ|reflexivity].
    + pose proof (hc := cs_conv _ _ _ _ _ _ hconv x decl hn). sigma in hc. sigma. exact hc.
Qed.

Lemma proof_context_constant {Γ Ξ s t T} :
  assumptions_prop Ξ -> subslet Σ Γ s Ξ ->
  Σ ;;; Γ ,,, Ξ |- t : T ->
  cumulSpec0 typing Σ (Γ ,,, Ξ) Conv
    (lift0 #|Ξ| (subst0 s t)) t (lift0 #|Ξ| (subst0 s T)).
Proof using wfΣ gc gcc positivity_stable.
  intros hp hs ht.
  pose proof (hw := typing_wf_local ht).
  pose proof (hwΓ := (All_local_env_app_inv hw).1).
  pose proof (hsl := subslet_well_subst (Δ := []) hs hwΓ).
  assert (hsl0 : Σ ;;; Γ ⊢ s ⋅n ids : Γ ,,, Ξ).
  { eapply well_subst_ext; [exact hsl|]. now rw Upn_0. }
  pose proof (hlift := well_subst_shift hw).
  pose proof (hleft := well_subst_compose_annotated hw hsl0 hlift).
  pose proof (hright := well_subst_identity hw).
  assert (heq : forall x, #|Ξ| <= x -> ((s ⋅n ids) ∘s ↑^#|Ξ|) x = ids x).
  { intros x hx. unfold subst_compose.
    rw subst_consn_ge; [now rw (subslet_length hs)|].
    rw (subslet_length hs). cbn. unfold shiftk, ids. f_equal. lia. }
  pose proof (hc := proof_context_substitutions hp hw hw hleft hright heq).
  pose proof (he := typing_subst_congr ht _ _ _ _ _ hc).
  rw -!inst_assoc -!subst0_inst -!lift0_inst subst_ids in he. exact he.
Qed.

Lemma proof_context_constant_weaken {Γ Ξ Δ s t T} :
  assumptions_prop Ξ -> subslet Σ Γ s Ξ ->
  wf_local Σ (Γ ,,, Ξ ,,, Δ) -> Σ ;;; Γ ,,, Ξ |- t : T ->
  cumulSpec0 typing Σ (Γ ,,, Ξ ,,, Δ) Conv
    (lift0 (#|Ξ| + #|Δ|) (subst0 s t)) (lift0 #|Δ| t)
    (lift0 (#|Ξ| + #|Δ|) (subst0 s T)).
Proof using wfΣ gc gcc positivity_stable.
  intros hp hs hw ht.
  pose proof (hc := proof_context_constant hp hs ht).
  pose proof (hh := cumulSpec0_inst hw (well_subst_shift hw)
    (wf_local_closed_context (typing_wf_local ht)) hc).
  rw -!lift0_inst in hh.
  rw !simpl_lift in hh; try lia.
  now rw Nat.add_comm.
Qed.

Lemma proof_context_variable {Γ Ξ pre rest na sd A s} :
  Ξ = pre ++ vass na sd A :: rest ->
  assumptions_prop rest -> subslet Σ Γ s rest ->
  wf_local Σ (Γ ,,, Ξ) -> Σ ;;; Γ ,,, rest |- A : tSort sd ->
  Σ ;;; Γ ,,, Ξ |- tRel #|pre| : lift0 #|Ξ| (subst0 s A).
Proof using wfΣ gc gcc positivity_stable.
  intros he hp hs hw hA.
  assert (hw' : wf_local Σ (Γ ,,, rest ,,, (pre ++ [vass na sd A]))).
  { replace (Γ ,,, rest ,,, (pre ++ [vass na sd A])) with (Γ ,,, Ξ); [exact hw|].
    rw he /app_context -!app_assoc. reflexivity. }
  pose proof (hc := proof_context_constant_weaken hp hs hw' hA).
  change (cumulSpec0 typing Σ (Γ ,,, rest ,,, (pre ++ [vass na sd A])) Conv
    (lift0 (#|rest| + #|pre ++ [vass na sd A]|) (subst0 s A))
    (lift0 #|pre ++ [vass na sd A]| A) (tSort sd)) in hc.
  replace (Γ ,,, rest ,,, (pre ++ [vass na sd A])) with (Γ ,,, Ξ) in hc
    by (rw he /app_context -!app_assoc; reflexivity).
  rw length_app /= in hc.
  assert (hlen : #|Ξ| = #|rest| + (#|pre| + 1)) by (rw he length_app /=; lia).
  rw -hlen in hc.
  assert (hX : Σ ;;; Γ |- subst0 s A : tSort sd)
    by exact (substitution (Δ := []) hs hA).
  eapply type_Cumul.
  - exact (type_Rel Σ _ #|pre| (vass na sd A) hw ltac:(
      rw /app_context he nth_error_app_lt; [rw length_app /=; lia|];
      rw nth_error_app_ge; [lia|]; now rw Nat.sub_diag)).
  - exact (weakening Σ Γ Ξ _ _ wfΣ hw hX).
  - replace (S #|pre|) with (#|pre| + 1) by lia. now apply cumul_Sym.
Qed.

End ProofSubstitution.

End AbstractPositivity.

Set Default Goal Selector "!".
