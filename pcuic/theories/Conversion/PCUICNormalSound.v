(* Distributed under the terms of the MIT license. *)
(** Established cases and transport lemmas for deep comparison soundness. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICConversionBoundary PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus
  PCUICWeakeningTyp PCUICCtxInst PCUICAnnotatedProjection
  PCUICProjectionConversion PCUICRenameDef PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation PCUICIrrelevantIota
  PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardObligations PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

(** These existing proofs concern the typing-certified relation.
    Computational normalization is defined independently in [PCUICDeepNormal]. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.PCUIC.Conversion Require Import PCUICIndCommutation PCUICIndMovable.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Chains weaken: each step weakens, and the sortings of the lift steps
    weaken to the same sorts. *)
Lemma chain_weakening {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Γ' Γ'' X Z} :
  wf_local Σ (Γ ,,, Γ'') ->
  Chain Σ (Γ ,,, Γ') X Z ->
  Chain Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
    (lift #|Γ''| #|Γ'| X) (lift #|Γ''| #|Γ'| Z).
Proof.
  intros hw ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (weakening_convSpec0 (wfΣ := wfΣ) hw
      (typing_closed_context (conv_typing wfΣ _  _ _ _ st).1) st).
  - pose proof (weakening_typing (wfΣ := wfΣ) hw h) as h'. cbn [lift] in h'.
    cbn [lift] in IH. exact (chain_raise h' w l IH).
  - pose proof (weakening_typing (wfΣ := wfΣ) hw h) as h'. cbn [lift] in h'.
    cbn [lift]. exact (chain_lower h' w l IH).
Qed.

Lemma chain_weakening_0 {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Γ' X Z} :
  wf_local Σ (Γ ,,, Γ') ->
  Chain Σ Γ X Z ->
  Chain Σ (Γ ,,, Γ') (lift0 #|Γ'| X) (lift0 #|Γ'| Z).
Proof.
  intros hw ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (weakening_convSpec0_0 (wfΣ := wfΣ) hw
      (typing_closed_context (conv_typing wfΣ _  _ _ _ st).1) st).
  - pose proof (weakening Σ Γ Γ' _ _ wfΣ hw h) as h'. cbn [lift] in h'.
    cbn [lift] in IH. exact (chain_raise h' w l IH).
  - pose proof (weakening Σ Γ Γ' _ _ wfΣ hw h) as h'. cbn [lift] in h'.
    cbn [lift]. exact (chain_lower h' w l IH).
Qed.

(** Contexts whose declarations differ by a chain (vass) or a conversion
    are related by a transport of well-formedness, typing and conversion
    that also holds under any extension [Θ].  Domains compared up to lifts
    (ruling of note 37) need the chain case. *)
Lemma normal_chain_swap_ids {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Θ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  Σ ;;; (Γ ,, vass na s A ,,, Θ) ⊢ ids : (Γ ,, vass na' s' A' ,,, Θ).
Proof.
  intros hw ch.
  assert (hsame : forall x decl, x <> #|Θ| ->
    nth_error (Γ ,, vass na' s' A' ,,, Θ) x = Some decl ->
    nth_error (Γ ,, vass na s A ,,, Θ) x = Some decl).
  { intros x decl hne hn. destruct (Nat.lt_ge_cases x #|Θ|) as [lt|ge].
    - unfold app_context in *. rw (nth_error_app1 _ _ lt) in hn. rw (nth_error_app1 _ _ lt). exact hn.
    - unfold app_context in *. rw (nth_error_app2 _ _ ge) in hn. rw (nth_error_app2 _ _ ge).
      destruct (x - #|Θ|) eqn:e; [lia|exact hn]. }
  split.
  - intros x decl hn. rw subst_ids.
    destruct (Nat.eq_dec x #|Θ|) as [->|hne].
    + unfold app_context in hn. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag in hn. cbn in hn. noconf hn.
      assert (hn0 : nth_error (Γ ,, vass na s A ,,, Θ) #|Θ| = Some (vass na s A)).
      { unfold app_context. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag. reflexivity. }
      pose proof (type_Rel Σ _ _ _ hw hn0) as hR. cbn in hR.
      assert (hw' : wf_local Σ (Γ ,,, (Θ ++ [vass na s A]))).
      { unfold app_context. rw -app_assoc. exact hw. }
      pose proof (chain_weakening_0 wfΣ hw' ch) as ch'.
      unfold app_context in ch'. rw -app_assoc length_app Nat.add_1_r in ch'. cbn in ch'.
      exact (type_chain_with_sortings ch' (chain_target_sortings_of wfΣ ch') _ hR).
    + exact (type_Rel Σ _ _ _ hw (hsame _ _ hne hn)).
  - intros x decl hn b hb.
    destruct (Nat.eq_dec x #|Θ|) as [->|hne].
    + unfold app_context in hn. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag in hn. cbn in hn. noconf hn. discriminate hb.
    + left. exists x, decl.
      split; [reflexivity|]. split; [exact (hsame _ _ hne hn)|]. cbn. split.
      * rw hb. f_equal. sigma. reflexivity.
      * sigma. reflexivity.
Qed.

Definition normal_ctx_transport {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Δ Γ : context) : Type :=
  (forall Θ, wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ)) ×
  (forall Θ t T, typing Σ (Γ ,,, Θ) t T -> typing Σ (Δ ,,, Θ) t T) ×
  (forall Θ  t u T, convSpec0 typing Σ (Γ ,,, Θ)  t u T ->
     convSpec0 typing Σ (Δ ,,, Θ)  t u T).

Section CtxTransport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma normal_swap_typing {Γ Θ na na' s s' A A' t T} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  typing Σ (Γ ,, vass na' s' A' ,,, Θ) t T -> typing Σ (Γ ,, vass na s A ,,, Θ) t T.
Proof.
  intros hw ch ht.
  pose proof (type_inst (wfΣ := wfΣ) hw (normal_chain_swap_ids wfΣ hw ch) ht) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_swap_conv {Γ Θ na na' s s' A A'  t u T} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  convSpec0 typing Σ (Γ ,, vass na' s' A' ,,, Θ)  t u T ->
  convSpec0 typing Σ (Γ ,, vass na s A ,,, Θ)  t u T.
Proof.
  intros hw ch hc.
  pose proof (typing_wf_local (conv_typing wfΣ _  _ _ _ hc).1) as hwΓ.
  pose proof (convSpec0_inst (wfΣ := wfΣ) hw (normal_chain_swap_ids wfΣ hw ch)
    (wf_local_closed_context hwΓ) hc) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_swap_wf {Γ Θ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A) -> Chain Σ Γ A A' ->
  wf_local Σ (Γ ,, vass na' s' A' ,,, Θ) -> wf_local Σ (Γ ,, vass na s A ,,, Θ).
Proof.
  intros hw0 ch. induction Θ as [|d Θ IH]; intros hw; [exact hw0|].
  apply All_local_env_tip in hw as [hwΘ hj].
  pose proof (IH hwΘ) as hwΘ'.
  apply All_local_env_snoc; [exact hwΘ'|].
  eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (normal_swap_typing hwΘ' ch ht).
Qed.

Lemma normal_conv_ctx_app {Δ Γ Θ} :
  conv_ctx Σ Δ Γ -> wf_local Σ (Δ ,,, Θ) -> conv_ctx Σ (Δ ,,, Θ) (Γ ,,, Θ).
Proof.
  intros hc. induction Θ as [|d Θ IH]; intros hw; [exact hc|].
  apply All_local_env_tip in hw as [hwΘ hj].
  constructor; [exact (IH hwΘ)|].
  exact (conv_decls_refl hj).
Qed.


Lemma normal_ctx_transport_refl {Γ} : normal_ctx_transport Σ Γ Γ.
Proof. split; [|split]; intros *; auto. Qed.

Lemma normal_ctx_transport_trans {Δ Ξ Γ} : normal_ctx_transport Σ Δ Ξ -> normal_ctx_transport Σ Ξ Γ -> normal_ctx_transport Σ Δ Γ.
Proof.
  intros [w1 [t1 c1]] [w2 [t2 c2]]. split; [|split]; intros *; auto.
Qed.

Lemma normal_snoc_app (Γ : context) d Θ : Γ ,, d ,,, Θ = Γ ,,, (Θ ++ [d]).
Proof. unfold app_context. now rw -app_assoc. Qed.

Lemma normal_ctx_transport_snoc {Δ Γ d} : normal_ctx_transport Σ Δ Γ -> normal_ctx_transport Σ (Δ ,, d) (Γ ,, d).
Proof.
  intros [w [t c]]. split; [|split]; intros *; rw !normal_snoc_app; auto.
Qed.

Lemma normal_ctx_transport_conv_ctx {Δ Γ} :
  conv_ctx Σ Δ Γ -> wf_local Σ Δ -> normal_ctx_transport Σ Δ Γ.
Proof.
  intros hc hwΔ0.
  assert (hw : forall Θ, wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ)).
  { induction Θ as [|d Θ IH]; intros hwΓ.
    - exact hwΔ0.
    - apply All_local_env_tip in hwΓ as [hwΘ hj].
      pose proof (IH hwΘ) as hwΘ'.
      apply All_local_env_snoc; [exact hwΘ'|].
      eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (context_conversion_typing (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΘ') hwΘ' ht). }
  split; [exact hw|split]; intros *.
  - intros ht. pose proof (hw _ (typing_wf_local ht)) as hwΔ.
    exact (context_conversion_typing (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΔ) hwΔ ht).
  - intros h. pose proof (hw _ (typing_wf_local (conv_typing wfΣ _  _ _ _ h).1)) as hwΔ.
    exact (context_conversion_convSpec0 (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΔ) hwΔ h).
Qed.

Lemma normal_ctx_transport_vass_chain {Γ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A) -> Chain Σ Γ A A' ->
  normal_ctx_transport Σ (Γ ,, vass na s A) (Γ ,, vass na' s' A').
Proof.
  intros hw0 ch. split; [|split]; intros *.
  - exact (normal_swap_wf hw0 ch).
  - intros ht. exact (normal_swap_typing (normal_swap_wf hw0 ch (typing_wf_local ht)) ch ht).
  - intros h. exact (normal_swap_conv (normal_swap_wf hw0 ch (typing_wf_local (conv_typing wfΣ _  _ _ _ h).1)) ch h).
Qed.

End CtxTransport.

(** Identity substitutions only inspect declaration types and bodies.  The
    stored sort is checked by [wf_local] in the target context. *)
Definition normal_ctx_data_eq (Γ Δ : context) : Type :=
  All2 (fun d d' => decl_type d = decl_type d' ×
    decl_body d = decl_body d') Γ Δ.

Lemma normal_ctx_data_eq_refl {Γ} : normal_ctx_data_eq Γ Γ.
Proof.
  induction Γ as [|d Γ ih]; constructor; [split; reflexivity|exact ih].
Qed.

Lemma normal_ctx_data_eq_snoc {Γ Δ d d'} :
  normal_ctx_data_eq Γ Δ ->
  decl_type d = decl_type d' -> decl_body d = decl_body d' ->
  normal_ctx_data_eq (Γ ,, d) (Δ ,, d').
Proof. intros h ht hb. constructor; [exact (ht, hb)|exact h]. Qed.

Lemma normal_ctx_data_eq_identity {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ Δ} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ -> Σ ;;; Δ ⊢ ids : Γ.
Proof.
  intros he hw. split.
  - intros x decl hn. rw subst_ids.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht _]]].
    rw ht. exact (type_Rel Σ Δ x decl' hw hn').
  - intros x decl hn b hb.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht hbody]]].
    rw hbody in hb.
    left. exists x, decl'.
    split; [reflexivity|]. split; [exact hn'|]. cbn. split.
    + rw hb. f_equal. sigma. reflexivity.
    + rw ht. sigma. reflexivity.
Qed.

Lemma normal_ctx_data_eq_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ t T -> typing Σ Δ t T.
Proof.
  intros he hw ht.
  pose proof (type_inst hw (normal_ctx_data_eq_identity he hw) ht) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_ctx_data_eq_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ  t u T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  convSpec0 typing Σ Γ  t u T ->
  convSpec0 typing Σ Δ  t u T.
Proof.
  intros he hw hc.
  pose proof (typing_wf_local (conv_typing wfΣ _  _ _ _ hc).1) as hwΓ.
  pose proof (convSpec0_inst hw (normal_ctx_data_eq_identity he hw)
    (wf_local_closed_context hwΓ) hc) as h.
  now rw !subst_ids in h.
Qed.

(** The move transports well-formedness, typing and conversion from the
    right context to the left one, under any extension.  Context conversion
    provides it, and so does a chain between the types of two assumptions,
    which is what domains compared up to lifts give (note 37). *)
(** Two moved contexts also have their assumptions at the same positions,
    which the transports alone do not record. *)
Definition normal_ctx_shape (Δ Γ : context) : Type :=
  All2 (fun d d' => decl_body d = None <-> decl_body d' = None) Δ Γ.

Definition normal_ctx_move {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Δ Γ : context) : Type :=
  normal_ctx_transport Σ Δ Γ × normal_ctx_transport Σ Γ Δ × wf_local Σ Δ ×
  normal_ctx_shape Δ Γ.

Lemma normal_ctx_shape_refl Γ : normal_ctx_shape Γ Γ.
Proof. apply All2_refl. intro d. reflexivity. Qed.

Lemma normal_ctx_move_refl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_move Σ Γ Γ.
Proof.
  intro h.
  exact (normal_ctx_transport_refl, (normal_ctx_transport_refl, (h, normal_ctx_shape_refl Γ))).
Qed.

Lemma normal_ctx_move_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ t A} :
  normal_ctx_move Σ Δ Γ -> typing Σ Γ t A -> typing Σ Δ t A.
Proof.
  intros [[_ [ht _]] _] h. exact (ht [] t A h).
Qed.

Lemma normal_ctx_move_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ  t u A} :
  normal_ctx_move Σ Δ Γ ->
  convSpec0 typing Σ Γ  t u A ->
  convSpec0 typing Σ Δ  t u A.
Proof.
  intros [[_ [_ hc]] _] h. exact (hc []  t u A h).
Qed.

(** An assumption step along a chain of declaration types, at any sorts. *)
Lemma normal_ctx_move_vass_chain {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ na na' s s' A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  wf_local Σ (Γ ,, vass na s A) ->
  Chain Σ Δ A' A ->
  normal_ctx_move Σ (Δ ,, vass na' s' A') (Γ ,, vass na s A).
Proof.
  intros [hm [hr [hw hs]]] hw' hwΓ ch.
  split; [|split; [|split; [exact hw'|constructor; [reflexivity|exact hs]]]].
  - eapply normal_ctx_transport_trans;
      [exact (normal_ctx_transport_vass_chain wfΣ (na' := na) (s' := s) hw' ch)|].
    exact (normal_ctx_transport_snoc hm).
  - pose proof (hm.1 [vass na s A] hwΓ) as hwΔ. cbn in hwΔ.
    eapply normal_ctx_transport_trans; [exact (normal_ctx_transport_snoc hr)|].
    exact (normal_ctx_transport_vass_chain wfΣ hwΔ (chain_sym ch)).
Qed.

Lemma normal_ctx_move_vass {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ na na' s A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vass na' s A') ->
  wf_local Σ (Γ ,, vass na s A) ->
  eq_binder_annot na' na ->
  convSpec0 typing Σ Δ  A' A (tSort s) ->
  typing Σ Δ A (tSort s) ->
  normal_ctx_move Σ (Δ ,, vass na' s A') (Γ ,, vass na s A).
Proof.
  intros hm hw' hwΓ _ hAA' _.
  exact (normal_ctx_move_vass_chain wfΣ hm hw' hwΓ (chain_cons (existT _ s hAA') (chain_nil _ _ _))).
Qed.

(** The same step for a let declaration.  Its body is only required to be
    convertible, not identical, which is what a comparison of two contexts
    computed from different parameters provides. *)
Lemma normal_ctx_move_vdef {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ na na' s b b' A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vdef na' s b' A') ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  eq_binder_annot na' na ->
  convSpec0 typing Σ Δ  b' b A' ->
  convSpec0 typing Σ Δ  A' A (tSort s) ->
  typing Σ Δ A (tSort s) ->
  normal_ctx_move Σ (Δ ,, vdef na' s b' A') (Γ ,, vdef na s b A).
Proof.
  intros [hm [hr [hw hs]]] hw' hwΓ e hbb' hAA' hA.
  assert (conv : conv_ctx Σ (Δ ,, vdef na' s b' A') (Δ ,, vdef na s b A)).
  { constructor; [exact (conv_ctx_refl hw)|].
    eapply all_decls_alpha_vdef; [exact e|apply eq_sort_refl| |].
    + split; [exact hbb'|exact (conv_typing wfΣ _  _ _ _ hbb').2].
    + split; [exact hAA'|exact hA]. }
  split; [|split; [|split; [exact hw'|constructor; [cbn; split; discriminate|exact hs]]]].
  - eapply normal_ctx_transport_trans; [|exact (normal_ctx_transport_snoc hm)].
    exact (normal_ctx_transport_conv_ctx wfΣ conv hw').
  - pose proof (hm.1 [vdef na s b A] hwΓ) as hwΔ. cbn in hwΔ.
    eapply normal_ctx_transport_trans; [exact (normal_ctx_transport_snoc hr)|].
    exact (normal_ctx_transport_conv_ctx wfΣ (conv_ctx_sym hw' hwΔ conv) hwΔ).
Qed.

(** [Ξ] has the declaration types of the right context and the stored sorts
    of the left one.  It lets context conversion handle changed domains while
    identity substitution handles changed sort annotations. *)
Definition normal_ctx_bridge {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Γ Δ : context) : Type :=
  ∑ Ξ, normal_ctx_move Σ Γ Ξ ×
    normal_ctx_data_eq Δ Ξ × wf_local Σ Ξ.

Lemma normal_ctx_bridge_refl {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_bridge Σ Γ Γ.
Proof.
  intro hw. exists Γ.
  exact (normal_ctx_move_refl hw, (normal_ctx_data_eq_refl, hw)).
Qed.

Lemma normal_ctx_bridge_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_bridge Σ Γ Δ -> typing Σ Δ t T -> typing Σ Γ t T.
Proof.
  intros [Ξ [hm [he hw]]] ht.
  apply (normal_ctx_move_typing wfΣ hm).
  exact (normal_ctx_data_eq_typing wfΣ he hw ht).
Qed.

Lemma normal_ctx_bridge_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ  t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  convSpec0 typing Σ Δ  t u T ->
  convSpec0 typing Σ Γ  t u T.
Proof.
  intros [Ξ [hm [he hw]]] hc.
  apply (normal_ctx_move_conv wfΣ hm).
  exact (normal_ctx_data_eq_conv wfΣ he hw hc).
Qed.

Definition DeepTypeContextComparisonAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    normal_form_eqb Σ n m = true ->
    convSpec0 typing Σ Γ  A B (tSort S).

Definition DeepNormalContextComparisonAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Δ u m B mA s' ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.

(** Comparison of type forms up to lifts relates the two types by a chain
    in the left context. *)
Definition DeepTypeElContextComparisonAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    normal_type_el_eqb Σ S n S' m = true ->
    Chain Σ Γ A B.

(** The form of that comparison the induction builds: the two sorts lie above
    a common one, and lifting both types to any sort above the two makes them
    convertible there.  The chain follows by raising, stepping and lowering. *)
Definition DeepTypeElUpperAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    normal_type_el_eqb Σ S n S' m = true ->
    (∑ c, leq_sort (global_ext_constraints Σ) c S ×
      leq_sort (global_ext_constraints Σ) c S') ×
    (forall U, wf_sort Σ U ->
      leq_sort (global_ext_constraints Σ) S U ->
      leq_sort (global_ext_constraints Σ) S' U ->
      convSpec0 typing Σ Γ  (tUp S U A) (tUp S' U B) (tSort U)).

(** What a type form supplies: its strict comparison and the one up to
    lifts. *)
Definition DeepTypeBothAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  DeepTypeContextComparisonAt Σ n × DeepTypeElUpperAt Σ n.

(** Two sorts above a common sort admit their join as an upper bound: the
    sort order never crosses between the kinds of sorts. *)
Lemma leq_sort_sup_of_common ϕ c S S' :
  leq_sort ϕ c S -> leq_sort ϕ c S' ->
  leq_sort ϕ S (Sort.sup S S') × leq_sort ϕ S' (Sort.sup S S').
Proof.
  intros h h'.
  destruct c, S, S'; try (cbn in h; contradiction); try (cbn in h'; contradiction).
  all: try (split; exact I).
  split; [exact (leq_universe_sup_l ϕ _ _)|exact (leq_universe_sup_r ϕ _ _)].
Qed.

(** Two types convertible after lifting to a common upper sort are chain
    related: raise the left, step, lower the right. *)
Lemma chain_of_upper {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ A B S S' U :
  typing Σ Γ A (tSort S) -> typing Σ Γ B (tSort S') ->
  wf_sort Σ U ->
  leq_sort (global_ext_constraints Σ) S U ->
  leq_sort (global_ext_constraints Σ) S' U ->
  convSpec0 typing Σ Γ  (tUp S U A) (tUp S' U B) (tSort U) ->
  Chain Σ Γ A B.
Proof.
  intros hA hB wU lS lS' c.
  apply (chain_raise hA wU lS).
  apply (chain_cons (existT _ U c)).
  apply (chain_lower hB wU lS').
  apply chain_nil.
Qed.

Definition DeepNeutralContextComparisonAt {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ t u A B s s' m,
    normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s ->
    deep_neutral Σ Δ u m B s' ->
    normal_form_eqb Σ n m = true ->
    convSpec0 typing Σ Γ  t u A.

Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ _ _ _
  | nfCase _ _ _ _ _ _ _ _ _ _ _
  | nfProj _ _ _ _ _ | nfFix _ _ _ => true
  | _ => false
  end.

(** Normal forms of primitive values. *)
Definition prim_nf (n : normal_form) : bool :=
  match n with
  | nfPrimInt _ | nfPrimFloat _ | nfPrimString _ | nfPrimArray _ _ _ _ => true
  | _ => false
  end.

Ltac nf_up_inj :=
  repeat match goal with
    | H : nf_up _ _ _ = nfUp _ _ _ |- _ => apply nf_up_nfUp_inv in H as [[? [? ?]] _]; subst
    | H : nfUp _ _ _ = nf_up _ _ _ |- _ => symmetry in H end.

Lemma neutral_nf_nf_up s s' n : neutral_nf (nf_up s s' n) = false.
Proof. destruct n; reflexivity. Qed.

Definition neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_neutral_nf {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : neutral_nf_property j.
Proof. induction h; cbn [neutral_nf_property neutral_nf] in *; auto. Qed.

Lemma neutral_nf_eqb phi n m :
  neutral_nf n = true -> normal_form_eqb phi n m = true ->
  neutral_nf m = true.
Proof. destruct n, m; cbn [neutral_nf normal_form_eqb]; congruence. Qed.

Definition normal_sort_index_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_eqb Σ si (Sort.super s) = true
  | _ => unit
  end.

Lemma normal_derivation_sort_index {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_sort_index_property Σ j.
Proof.
  induction h; cbn [normal_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso; match goal with hn : certified_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ hn) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
Qed.

Fixpoint read_normal_instance (n : normal_form) : option Instance.t :=
  match n with
  | nfNil => Some []
  | nfCons (nfUniverse u) ns =>
      option_map (cons u) (read_normal_instance ns)
  | _ => None
  end.

Lemma read_normal_instance_encode u :
  read_normal_instance (normal_instance u) = Some u.
Proof. induction u; cbn; now rw ?IHu. Qed.

Lemma read_normal_instance_decode n u :
  read_normal_instance n = Some u -> n = normal_instance u.
Proof.
  induction n in u |- *; cbn; try discriminate.
  - intros e. inversion e. reflexivity.
  - destruct n1; cbn; try discriminate.
    destruct (read_normal_instance n2) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. cbn. f_equal. now apply IHn2.
Qed.

Definition normal_const_origin {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ _ (nfConst c ns) _
  | nj_type_whnf Γ _ (nfConst c ns) _
  | nj_neutral Γ _ (nfConst c ns) _ _ =>
      forall u, read_normal_instance ns = Some u ->
        ∑ decl, declared_constant Σ c decl ×
          typing Σ Γ (tConst c u) decl.(cst_type)@[u]
  | _ => unit
  end.

Lemma normal_derivation_const_origin {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_const_origin Σ j.
Proof.
  induction h; cbn [normal_const_origin] in *; try exact tt;
    try assumption.
  all: try (intros u eu; destruct nA; cbn in *; try discriminate eu;
    try exact tt).
  - intros u' eu. rw read_normal_instance_encode in eu.
    inversion eu; subst u'. exists decl. split; assumption.
  - destruct nA; exact tt.
Qed.

Definition normal_atom (n : normal_form) : option term :=
  match n with
  | nfSort s => Some (tSort s)
  | nfRel i => Some (tRel i)
  | nfConst c ns => option_map (tConst c) (read_normal_instance ns)
  | _ => None
  end.

Lemma normal_atom_nf_up s s' n : normal_atom (nf_up s s' n) = None.
Proof. destruct n; reflexivity. Qed.

Lemma normal_instance_eqb_spec phi u v :
  normal_form_eqb phi (normal_instance u) (normal_instance v) = true <->
  cmp_universe_instance (eq_universe phi) u v.
Proof.
  induction u as [|u us IH] in v |- *; destruct v as [|v vs]; cbn;
    try (split; intro h; [discriminate|inversion h]).
  - split; [intro; constructor|intro; reflexivity].
  - rw andb_true_iff normal_universe_eqb_spec IH.
    split; [intros [h hs]; now constructor|intro h; inversion h; auto].
Qed.

Definition neutral_atom_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ => forall a, normal_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_neutral_atom {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : neutral_atom_property j.
Proof.
  induction h; cbn [neutral_atom_property normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  - intros a ea. now inversion ea.
  - rw read_normal_instance_encode. intros a ea. now inversion ea.
  - exact IHh.
  - exact IHh1.
Qed.

Definition normal_atom_sound {cf : checker_flags} {gc : GuardChecker} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) × convSpec0 typing Σ Γ  A A' (tSort s)
  | nj_red_term Γ t t' A _ =>
      typing Σ Γ t A × convSpec0 typing Σ Γ  t t' A
  | nj_type Γ A n s | nj_type_whnf Γ A n s =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a (tSort s) × convSpec0 typing Σ Γ  A a (tSort s)
  | nj_normal Γ t n A _ _ | nj_normal_whnf Γ t n A _ _
  | nj_neutral Γ t n A _ =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a A × convSpec0 typing Σ Γ  t a A
  | _ => unit
  end.

(** A comparison may be read at any type its left side has: the two types are
    joined by the uniqueness of a term's type, and the comparison travels
    along that join.  A neutral case needs this twice, once for its scrutinee,
    whose comparison arrives at the type the walk assigned it rather than at
    the inductive it is eliminated at, and once for the node itself, whose
    congruence concludes at the result type rather than at the type the
    derivation records. *)
Lemma conversion_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ  t u A B} :
  convSpec0 typing Σ Γ  t u A -> typing Σ Γ t B ->
  convSpec0 typing Σ Γ  t u B.
Proof.
  intros h htB.
  exact (conversion_along_conv_path Γ  t u A B
    (typing_unique_path wfΣ Γ t A B (conv_typing wfΣ _  _ _ _ h).1 htB) h).
Qed.

(** A constant node's declaration and the declaredness of the instance it
    records, read off its typing. *)
Lemma inversion_Const_parts {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ cst ui T} :
  Σ ;;; Γ |- tConst cst ui : T ->
  ∑ decl, declared_constant Σ cst decl
          × consistent_instance_ext Σ decl.(cst_universes) ui.
Proof.
  intro h. depind h; [eexists; split; eassumption|eauto..].
Qed.

Section AtomicSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma sort_eqb_conv {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  convSpec0 typing Σ Γ  (tSort s) (tSort s')
    (tSort (Sort.super s')).
Proof.
  intros wfΓ ws ws' e.
  apply conv_Sort; [exact wfΓ|exact ws|exact ws'|].
  now apply normal_sort_eqb_spec.
Qed.

Lemma conv_retype_sort_eqb {Γ  t u s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  convSpec0 typing Σ Γ  t u (tSort s') ->
  convSpec0 typing Σ Γ  t u (tSort s).
Proof.
  intros wfΓ ws ws' e h.
  eapply conv_Conv; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma typing_retype_sort_eqb {Γ t s s'} :
  wf_sort Σ s -> normal_sort_eqb Σ s s' = true ->
  typing Σ Γ t (tSort s') -> typing Σ Γ t (tSort s).
Proof.
  intros ws e h.
  pose proof (typing_wf_local h) as wfΓ.
  pose proof (typing_wf_sort wfΣ h) as ws'.
  eapply type_Conv; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma normal_ctx_bridge_vass_at {Γ Δ Ξ na na' s s' A A'} :
  normal_ctx_move Σ Γ Ξ -> normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort s) ->
  normal_sort_eqb Σ s s' = true ->
  (normal_ctx_move Σ (Γ ,, vass na s A) (Ξ ,, vass na' s A') ×
   normal_ctx_data_eq (Δ ,, vass na' s' A') (Ξ ,, vass na' s A') ×
   wf_local Σ (Ξ ,, vass na' s A'))%type.
Proof.
  intros hm he hwΞ hwL hwR er cA es.
  pose proof (All_local_env_tip hwL).2 as hjL.
  pose proof (All_local_env_tip hwR).2 as hjR.
  pose proof (typing_wf_sort wfΣ (conv_boundary_vass_typ hjL)) as ws.
  destruct hjR as [_ [sr [hR [[eqsr hr]]]]].
  cbn in eqsr. subst sr.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hR) as hRΞ.
  pose proof (typing_retype_sort_eqb ws es hRΞ) as hRΞs.
  assert (hr' : isSortRel s na'.(binder_relevance)).
  { eapply leq_relevance; [|exact hr].
    apply eq_leq_sort. symmetry. now apply normal_sort_eqb_spec. }
  cbn in hjL, hR, hr, ws, hRΞs.
  assert (hjΞ : lift_typing typing Σ Ξ (j_vass_s na' A' s)).
  { split; [exact tt|].
    exists s. exact (hRΞs, (box (conj eq_refl hr'))). }
  assert (hwΞ' : wf_local Σ (Ξ ,, vass na' s A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. exact hjΞ. }
  split; [|split].
  - eapply (normal_ctx_move_vass wfΣ); [exact hm|exact hwL|exact hwΞ'|exact er|exact cA|].
    exact (conv_typing wfΣ _  _ _ _ cA).2.
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_ctx_bridge_vass {Γ Δ na na' s s' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort s) ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ (Γ ,, vass na s A) (Δ ,, vass na' s' A').
Proof.
  intros [Ξ [hm [he hwΞ]]] hwL hwR er cA es.
  exists (Ξ ,, vass na' s A').
  exact (normal_ctx_bridge_vass_at hm he hwΞ hwL hwR er cA es).
Qed.

(** An assumption step whose two types are only chain related, as domains
    compared up to lifts are (note 37).  [Ξ] then takes the right declaration
    with its own sort. *)
Lemma normal_ctx_bridge_vass_chain_at {Γ Δ Ξ na na' s s' A A'} :
  normal_ctx_move Σ Γ Ξ -> normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  Chain Σ Γ A A' ->
  (normal_ctx_move Σ (Γ ,, vass na s A) (Ξ ,, vass na' s' A') ×
   normal_ctx_data_eq (Δ ,, vass na' s' A') (Ξ ,, vass na' s' A') ×
   wf_local Σ (Ξ ,, vass na' s' A'))%type.
Proof.
  intros hm he hwΞ hwL hwR ch.
  pose proof (All_local_env_tip hwR).2 as hjR.
  destruct hjR as [_ [sr [hR [[eqsr hr]]]]].
  cbn in eqsr. subst sr.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hR) as hRΞ.
  cbn in hR, hr, hRΞ.
  assert (hwΞ' : wf_local Σ (Ξ ,, vass na' s' A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. split; [exact tt|]. exists s'. exact (hRΞ, (box (conj eq_refl hr))). }
  split; [|split].
  - exact (normal_ctx_move_vass_chain wfΣ hm hwL hwΞ' ch).
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_ctx_bridge_vass_chain {Γ Δ na na' s s' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  Chain Σ Γ A A' ->
  normal_ctx_bridge Σ (Γ ,, vass na s A) (Δ ,, vass na' s' A').
Proof.
  intros [Ξ [hm [he hwΞ]]] hwL hwR ch.
  exists (Ξ ,, vass na' s' A').
  exact (normal_ctx_bridge_vass_chain_at hm he hwΞ hwL hwR ch).
Qed.

(** The same bridge step for a let declaration.  The two bodies are only
    compared, which is what two contexts computed from compared parameters
    provide. *)
Lemma normal_ctx_bridge_vdef_at {Γ Δ Ξ na na' s s' b b' A A'} :
  normal_ctx_move Σ Γ Ξ -> normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  wf_local Σ (Δ ,, vdef na' s' b' A') ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort s) ->
  convSpec0 typing Σ Γ  b b' A ->
  normal_sort_eqb Σ s s' = true ->
  (normal_ctx_move Σ (Γ ,, vdef na s b A) (Ξ ,, vdef na' s b' A') ×
   normal_ctx_data_eq (Δ ,, vdef na' s' b' A') (Ξ ,, vdef na' s b' A') ×
   wf_local Σ (Ξ ,, vdef na' s b' A'))%type.
Proof.
  intros hm he hwΞ hwL hwR er cA cb es.
  pose proof (All_local_env_tip hwL).2 as hjL.
  pose proof (All_local_env_tip hwR).2 as hjR.
  cbn in hjL, hjR.
  destruct hjL as [htL [sL [hAL [[esL hrL]]]]].
  destruct hjR as [htR [sR [hAR [[esR hrR]]]]].
  cbn in esL, esR, hrL, hrR. subst sL sR.
  cbn in htL, hAL, htR, hAR.
  pose proof (typing_wf_sort wfΣ hAL) as ws.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hAR) as hARΞ.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ htR) as htRΞ.
  pose proof (typing_retype_sort_eqb ws es hARΞ) as hARΞs.
  assert (hr' : isSortRel s na'.(binder_relevance)).
  { eapply leq_relevance; [|exact hrR].
    apply eq_leq_sort. symmetry. now apply normal_sort_eqb_spec. }
  assert (hwΞ' : wf_local Σ (Ξ ,, vdef na' s b' A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. split; [exact htRΞ|].
    exists s. exact (hARΞs, (box (conj eq_refl hr'))). }
  split; [|split].
  - exact (normal_ctx_move_vdef wfΣ hm hwL hwΞ' er cb cA
      (conv_typing wfΣ _  _ _ _ cA).2).
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_conversion_retype_sort {Γ t u s s'} :
  typing Σ Γ t (tSort s) ->
  convSpec0 typing Σ Γ  t u (tSort s') ->
  convSpec0 typing Σ Γ  t u (tSort s).
Proof.
  intros ht hc.
  pose proof (conv_typing wfΣ _  _ _ _ hc).1 as ht'.
  exact (conversion_along_conv_path Γ  t u
    (tSort s') (tSort s) (typing_unique_path wfΣ Γ t _ _ ht' ht) hc).
Qed.

Lemma normal_conversion_retype {Γ t u T T'} :
  typing Σ Γ t T ->
  convSpec0 typing Σ Γ  t u T' ->
  convSpec0 typing Σ Γ  t u T.
Proof.
  intros ht hc.
  pose proof (conv_typing wfΣ _  _ _ _ hc).1 as ht'.
  exact (conversion_along_conv_path Γ  t u
    T' T (typing_unique_path wfΣ Γ t _ _ ht' ht) hc).
Qed.

Lemma normal_product_components_conv
    {Γ na na' sA sB A A' B B' S} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort sA) ->
  convSpec0 typing Σ (Γ ,, vass na sA A)  B B' (tSort sB) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  convSpec0 typing Σ Γ
    (tProd na sA sB A B) (tProd na' sA sB A' B') (tSort S).
Proof.
  intros hj hprod hBty e cA cB eS.
  pose proof (type_Prod Σ Γ na A B sA sB hj hBty) as hcanonical.
  pose proof (typing_wf_sort wfΣ hprod) as wS.
  pose proof (typing_wf_sort wfΣ hcanonical) as wCanonical.
  eapply conv_retype_sort_eqb; [exact (typing_wf_local hprod)|exact wS|
    exact wCanonical|exact eS|].
  eapply conv_Prod;
    [exact e|apply eq_sort_refl|exact (typing_wf_sort wfΣ (unlift_TypUniv hj))
    |apply eq_sort_refl|exact (typing_wf_sort wfΣ hBty)
    |exact hj|exact cA|exact cB].
Qed.

(** A product node's binder judgement, read off its typing: the codomain is
    typed in the context the binder opens, and that context's own well
    formedness carries the declaration the judgement is. *)
Lemma prod_binder_judgement {Γ na sA sB A B T} :
  typing Σ Γ (tProd na sA sB A B) T ->
  lift_typing typing Σ Γ (j_vass_s na A sA).
Proof.
  intro h.
  exact (All_local_env_tip (typing_wf_local (inversion_Prod_codom h))).2.
Qed.

(** After component congruence has produced a product with the left sorts, the
    stored sorts are changed to the right ones.  This is the product's OWN
    congruence with the subterms unchanged: [conv_Prod] compares the two
    stored sorts and the binder annotation, and reflexivity does for the
    domain and the codomain.  The congruence concludes at the product's
    computed sort, and [conversion_retype] carries it to the one the
    derivation records. *)
Lemma normal_product_annotation_alpha
    {Γ na na' sA sA' sB sB' A B S} :
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A B) (tSort S) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  convSpec0 typing Σ Γ
    (tProd na sA sB A B) (tProd na' sA' sB' A B) (tSort S).
Proof.
  intros ht hu e eA eB.
  pose proof (hj := prod_binder_judgement ht).
  pose proof (hB := inversion_Prod_codom ht).
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (hj' := prod_binder_judgement hu).
  pose proof (hB' := inversion_Prod_codom hu).
  eapply (conversion_retype wfΣ); [|exact ht].
  eapply conv_Prod.
  - exact e.
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ (conv_boundary_vass_typ hj')).
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ hB').
  - exact hj.
  - exact (conv_Refl typing Σ Γ  A (tSort sA) hA).
  - exact (conv_Refl typing Σ _  B (tSort sB) hB).
Qed.

Lemma normal_product_comparison_from_components
    {Γ na na' sA sA' sB sB' A A' B B' S S'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort S') ->
  typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
  eq_binder_annot na na' ->
  convSpec0 typing Σ Γ  A A' (tSort sA) ->
  convSpec0 typing Σ (Γ ,, vass na sA A)  B B' (tSort sB) ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sA' sB') = true ->
  convSpec0 typing Σ Γ
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S).
Proof.
  intros hj hLeft hRight hB e cA cB eA eB eS eS'.
  pose proof (normal_product_components_conv hj hLeft hB e cA cB eS) as hMid.
  pose proof (conv_typing wfΣ _  _ _ _ hMid).2 as hMidTyped.
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eS|].
    eapply normal_sort_eqb_trans.
    - exact (normal_sort_eqb_product Σ _ _ _ _ eA eB).
    - now apply normal_sort_eqb_sym. }
  pose proof (typing_retype_sort_eqb (typing_wf_sort wfΣ hLeft)
    eSS' hRight) as hRightTyped.
  eapply conv_Trans; [exact (typing_closed_context hLeft)|exact hMid|].
  exact (normal_product_annotation_alpha hMidTyped hRightTyped eq_refl eA eB).
Qed.

Lemma normal_ind_comparison_from_args
    {Γ i u v args args' mdecl idecl S} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  convSpec0 typing Σ Γ  (tInd i u args) (tInd i v args') (tSort S).
Proof.
  intros hw hd cu cv ht eS ei ea.
  pose proof (conv_Ind typing Σ Γ  i u v args args' mdecl idecl
    hw hd cu cv ei ea) as hc.
  pose proof (conv_typing wfΣ _  _ _ _ hc).1 as hCanonical.
  eapply conv_retype_sort_eqb; [exact hw|
    exact (typing_wf_sort wfΣ ht)|exact (typing_wf_sort wfΣ hCanonical)|
    exact eS|exact hc].
Qed.

Lemma normal_derivation_atom_sound j (h : certified_derivation Σ j) :
  normal_atom_sound Σ j.
Proof.
  induction h; cbn [normal_atom_sound normal_atom] in *;
    rw ?normal_atom_nf_up;
    try exact tt; try (intros ? ?; discriminate).
  all: try (split; assumption).
  all: try (intros atom eAtom; inversion eAtom; subst;
    split; [assumption|now apply conv_Refl]).
  all: try assumption.
  - intros a ea. destruct (IHh2 a ea) as [ha hc]. split; [exact ha|].
    eapply conv_Trans; [exact (typing_closed_context IHh1.1)|exact IHh1.2|exact hc].
  - intros a ea.
    pose proof (normal_derivation_neutral_atom Σ _ h2 a ea) as ->.
    split; [exact t|now apply conv_Refl].
  - intros a ea. destruct (IHh3 a ea) as [ha hc]. split.
    + eapply type_Conv; [exact ha|exact IHh1.1|].
      now apply conv_Sym.
    + eapply conv_Conv; [|exact IHh1.1|now apply conv_Sym].
      eapply conv_Trans; [exact (typing_closed_context IHh2.1)|exact IHh2.2|exact hc].
  - intros a ea.
    pose proof (normal_derivation_neutral_atom Σ _ h2 a ea) as ->.
    split; [exact t0|now apply conv_Refl].
  - intros a ea. inversion ea; subst.
    assert (hr : typing Σ Γ (tRel i) (lift0 (S i) decl.(decl_type))).
    { apply type_Rel; [exact (typing_wf_local t)|exact e]. }
    split; [exact hr|now apply conv_Refl].
  - rw read_normal_instance_encode. intros a ea. inversion ea; subst.
    split; [exact t|now apply conv_Refl].
  - intros a ea. destruct (IHh a ea) as [ha hc].
    split; [eapply type_Lower|eapply conv_Lower]; eassumption.
  - intros a ea. destruct (IHh1 a ea) as [ha hc]. split.
    + eapply type_Conv; [exact ha|exact t0|exact IHh2.2].
    + eapply conv_Conv; [exact hc|exact t0|exact IHh2.2].
  - intros a ea. destruct (IHh2 a ea) as [ha hc].
    match goal with hU : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
      destruct (inversion_tUp hU) as (hA & _ & _) end.
    split; [eapply type_Raise|eapply conv_Raise]; eassumption.
Qed.

Lemma deep_type_atom_sound Γ A n s a :
  deep_type Σ Γ A n s -> normal_atom n = Some a ->
  typing Σ Γ a (tSort s) × convSpec0 typing Σ Γ  A a (tSort s).
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma deep_normal_atom_sound Γ t n A nA s a :
  deep_normal Σ Γ t n A nA s -> normal_atom n = Some a ->
  typing Σ Γ a A × convSpec0 typing Σ Γ  t a A.
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma convSpec_sort_eq_at_type Γ t T (ht : typing Σ Γ t T) :
  forall s s', t = tSort s -> wf_sort Σ s' -> eq_sort Σ s s' ->
    convSpec0 typing Σ Γ  t (tSort s') T.
Proof.
  induction ht; intros sAtom sAtom' eAtom wAtom eqAtom;
    try discriminate eAtom.
  - inversion eAtom; subst sAtom.
    eapply conv_Conv with (A := tSort (Sort.super sAtom'))
      (s := Sort.super (Sort.super s)).
    + now apply conv_Sort.
    + apply type_Sort; [assumption|now apply wf_sort_super].
    + apply conv_Sort; [assumption|now apply wf_sort_super|now apply wf_sort_super|].
      apply compare_sort_super'. now symmetry.
  - eapply conv_Conv; [exact (IHht1 wfΣ _ _ eAtom wAtom eqAtom)|exact ht2|exact c].
  - eapply conv_Raise; [exact (IHht1 wfΣ _ _ eAtom wAtom eqAtom)|eassumption..].
  - eapply conv_Lower; [exact (IHht1 wfΣ _ _ eAtom wAtom eqAtom)|eassumption..].
Qed.

Lemma normal_atoms_eqb_sound Γ nA nB a b T :
  typing Σ Γ a T -> typing Σ Γ b T ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  convSpec0 typing Σ Γ  a b T.
Proof.
  intros ha hb ea eb he.
  destruct nA, nB; cbn [normal_atom] in ea, eb; try discriminate;
    inversion ea; inversion eb; subst; cbn [normal_form_eqb] in he;
    try discriminate.
  - apply Nat.eqb_eq in he. subst. now apply conv_Refl.
  - apply normal_sort_eqb_spec in he.
    eapply convSpec_sort_eq_at_type; [exact ha|reflexivity| |exact he].
    exact (conv_boundary_Sort_wf hb).
  - apply andb_true_iff in he as [hname hinst].
    apply eqb_eq in hname. subst name0.
    destruct (read_normal_instance nA) as [u|] eqn:eu;
      cbn in ea; try discriminate.
    destruct (read_normal_instance nB) as [v|] eqn:ev;
      cbn in eb; try discriminate.
    inversion ea; inversion eb; subst a b.
    pose proof (read_normal_instance_decode nA u eu) as ->.
    pose proof (read_normal_instance_decode nB v ev) as ->.
    apply normal_instance_eqb_spec in hinst.
    (* a constant node at two equal instances: its own congruence *)
    destruct (inversion_Const_parts ha) as (decl & hdecl & cu).
    destruct (inversion_Const_parts hb) as (decl' & hdecl' & cv).
    assert (decl' = decl) as ->.
    { pose proof (hg := hdecl). pose proof (hg' := hdecl').
      unshelve eapply declared_constant_to_gen in hg; tea.
      unshelve eapply declared_constant_to_gen in hg'; tea.
      exact (declared_constant_inj _ _ hg' hg). }
    eapply (conversion_retype wfΣ); [|exact ha].
    eapply conv_Const;
      [exact (typing_wf_local ha)|exact hdecl|exact cu|exact cv|exact hinst].
Qed.

End AtomicSoundness.

Definition normalization_proof_sound {cf : checker_flags} {gc : GuardChecker} Σ j : Type :=
  match j with
  | nj_normal Γ t n A _ _ => forall p, n = nfProof p ->
      typing Σ Γ t A × is_irrelevant typing Σ Γ A
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_proof_sound {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normalization_proof_sound Σ j.
Proof.
  induction h; cbn [normalization_proof_sound] in *; try exact tt;
    try (intros proofNF eProof; discriminate eProof); try assumption.
  all: try (intros proofNF eProof; destruct nA; discriminate eProof).
  - intros proofNF eProof. exfalso. exact (IHh3 proofNF eProof).
  - intros p ep. split; [exact t0|].
    exists sSProp. split; [exact (deep_type_has_type Σ Γ A nA sSProp h)|constructor; reflexivity].
Qed.

Definition normalization_proof_type {cf : checker_flags} {gc : GuardChecker} Σ j : Type :=
  match j with
  | nj_normal Γ _ n A _ _ => forall p, n = nfProof p ->
      deep_type Σ Γ A p sSProp
  | _ => unit
  end.

Lemma normal_derivation_proof_type {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normalization_proof_type Σ j.
Proof.
  induction h; cbn [normalization_proof_type] in *; try exact tt;
    try (intros p eqp; discriminate eqp).
  - intros p eqp. exfalso.
    exact ((normal_derivation_proof_sound Σ _ h3) p eqp).
  - intros p eqp. now inversion eqp; subst.
Qed.

Lemma normal_instance_eqb_shape phi u n :
  normal_form_eqb phi (normal_instance u) n = true ->
  ∑ v, n = normal_instance v.
Proof.
  induction u as [|x xs IH] in n |- *; destruct n;
    cbn [normal_instance normal_form_eqb]; try discriminate.
  - intro h. exists []. reflexivity.
  - destruct n1; cbn [normal_form_eqb]; try discriminate.
    intro he. apply andb_true_iff in he as [_ he].
    destruct (IH n2 he) as [vs ->]. exists (universe :: vs). reflexivity.
Qed.

Lemma normal_atom_eqb_shape phi n m a :
  normal_atom n = Some a -> normal_form_eqb phi n m = true ->
  ∑ b, normal_atom m = Some b.
Proof.
  destruct n, m; cbn [normal_atom normal_form_eqb];
    intros ha he; try discriminate.
  all: try (eexists; reflexivity).
  apply andb_true_iff in he as [_ he].
  destruct (read_normal_instance n) as [u|] eqn:eu;
    cbn in ha; try discriminate.
  pose proof (read_normal_instance_decode n u eu) as ->.
  destruct (normal_instance_eqb_shape phi u m he) as [v ->].
  exists (tConst name0 v). cbn [normal_atom]. now rw read_normal_instance_encode.
Qed.

Lemma deep_type_reduction_certificate {cf : checker_flags} {gc : GuardChecker} Σ Γ A n s :
  deep_type Σ Γ A n s ->
  ∑ B, deep_red_type Σ Γ A B s ×
    deep_type_whnf Σ Γ B n s.
Proof.
  intro h. unfold deep_type in h. depelim h.
  exists A'. split; assumption.
Qed.

Lemma deep_type_whnf_product_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ T r sa sb nA nB S :
  deep_type_whnf Σ Γ T (nfProd r sa sb nA nB) S ->
  ∑ na A B,
    T = tProd na sa sb A B ×
    na.(binder_relevance) = r ×
    typing Σ Γ (tProd na sa sb A B) (tSort S) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate; try nf_up_absurd.
  - injection H as hr hsa hsb hnA hnB.
    subst sa sb nA nB.
    exists na, A, B. repeat split; try reflexivity; try eassumption; congruence.
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

Lemma deep_type_whnf_ind_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ T i nu nargs S :
  deep_type_whnf Σ Γ T (nfInd i nu nargs) S ->
  ∑ u args mdecl idecl,
    T = tInd i u args × nu = normal_instance u ×
    declared_inductive Σ i mdecl idecl ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate; try nf_up_absurd.
  - injection H as hi hnu hnargs. subst.
    exists u, args, mdecl, idecl.
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact d|]. split; [exact t|]. split; [eassumption|exact h].
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

(** A weak-head type whose form is neutral is a neutral judgment, at an
    inferred type that is a sort up to lifts. *)
Lemma deep_type_whnf_neutral_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ T n S :
  neutral_nf n = true ->
  deep_type_whnf Σ Γ T n S ->
  ∑ A' U, deep_neutral Σ Γ T n A' U.
Proof.
  intros hn h. unfold deep_type_whnf in h.
  depelim h; cbn [neutral_nf] in hn; try discriminate hn.
  2:{ destruct nA; discriminate hn. }
  exists A', S0. assumption.
Qed.

Lemma normal_instance_injective u v :
  normal_instance u = normal_instance v -> u = v.
Proof.
  intro h. apply (f_equal read_normal_instance) in h.
  now rw !read_normal_instance_encode in h; inversion h.
Qed.

Lemma deep_type_ind_source {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ A i u nargs S :
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  ∑ args mdecl idecl,
    deep_red_type Σ Γ A (tInd i u args) S ×
    declared_inductive Σ i mdecl idecl ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ A _ S h) as [B [hr hw]].
  destruct (deep_type_whnf_ind_inv Γ B i (normal_instance u) nargs S hw)
    as [v [args [mdecl [idecl [-> [eu [hd [ht [e ha]]]]]]]]].
  apply normal_instance_injective in eu. subst v.
  exists args, mdecl, idecl.
  split; [exact hr|]. split; [exact hd|].
  split; [exact ht|]. split; [exact e|exact ha].
Qed.

Lemma typing_ind_origin {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  forall i u args, t = tInd i u args ->
    ∑ md id, declared_inductive Σ i md id ×
      consistent_instance_ext Σ md.(ind_universes) u.
Proof.
  induction h; intros i0 u0 args0 eqt; try discriminate eqt.
  all: try exact (IHh1 _ _ _ eqt).
  noconf eqt. exists mdecl, idecl. exact (d, c).
Qed.

Lemma typing_construct_origin {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  forall i k u args, t = tConstruct i k u args ->
    ∑ md id cd, declared_constructor Σ (i, k) md id cd ×
      consistent_instance_ext Σ md.(ind_universes) u.
Proof.
  induction h; intros i0 k0 u0 args0 eqt; try discriminate eqt.
  all: try exact (IHh1 _ _ _ _ eqt).
  noconf eqt. exists mdecl, idecl, cdecl. exact (d, c).
Qed.

Lemma deep_type_ind_source_consistent {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ A i u nargs S :
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  ∑ args mdecl idecl,
    deep_red_type Σ Γ A (tInd i u args) S ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h.
  destruct (deep_type_ind_source Γ A i u nargs S h)
    as [args [md [id [hr [hd [ht [e ha]]]]]]].
  destruct (typing_ind_origin ht i u args eq_refl)
    as [md' [id' [hd' cu]]].
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid].
  subst md' id'.
  exists args, md, id.
  split; [exact hr|]. split; [exact hd|].
  split; [exact cu|]. split; [exact ht|].
  split; [exact e|exact ha].
Qed.

Lemma deep_type_reduction_comparison_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ A A' B n m S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_type Σ Γ A A' S ->
  deep_type_whnf Σ Γ A' n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  (forall Δ0 X p R, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type_whnf Σ Δ0 X p R -> normal_form_eqb Σ n p = true ->
    convSpec0 typing Σ Γ  A' X (tSort S)) ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hRed hA' hB e hWhnf.
  unfold deep_type in hB. depelim hB.
  pose proof (hWhnf Δ A'0 m S' hm hB2 e) as cA'B'.
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [hAT cAA'].
  destruct (normal_derivation_atom_sound wfΣ _ hB1) as [_ cBB'].
  pose proof (normal_ctx_bridge_conv wfΣ hm cBB') as cBB'Γ.
  pose proof (conv_typing wfΣ _  _ _ _ cA'B').2 as hB'Γ.
  assert (cB'B : convSpec0 typing Σ Γ  A'0 B (tSort S'))
    by now apply conv_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'Γ cB'B) as cB'Br.
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.

Definition normal_args_nil_property
    (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ args _ n => args = [] -> n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_args_nil {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_args_nil_property j.
Proof.
  induction h; cbn [normal_args_nil_property] in *; try exact tt.
  - intro e. reflexivity.
  - intro e. discriminate e.
  - exact IHh.
Qed.

Lemma deep_args_nil_form {cf : checker_flags} {gc : GuardChecker} Σ Γ Δ n :
  deep_args Σ Γ [] Δ n -> n = nfNil.
Proof. intro h. exact (normal_derivation_args_nil Σ _ h eq_refl). Qed.

Definition normal_args_cons_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args _ n =>
      forall a rest, args = a :: rest ->
        ∑ na nrest A nA s Ξ,
          n = nfCons na nrest ×
          deep_type Σ Γ A nA s ×
          deep_normal Σ Γ a na A nA s ×
          deep_args Σ Γ rest Ξ nrest
  | _ => unit
  end.

Lemma normal_derivation_args_cons {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_args_cons_property Σ j.
Proof.
  induction h; cbn [normal_args_cons_property] in *; try exact tt.
  - intros a rest e. discriminate e.
  - intros a0 rest e. injection e as <- <-.
    exists na', nargs, A, nA, s, (subst_telescope [a] 0 Δ).
    split; [reflexivity|]. split; [exact h1|].
    split; [exact h2|exact h3].
  - exact IHh.
Qed.

Lemma deep_args_cons_inv {cf : checker_flags} {gc : GuardChecker} Σ Γ a rest Δ n :
  deep_args Σ Γ (a :: rest) Δ n ->
  ∑ na nrest A nA s Ξ,
    n = nfCons na nrest ×
    deep_type Σ Γ A nA s ×
    deep_normal Σ Γ a na A nA s ×
    deep_args Σ Γ rest Ξ nrest.
Proof. intro h. exact (normal_derivation_args_cons Σ _ h a rest eq_refl). Qed.

Lemma deep_normal_common_atom_context_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B n m nA mA sa sb atom T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Δ u m B mA sb ->
  normal_atom n = Some atom -> normal_atom m = Some atom ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros hm ht hu en em hT.
  destruct (deep_normal_atom_sound wfΣ Γ t n A nA sa atom ht en)
    as [hAtomA cta].
  destruct (deep_normal_atom_sound wfΣ Δ u m B mA sb atom hu em)
    as [hAtomB cua].
  pose proof (normal_ctx_bridge_typing wfΣ hm hAtomB) as hAtomBΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cua) as cuaΓ.
  pose proof (conv_typing wfΣ _  _ _ _ cta).1 as htA.
  pose proof (conversion_along_conv_path Γ  t atom A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (conv_typing wfΣ _  _ _ _ ctaT).2 as hAtomT.
  pose proof (conversion_along_conv_path Γ  u atom B T
    (typing_unique_path wfΣ Γ atom B T hAtomBΓ hAtomT) cuaΓ) as cuaT.
  eapply conv_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  now apply conv_Sym.
Qed.

Lemma deep_normal_rel_context_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B nA mA sa sb i j T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfRel i) A nA sa ->
  deep_normal Σ Δ u (nfRel j) B mA sb ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros hm ht hu e hT.
  cbn [normal_form_eqb] in e. apply Nat.eqb_eq in e. subst j.
  eapply (deep_normal_common_atom_context_retype wfΣ Γ Δ t u A B
    (nfRel i) (nfRel i) nA mA sa sb (tRel i) T);
    [exact hm|exact ht|exact hu|reflexivity|reflexivity|exact hT].
Qed.

Lemma deep_normal_sort_context_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B nA mA sa sb s s' T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfSort s) A nA sa ->
  deep_normal Σ Δ u (nfSort s') B mA sb ->
  normal_form_eqb Σ (nfSort s) (nfSort s') = true ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros hm ht hu e hT.
  destruct (deep_normal_atom_sound wfΣ Γ t (nfSort s) A nA sa
    (tSort s) ht eq_refl) as [hSortA cta].
  destruct (deep_normal_atom_sound wfΣ Δ u (nfSort s') B mA sb
    (tSort s') hu eq_refl) as [hSortB cua].
  pose proof (normal_ctx_bridge_typing wfΣ hm hSortB) as hSortBΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cua) as cuaΓ.
  pose proof (conv_typing wfΣ _  _ _ _ cta).1 as htA.
  pose proof (conversion_along_conv_path Γ  t (tSort s) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (conv_typing wfΣ _  _ _ _ ctaT).2 as hSortT.
  cbn [normal_form_eqb] in e. apply normal_sort_eqb_spec in e.
  pose proof (convSpec_sort_eq_at_type wfΣ Γ (tSort s) T hSortT
    s s' eq_refl (conv_boundary_Sort_wf hSortBΓ) e) as cSort.
  pose proof (conv_typing wfΣ _  _ _ _ cSort).2 as hSort'T.
  pose proof (conversion_along_conv_path Γ  u (tSort s') B T
    (typing_unique_path wfΣ Γ (tSort s') B T hSortBΓ hSort'T) cuaΓ)
    as cuaT.
  eapply conv_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply conv_Trans; [exact (typing_closed_context hT)|exact cSort|].
  now apply conv_Sym.
Qed.

Lemma deep_normal_const_context_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w A B nA mA sa sb c u v T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfConst c (normal_instance u)) A nA sa ->
  deep_normal Σ Δ w (nfConst c (normal_instance v)) B mA sb ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t w T.
Proof.
  intros hm ht hw e hT.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ ei].
  apply normal_instance_eqb_spec in ei.
  assert (eu : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (ev : normal_atom (nfConst c (normal_instance v)) = Some (tConst c v))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_normal_atom_sound wfΣ Γ t _ A nA sa (tConst c u) ht eu)
    as [hConstA cta].
  destruct (deep_normal_atom_sound wfΣ Δ w _ B mA sb (tConst c v) hw ev)
    as [hConstB cwb].
  destruct (conv_boundary_Const_consistent hConstA) as [declA [hdA cu]].
  destruct (conv_boundary_Const_consistent hConstB) as [declB [hdB cv]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_constant_to_gen in hdAg, hdBg; tea.
  pose proof (declared_constant_inj declA declB hdAg hdBg) as eqd.
  subst declB.
  pose proof (normal_ctx_bridge_typing wfΣ hm hConstB) as hConstBΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cwb) as cwbΓ.
  pose proof (conv_typing wfΣ _  _ _ _ cta).1 as htA.
  pose proof (conversion_along_conv_path Γ  t (tConst c u) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (conv_typing wfΣ _  _ _ _ ctaT).2 as hConstT.
  assert (cConst : convSpec0 typing Σ Γ
      (tConst c u) (tConst c v) declA.(cst_type)@[u]).
  { eapply conv_Const; [exact (typing_wf_local hConstT)|exact hdA|
      exact cu|exact cv|exact ei]. }
  pose proof (conversion_along_conv_path Γ  (tConst c u)
    (tConst c v) _ T
    (typing_unique_path wfΣ Γ (tConst c u) _ T
      (conv_typing wfΣ _  _ _ _ cConst).1 hConstT) cConst) as cConstT.
  pose proof (conv_typing wfΣ _  _ _ _ cConstT).2 as hConstVT.
  pose proof (conversion_along_conv_path Γ  w (tConst c v) B T
    (typing_unique_path wfΣ Γ (tConst c v) B T hConstBΓ hConstVT) cwbΓ)
    as cwbT.
  eapply conv_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply conv_Trans; [exact (typing_closed_context hT)|exact cConstT|].
  now apply conv_Sym.
Qed.

Theorem deep_normal_atomic_context_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w A B n m nA mA sa sb T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Δ w m B mA sb ->
  normal_form_eqb Σ n m = true ->
  (∑ atom, normal_atom n = Some atom) ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t w T.
Proof.
  intros hm ht hw e [atom ha] hT.
  destruct (normal_atom_eqb_shape Σ n m atom ha e) as [atom' hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - eapply (deep_normal_rel_context_retype wfΣ); eassumption.
  - eapply (deep_normal_sort_context_retype wfΣ); eassumption.
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_normal_const_context_retype wfΣ);
      [exact hm|exact ht|exact hw| |exact hT].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

(** Both sides of a comparison are first reduced to a weak head, each in its
    own context.  Once the two reducts are related at the left one's type, the
    typings carried by the reduction certificates move the conversion back to
    the sources and then to whatever type the caller holds. *)
Lemma deep_normal_context_conversion_of_reducts
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w t' w' TL TR T s s' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_red_term Σ Γ t t' TL s ->
  deep_red_term Σ Δ w w' TR s' ->
  convSpec0 typing Σ Γ  t' w' TL ->
  typing Σ Γ t T ->
  convSpec0 typing Σ Γ  t w T.
Proof.
  intros hm hrT hrW cMid hT.
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htTL cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwTR cW].
  pose proof (normal_ctx_bridge_conv wfΣ hm cW) as cWΓ.
  pose proof (conv_Trans typing Σ Γ  t t' w' TL
    (typing_closed_context htTL) cT cMid) as cTW'.
  pose proof (conv_typing wfΣ _  _ _ _ cTW').2 as hw'TL.
  pose proof (conv_typing wfΣ _  _ _ _ cWΓ).2 as hw'TR.
  pose proof (conversion_along_conv_path Γ  w w' TR TL
    (typing_unique_path wfΣ Γ w' TR TL hw'TR hw'TL) cWΓ) as cWTL.
  pose proof (conv_Trans typing Σ Γ  t w' w TL
    (typing_closed_context htTL) cTW'
    (conv_Sym typing Σ Γ  w w' TL cWTL)) as cTWTL.
  exact (conversion_along_conv_path Γ  t w TL T
    (typing_unique_path wfΣ Γ t TL T htTL hT) cTWTL).
Qed.

(** An argument of a spine is compared against its counterpart under the
    comparison soundness of its own normal form, so a spine may hold any form
    for which that is established rather than only atoms. *)
Fixpoint args_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail =>
      DeepNormalContextComparisonAt Σ head × args_comparison_sound Σ tail
  | _ => Empty_set
  end.

Definition normal_sound_arg_pair {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ Δ : context) (a b : term) : Type :=
  ∑ A B na nb nA nB sa sb,
    deep_normal Σ Γ a na A nA sa ×
    deep_normal Σ Δ b nb B nB sb ×
    normal_form_eqb Σ na nb = true ×
    DeepNormalContextComparisonAt Σ na.

Lemma deep_args_sound_pairwise {cf : checker_flags} {gc : GuardChecker}
    Σ Γ Δ args args' Ξ Ξ' n m :
  deep_args Σ Γ args Ξ n ->
  deep_args Σ Δ args' Ξ' m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args'.
Proof.
  induction args as [|a rest ih] in args', Ξ, Ξ', n, m |- *;
    intros hn hm e hat; destruct args' as [|b rest'].
  - constructor.
  - pose proof (deep_args_nil_form Σ Γ Ξ n hn) as ->.
    destruct (deep_args_cons_inv Σ Δ b rest' Ξ' m hm)
      as [nb [mb [B [mB [sb [Θ [-> _]]]]]]].
    discriminate e.
  - pose proof (deep_args_nil_form Σ Δ Ξ' m hm) as ->.
    destruct (deep_args_cons_inv Σ Γ a rest Ξ n hn)
      as [na [ma [A [nA [sa [Θ [-> _]]]]]]].
    discriminate e.
  - destruct (deep_args_cons_inv Σ Γ a rest Ξ n hn)
      as [na [nrest [A [nA [sa [Θ [-> [_ [ha hrest]]]]]]]]].
    destruct (deep_args_cons_inv Σ Δ b rest' Ξ' m hm)
      as [nb [mrest [B [nB [sb [Θ' [-> [_ [hb hrest']]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    cbn [args_comparison_sound] in hat. destruct hat as [hat hatrest].
    constructor.
    + exists A, B, na, nb, nA, nB, sa, sb.
      exact (ha, (hb, (eh, hat))).
    + exact (ih rest' Θ Θ' nrest mrest hrest hrest' et hatrest).
Qed.

Lemma normal_sound_arg_pair_sound {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ Δ a b T :
  normal_ctx_bridge Σ Γ Δ ->
  normal_sound_arg_pair Σ Γ Δ a b ->
  typing Σ Γ a T -> convSpec0 typing Σ Γ  a b T.
Proof.
  intros hm [A [B [na [nb [nA [nB [sa [sb [ha [hb [e hsound]]]]]]]]]]] hT.
  exact (hsound Γ Δ a b A B nb nA nB sa sb T hm ha hb e hT).
Qed.

(** The same walk, carrying the typing of both endpoints.  The subslet
    construction behind the projection rules needs the right instantiation to
    be typed, not only related to the left one. *)
(** A telescope walk, upgraded from typing to comparison by a pairwise
    relation.  Each pair is compared at the type the walk gives its left
    argument, so the relation is asked for at any such type. *)
(** A telescope walk crosses the bridge, since it is built from typings and
    nothing else.  The realignment of a record's expansion needs the RIGHT
    side's walk in the LEFT context. *)
Lemma normal_ctx_bridge_ctx_inst {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ args Ξ} :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Δ args Ξ ->
  ctx_inst (typing Σ) Γ args Ξ.
Proof.
  intros hm hc. induction hc.
  - constructor.
  - constructor; [exact (normal_ctx_bridge_typing wfΣ hm t0)|exact IHhc].
  - constructor. exact IHhc.
Qed.

Lemma conv_ctx_inst_of_conv_pairs {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ args args' Ξ :
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (fun a b => forall T, typing Σ Γ a T ->
    convSpec0 typing Σ Γ  a b T) args args' ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros hc hp. induction hc in args', hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + pose proof (c _ t0) as hconv.
      exact (hconv, (t0, (conv_typing wfΣ _  _ _ _ hconv).2)).
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

Lemma conv_ctx_inst_typed_of_sound_arg_pairs {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ args args' Ξ :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args' ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros hm hc hp. induction hc in args', hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + pose proof (normal_sound_arg_pair_sound Γ Δ i y t hm n t0) as hconv.
      exact (hconv, (t0, (conv_typing wfΣ _  _ _ _ hconv).2)).
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

Lemma conv_ctx_inst_of_sound_arg_pairs {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} Γ Δ args args' Ξ :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args' ->
  conv_ctx_inst (fun Γ t u T => convSpec0 typing Σ Γ  t u T)
    Γ args args' Ξ.
Proof.
  intros hm hc hp. induction hc in args', hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + eapply (normal_sound_arg_pair_sound Γ Δ); eassumption.
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

Lemma normal_constructor_args_sound {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ i k u v args args' mdecl idecl cdecl n m :
  wf_local Σ Γ ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) n ->
  deep_args Σ Δ args' (List.rev (cstr_telescope i mdecl cdecl v)) m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i mdecl cdecl u args).
Proof.
  intros hw hm hd cu cv ei ha hb en hat.
  apply normal_instance_eqb_spec in ei.
  eapply conv_Construct; [exact hw|exact hd|exact cu|exact cv|exact ei|].
  exact (conv_ctx_inst_of_sound_arg_pairs Γ Δ args args'
    (List.rev (cstr_telescope i mdecl cdecl u)) hm
    (normal_derivation_typing Σ _ ha)
    (deep_args_sound_pairwise Σ Γ Δ args args' _ _ n m ha hb en hat)).
Qed.

Theorem normal_constructor_args_retype {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ i k u v args args' mdecl idecl cdecl n m A :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  typing Σ Γ (tConstruct i k u args) A ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) n ->
  deep_args Σ Δ args' (List.rev (cstr_telescope i mdecl cdecl v)) m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  convSpec0 typing Σ Γ
    (tConstruct i k u args) (tConstruct i k v args') A.
Proof.
  intros hm hd cu cv ht ei ha hb en hat.
  pose proof (normal_constructor_args_sound wfΣ Γ Δ i k u v
    args args' mdecl idecl cdecl n m (typing_wf_local ht) hm
    hd cu cv ei ha hb en hat) as hc.
  pose proof (conv_typing wfΣ _  _ _ _ hc).1 as hCanonical.
  exact (conversion_along_conv_path Γ
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i mdecl cdecl u args) A
    (typing_unique_path wfΣ Γ _ _ _ hCanonical ht) hc).
Qed.

Lemma deep_type_rel_context_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B i j S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfRel i) S ->
  deep_type Σ Δ B (nfRel j) S' ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hA hB e. cbn [normal_form_eqb] in e.
  apply Nat.eqb_eq in e. subst j.
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tRel i) hA eq_refl)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tRel i) hB eq_refl)
    as [_ cb].
  pose proof (normal_ctx_bridge_conv wfΣ hm cb) as cbΓ.
  assert (cBsym : convSpec0 typing Σ Γ  (tRel i) B (tSort S'))
    by now apply conv_Sym.
  pose proof (normal_conversion_retype_sort wfΣ ha cBsym) as cbr.
  eapply conv_Trans; [exact (typing_closed_context ha)|exact ca|exact cbr].
Qed.

Lemma deep_type_sort_context_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B a b S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfSort a) S ->
  deep_type Σ Δ B (nfSort b) S' ->
  normal_form_eqb Σ (nfSort a) (nfSort b) = true ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hA hB eAB.
  pose proof (normal_derivation_sort_index Σ _ hA) as eA.
  pose proof (normal_derivation_sort_index Σ _ hB) as eB.
  cbn [normal_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super b) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    cbn [normal_form_eqb] in eAB.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tSort a) hA eq_refl)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tSort b) hB eq_refl)
    as [hb cb].
  pose proof (normal_ctx_bridge_typing wfΣ hm hb) as hbΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cb) as cbΓ.
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hbΓ) as wS'.
  pose proof (typing_retype_sort_eqb wfΣ wS eSS' hbΓ) as hb'.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort b)
    (tSort a) (tSort b) (tSort S) ha hb' eq_refl eq_refl eAB) as cab.
  eapply conv_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply conv_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply conv_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hbΓ) wS wS'
    eSS' cbΓ).
Qed.

Lemma deep_type_const_context_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B c u v S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfConst c (normal_instance u)) S ->
  deep_type Σ Δ B (nfConst c (normal_instance v)) S' ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hA hB e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ eInst].
  apply normal_instance_eqb_spec in eInst.
  destruct (normal_derivation_const_origin Σ _ hA u
    (read_normal_instance_encode u)) as [declA [dA hCanonA]].
  destruct (normal_derivation_const_origin Σ _ hB v
    (read_normal_instance_encode v)) as [declB [dB hCanonB]].
  pose proof dA as dAg. pose proof dB as dBg.
  unshelve eapply declared_constant_to_gen in dAg, dBg; tea.
  pose proof (declared_constant_inj declA declB dAg dBg) as heq.
  subst declB.
  pose proof (conv_boundary_Const_consistent hCanonA) as [declA' [dA' cu]].
  pose proof (conv_boundary_Const_consistent hCanonB) as [declB' [dB' cv]].
  assert (ea : declA' = declA).
  { unshelve eapply declared_constant_to_gen in dA'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  assert (eb : declB' = declA).
  { unshelve eapply declared_constant_to_gen in dB'; tea.
    unshelve eapply declared_constant_to_gen in dB; tea.
    eapply declared_constant_inj; eassumption. }
  subst declA' declB'.
  assert (eAtomA : normal_atom (nfConst c (normal_instance u)) =
    Some (tConst c u)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eAtomB : normal_atom (nfConst c (normal_instance v)) =
    Some (tConst c v)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tConst c u) hA eAtomA)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tConst c v) hB eAtomB)
    as [_ cb].
  pose proof (normal_ctx_bridge_conv wfΣ hm cb) as cbΓ.
  assert (hConst : convSpec0 typing Σ Γ  (tConst c u) (tConst c v)
    declA.(cst_type)@[u]).
  { eapply conv_Const; [exact (typing_wf_local ha)|exact dA|
      exact cu|exact cv|exact eInst]. }
  pose proof (conversion_along_conv_path Γ  (tConst c u) (tConst c v)
    _ (tSort S) (typing_unique_path wfΣ Γ (tConst c u) _ _ hCanonA ha)
    hConst) as hConstS.
  pose proof (conv_typing wfΣ _  _ _ _ hConstS).2 as hvS.
  assert (cBsym : convSpec0 typing Σ Γ  (tConst c v) B (tSort S'))
    by now apply conv_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hvS cBsym) as cbr.
  eapply conv_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply conv_Trans; [exact (typing_closed_context ha)|exact hConstS|exact cbr].
Qed.

Theorem deep_type_atomic_context_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  (∑ atom, normal_atom n = Some atom) ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hA hB e [atom ha].
  destruct (normal_atom_eqb_shape Σ n m atom ha e) as [atom' hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - eapply (deep_type_rel_context_comparison_sound wfΣ); eassumption.
  - eapply (deep_type_sort_context_comparison_sound wfΣ); eassumption.
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_type_const_context_comparison_sound wfΣ);
      [exact hm|exact hA|exact hB|].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Lemma normal_ind_context_reduction_comparison_from_args
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ A B i u v S S' md id args args'} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ i md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  deep_red_type Σ Γ A (tInd i u args) S ->
  deep_red_type Σ Δ B (tInd i v args') S' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  conv_ctx_inst (fun Γ t u T => convSpec0 typing Σ Γ  t u T)
    Γ args args' (List.rev (ind_telescope md id u)) ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hd cu cv eS hRedA hRedB ei ea.
  apply normal_instance_eqb_spec in ei.
  pose proof (normal_derivation_atom_sound wfΣ _ hRedA) as [hAT cAA'].
  pose proof (normal_derivation_atom_sound wfΣ _ hRedB) as [_ cBB'].
  pose proof (normal_ctx_bridge_conv wfΣ hm cBB') as cBB'Γ.
  pose proof (conv_typing wfΣ _  _ _ _ cAA').2 as hA'T.
  pose proof (normal_ind_comparison_from_args wfΣ
    (typing_wf_local hAT) hd cu cv hA'T eS ei ea) as cA'B'.
  pose proof (conv_typing wfΣ _  _ _ _ cA'B').2 as hB'T.
  assert (cB'B : convSpec0 typing Σ Γ  (tInd i v args') B (tSort S'))
    by now apply conv_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'T cB'B) as cB'Br.
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.

Theorem deep_type_ind_args_context_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B i u v n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfInd i (normal_instance u) n) S ->
  deep_type Σ Δ B (nfInd i (normal_instance v) m) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) n)
    (nfInd i (normal_instance v) m) = true ->
  args_comparison_sound Σ n ->
  convSpec0 typing Σ Γ  A B (tSort S).
Proof.
  intros hm hA hB e hat.
  destruct (deep_type_ind_source_consistent wfΣ Γ A i u n S hA)
    as [args [md [id [hrA [hdA [cu [_ [eS ha]]]]]]]].
  destruct (deep_type_ind_source_consistent wfΣ Δ B i v m S' hB)
    as [args' [md' [id' [hrB [hdB [cv [_ [_ hb]]]]]]]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdAg hdBg) as [hmd hid].
  subst md' id'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [_ eInst].
  pose proof (deep_args_sound_pairwise Σ Γ Δ args args'
    _ _ n m ha hb eArgs hat) as hp.
  pose proof (conv_ctx_inst_of_sound_arg_pairs Γ Δ
    args args' (List.rev (ind_telescope md id u)) hm
    (normal_derivation_typing Σ _ ha) hp) as ea.
  exact (normal_ind_context_reduction_comparison_from_args wfΣ
    hm hdA cu cv eS hrA hrB eInst ea).
Qed.

Lemma deep_normal_whnf_product_as_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ na sa sb Dom Cod S U nDom nCod :
  deep_normal_whnf Σ Γ (tProd na sa sb Dom Cod)
    (nfProd na.(binder_relevance) sa sb nDom nCod)
    (tSort S) (nfSort S) U ->
  deep_type_whnf Σ Γ (tProd na sa sb Dom Cod)
    (nfProd na.(binder_relevance) sa sb nDom nCod) S.
Proof.
  intro h. dependent destruction h; try discriminate; try nf_up_absurd.
  - inversion H; subst. eapply dn_type_prod; eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_whnf_ind_as_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ i u args S U nargs :
  deep_normal_whnf Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) nargs)
    (tSort S) (nfSort S) U ->
  deep_type_whnf Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) nargs) S.
Proof.
  intro h. dependent destruction h; try discriminate; try nf_up_absurd.
  - inversion H; subst. eapply dn_type_ind; eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_type_whnf_to_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ T n S :
  whnf Σ Γ T -> deep_type_whnf Σ Γ T n S ->
  deep_type Σ Γ T n S.
Proof.
  intros hw hn.
  eapply dn_type_red; [|exact hn].
  eapply dn_red_type.
  - exact (normal_derivation_type_sorting Σ _ hn).
  - apply dn_red_refl.
  - exact hw.
  - exact (conv_Refl typing Σ Γ  T (tSort S)
      (normal_derivation_type_sorting Σ _ hn)).
Qed.

(** [raises Σ Γ A B]: [B] is [A] under zero or more lifts, each step carrying
    the premises of [type_Raise].  A term normalized at a stuck lift
    ([dn_normal_at_up]) is normalized at the code below it, so the shape
    lemmas below read the type of a product, inductive or constructor node
    only up to [raises]. *)
Inductive raises {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
| raises_refl A : raises Σ Γ A A
| raises_up A B s s' :
    raises Σ Γ A B ->
    typing Σ Γ B (tSort s) -> wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    raises Σ Γ A (tUp s s' B).

Lemma raises_typing {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ A B t} :
  raises Σ Γ A B -> typing Σ Γ t A -> typing Σ Γ t B.
Proof.
  induction 1; intro h; [exact h|].
  eapply type_Raise; [exact (IHX h)|eassumption|eassumption|eassumption].
Qed.

Lemma raises_conv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ A B  t u} :
  raises Σ Γ A B ->
  convSpec0 typing Σ Γ  t u A -> convSpec0 typing Σ Γ  t u B.
Proof.
  induction 1; intro h; [exact h|].
  eapply conv_Raise; [exact (IHX h)|eassumption|eassumption|eassumption].
Qed.

(** The normal forms of introduction nodes, which no neutral rule builds. *)
Definition intro_nf (n : normal_form) : Prop :=
  match n with
  | nfProd _ _ _ _ _ | nfInd _ _ _ | nfConstruct _ _ _ _
  | nfLambda _ _ _ _ _ _ | nfUp _ _ _ | nfIndV _ _ _ _ => True
  | _ => False
  end.

Definition is_up (A : term) : bool :=
  match A with tUp _ _ _ => true | _ => false end.

Local Ltac prim_type_absurd H :=
  first [rewrite prim_type_equation_1 in H | rewrite prim_type_equation_2 in H
        | rewrite prim_type_equation_3 in H | rewrite prim_type_equation_4 in H | idtac];
  cbn zeta in H; discriminate H.

(** One [dn_normal_at_up] step: an introduction node at a lift is normalized
    at the code below it. *)
Lemma deep_normal_whnf_at_up_step {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t n s s' A nA S :
  deep_normal_whnf Σ Γ t n (tUp s s' A) nA S -> intro_nf n ->
  ∑ nA0, typing Σ Γ A (tSort s) × wf_sort Σ s' ×
    leq_sort (global_ext_constraints Σ) s s' ×
    deep_normal_whnf Σ Γ t n A nA0 s.
Proof.
  intros h hn. unfold deep_normal_whnf in h. depelim h; cbn in hn; try contradiction.
  all: try (cbn in *; contradiction).
  all: try (exfalso; match goal with H : _ = prim_type _ _ |- _ => prim_type_absurd H end).
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  match goal with hU : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
    destruct (inversion_tUp hU) as (hA & _ & _) end.
  eexists. split; [exact hA|]. split; [assumption|]. split; [assumption|].
  eassumption.
Qed.

(** All the [dn_normal_at_up] steps. *)
Lemma deep_normal_whnf_peel {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s -> intro_nf n ->
  ∑ A0 nA0 s0, raises Σ Γ A0 A ×
    deep_normal_whnf Σ Γ t n A0 nA0 s0 × is_up A0 = false.
Proof.
  intros h hn. induction A in nA, s, h |- *;
    try solve [eexists _, nA, s; split; [constructor|split; [exact h|reflexivity]]].
  destruct (deep_normal_whnf_at_up_step Σ _ _ _ _ _ _ _ _ h hn)
    as (nA1 & hA & ws & le & h1).
  destruct (IHA _ _ h1) as (Ar & nAr & sr & hr & h0 & e).
  exists Ar, nAr, sr. split; [|split; assumption].
  eapply raises_up; eassumption.
Qed.

Ltac peel_absurd :=
  match goal with hu : is_up (tUp _ _ _) = false |- _ => discriminate hu end.

Ltac neutral_intro_absurd :=
  match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end.

Lemma deep_normal_whnf_product_shape {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s r sa sb nDom nCod :
  deep_normal_whnf Σ Γ t (nfProd r sa sb nDom nCod) A nA s ->
  ∑ na Dom Cod S U,
    t = tProd na sa sb Dom Cod ×
    raises Σ Γ (tSort S) A ×
    na.(binder_relevance) = r ×
    deep_normal_whnf Σ Γ t (nfProd r sa sb nDom nCod) (tSort S) (nfSort S) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  injection H as hrel hsa hsb hnDom hnCod.
  subst. do 5 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [reflexivity|]. exact hw.
Qed.

Lemma deep_normal_product_reduction_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s r sa sb nDom nCod :
  deep_normal Σ Γ t (nfProd r sa sb nDom nCod) A nA s ->
  ∑ t' A' na Dom Cod S U,
    deep_red_type Σ Γ A A' s ×
    deep_red_term Σ Γ t t' A' s ×
    t' = tProd na sa sb Dom Cod ×
    na.(binder_relevance) = r ×
    raises Σ Γ (tSort S) A' ×
    deep_normal_whnf Σ Γ t'
      (nfProd r sa sb nDom nCod) (tSort S) (nfSort S) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_product_shape Σ Γ t' A' nA s
    r sa sb nDom nCod h3)
    as [na [Dom [Cod [S [U [et [hr [er hw]]]]]]]].
  subst t'.
  exists (tProd na sa sb Dom Cod), A', na, Dom, Cod, S, U.
  repeat split; try assumption; reflexivity.
Qed.

Lemma deep_normal_whnf_ind_shape {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s i u nargs :
  deep_normal_whnf Σ Γ t (nfInd i (normal_instance u) nargs) A nA s ->
  ∑ args S U,
    t = tInd i u args × raises Σ Γ (tSort S) A ×
    deep_normal_whnf Σ Γ t (nfInd i (normal_instance u) nargs)
      (tSort S) (nfSort S) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  injection H as hi hu' hnargs.
  apply normal_instance_injective in hu'.
  subst. do 3 eexists. split; [reflexivity|]. split; [eassumption|]. exact hw.
Qed.

Lemma deep_normal_whnf_construct_positive_shape {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s i k u nargs :
  k <> 0 ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md id cd,
    t = tConstruct i k u args ×
    declared_constructor Σ (i, k) md id cd ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) nargs.
Proof.
  intros hk h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  - injection H as hi hki hu' hnargs.
    apply normal_instance_injective in hu'. subst.
    do 4 eexists. split; [reflexivity|]. split; eassumption.
  - injection H as hi hki hu' hnargs. exfalso. exact (hk hki).
Qed.

Definition neutral_certificate_prop {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_normal_whnf Γ t n _ nA _ =>
      neutral_nf n = true ->
      ∑ A' nA' s',
        deep_neutral Σ Γ t n A' s' ×
        deep_type Σ Γ A' nA' s'
  | _ => unit
  end.

Lemma normal_derivation_neutral_certificate {cf : checker_flags} {gc : GuardChecker}
    Σ j (h : certified_derivation Σ j) : neutral_certificate_prop Σ j.
Proof.
  induction h; cbn [neutral_certificate_prop] in *;
    try exact tt;
    try (intro hn; rewrite ?neutral_nf_nf_up in hn; cbn [neutral_nf] in hn; discriminate hn).
  all: intro hn.
  - exists A', nA', s'. exact (h2, h3).
  - exact (IHh2 hn).
Qed.

Lemma deep_normal_whnf_neutral_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t n A nA s :
  neutral_nf n = true ->
  deep_normal_whnf Σ Γ t n A nA s ->
  ∑ A' nA' s',
    deep_neutral Σ Γ t n A' s' ×
    deep_type Σ Γ A' nA' s'.
Proof. intros hn h. exact (normal_derivation_neutral_certificate Σ _ h hn). Qed.

Lemma deep_normal_neutral_reduction_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t n A nA s :
  neutral_nf n = true ->
  deep_normal Σ Γ t n A nA s ->
  ∑ t' T A' nA' s',
    deep_red_term Σ Γ t t' T s ×
    deep_neutral Σ Γ t' n A' s' ×
    deep_type Σ Γ A' nA' s'.
Proof.
  intros hn h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_neutral_certificate Σ Γ t' n A' nA s hn h3)
    as [A'' [nA' [s' [hNeutral hType]]]].
  exists t', A', A'', nA', s'.
  exact (h2, (hNeutral, hType)).
Qed.

Lemma normal_derivation_neutral_app_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t r sa sb nf nA nB narg T s} :
  deep_neutral Σ Γ t (nfApp r sa sb nf nA nB narg) T s ->
  ∑ na A B f a S Tf,
    t = tApp na sa sb A B f a ×
    na.(binder_relevance) = r ×
    lift_typing typing Σ Γ (j_vass_s na A sa) ×
    (Σ ;;; Γ |- f : tProd na sa sb A B) ×
    deep_neutral Σ Γ f nf Tf S ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb ×
    deep_normal Σ Γ a narg A nA sa.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H as er esa esb enf enA enB enarg. subst.
  exists na, A, B, f, a, S, (tProd na' sA' sB' A' B').
  refine (eq_refl, (eq_refl, (l, (_, (h2, (h3, (h4, h5))))))).
  exact (neutral_app_function_typing l h2 h4 c).
Qed.

(** An application node's four premises, read off its typing. *)
Lemma inversion_App_parts {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ na sA sB A B f a T} :
  Σ ;;; Γ |- tApp na sA sB A B f a : T ->
  lift_typing typing Σ Γ (j_vass_s na A sA)
  × (Σ ;;; Γ ,, vass na sA A |- B : tSort sB)
  × (Σ ;;; Γ |- f : tProd na sA sB A B)
  × (Σ ;;; Γ |- a : A).
Proof.
  intro h. depind h; try solve [eauto].
Qed.

(** The application's own congruence with the subterms unchanged, as at the
    product: [conv_App] compares the two stored sorts and the binder
    annotation, and reflexivity does for the rest.  It concludes at the
    instantiated codomain, which [conversion_retype] carries to the recorded
    type. *)
Lemma normal_app_annotation_alpha {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ na na' sa sa' sb sb' A B f a T :
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A B f a) T ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  convSpec0 typing Σ Γ
    (tApp na sa sb A B f a) (tApp na' sa' sb' A B f a) T.
Proof.
  intros ht hu en ea eb.
  destruct (inversion_App_parts ht) as (hj & hB & hf & ha).
  destruct (inversion_App_parts hu) as (hj' & hB' & _ & _).
  eapply (conversion_retype wfΣ); [|exact ht].
  eapply conv_App.
  - exact en.
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ (conv_boundary_vass_typ hj')).
  - now apply normal_sort_eqb_spec.
  - exact (typing_wf_sort wfΣ hB').
  - exact hj.
  - exact (conv_Refl typing Σ Γ  A (tSort sa) (conv_boundary_vass_typ hj)).
  - exact (conv_Refl typing Σ _  B (tSort sb) hB).
  - exact (conv_Refl typing Σ Γ  f _ hf).
  - exact (conv_Refl typing Σ Γ  a A ha).
Qed.

Lemma normal_app_comparison_step_of_result_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b T :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  convSpec0 typing Σ Γ  A A' (tSort sa) ->
  convSpec0 typing Σ (Γ ,, vass na sa A)  B B' (tSort sb) ->
  convSpec0 typing Σ Γ  f g (tProd na sa sb A B) ->
  convSpec0 typing Σ Γ  a b A ->
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A' B' g b) (B'{0 := b}) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  convSpec0 typing Σ Γ
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T.
Proof.
  intros hj hB cA cB cF cArg ht hu en ea eb.
  pose proof (conv_typing wfΣ _  _ _ _ cArg) as [ha hb].
  pose proof (conv_boundary_subst0_cong hB cB ha hb cArg) as cRes.
  (* The congruence carries the binder annotation over, so the step already
     lands on the RIGHT name and only the two sorts are left to patch. *)
  pose proof (conv_App typing Σ Γ  na na' f g a b A A' B B' sa sa sb sb
    en (eq_sort_refl sa) (typing_wf_sort wfΣ (unlift_TypUniv hj))
    (eq_sort_refl sb) (typing_wf_sort wfΣ hB)
    hj cA cB cF cArg) as hStep.
  pose proof (conv_typing wfΣ _  _ _ _ hStep).1 as hCanonical.
  pose proof (typing_unique_path wfΣ Γ (tApp na sa sb A B f a)
    (B{0 := a}) T hCanonical ht) as hPath.
  pose proof (conversion_along_conv_path Γ
    (tApp na sa sb A B f a) (tApp na' sa sb A' B' g b)
    (B{0 := a}) T hPath hStep) as hStepT.
  pose proof (conv_typing wfΣ _  _ _ _ hStepT).2 as hMid.
  assert (huLeft : typing Σ Γ (tApp na' sa' sb' A' B' g b) (B{0 := a})).
  { eapply type_Conv; [exact hu|exact (conv_typing wfΣ _  _ _ _ cRes).1|].
    now apply conv_Sym. }
  pose proof (typing_along_conv_path Γ
    (tApp na' sa' sb' A' B' g b) (B{0 := a}) T hPath huLeft) as huT.
  pose proof (normal_app_annotation_alpha wfΣ Γ na' na' sa sa' sb sb'
    A' B' g b T hMid huT eq_refl ea eb) as hAlpha.
  eapply conv_Trans; [exact (typing_closed_context ht)|exact hStepT|exact hAlpha].
Qed.

Lemma normal_derivation_neutral_proj_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t p ni nparams sp nc T s} :
  deep_neutral Σ Γ t (nfProj p ni nparams sp nc) T s ->
  ∑ u params c md id cd pd sr nI nfield Tc src,
    t = tProj p u params sp c ×
    ni = normal_instance u ×
    declared_projection Σ p md id cd pd ×
    #|params| = md.(ind_npars) ×
    deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr ×
    deep_args Σ Γ params
      (List.rev (subst_instance u (ind_params md : context))) nparams ×
    (Σ ;;; Γ |- c : tInd p.(proj_ind) u params) ×
    deep_neutral Σ Γ c nc Tc src ×
    deep_type Σ Γ
      (subst0 (c :: List.rev params) pd.(proj_type)@[u]) nfield sp ×
    eq_sort Σ  (subst_instance_sort u pd.(proj_sort)) sp.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H as ep ei eparams es enc. subst.
  exists u, params, c, mdecl, idecl, cdecl, pdecl, sr, nI, nfield, (tInd p.(proj_ind) u' args), src.
  (* the rule also carries the instance's consistency, which this statement
     leaves out: its consumers read it off the scrutinee's typing *)
  refine (eq_refl, (eq_refl, (_, (_, (_, (_, (_, (_, (_, _))))))))); try eassumption.
  eapply neutral_proj_scrutinee_typing; eassumption.
Qed.

(** A projection's field type at the two instances the two nodes record.  This
    is [PCUICAnnotatedProjection.projection_field_instance_conv], the universe
    instance congruence for the DECLARED field type under the two substitutions
    the fields before it make, read off the scrutinee's typing: the right
    instance's scrutinee and parameter walk are reached from the left ones by
    [projection_scrutinee_instance]. *)
Lemma normal_projection_field_instance_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ p md id cd pd u v c params} :
  declared_projection Σ p md id cd pd ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u params ->
  #|params| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ params (List.rev (subst_instance u md.(ind_params))) ->
  convSpec0 typing Σ Γ
    (subst0 (c :: List.rev params) pd.(proj_type)@[u])
    (subst0 (c :: List.rev params) pd.(proj_type)@[v])
    (tSort (subst_instance_sort u pd.(proj_sort))).
Proof.
  intros hd hi hv hcu hlen hip.
  pose proof (hu := annotated_scrutinee_instance (proj1 (proj1 hd)) hcu).
  destruct (projection_scrutinee_instance hd hi hu hv (typing_wf_local hcu)
              (conv_ctx_inst_refl_typed hip) hcu) as [hcv hipv].
  exact (declared_projection_instance_conv hd hu hv hi hcu hcv hlen hip hipv).
Qed.

Lemma normal_projection_annotation_alpha {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ p u v params s s' c T :
  typing Σ Γ (tProj p u params s c) T ->
  typing Σ Γ (tProj p v params s' c) T ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  normal_sort_eqb Σ s s' = true ->
  convSpec0 typing Σ Γ
    (tProj p u params s c) (tProj p v params s' c) T.
Proof.
  intros ht hu ei es.
  apply normal_instance_eqb_spec in ei.
  apply normal_sort_eqb_spec in es.
  destruct (annotated_projection_inversion ht)
    as (md & id & cd & pd & hd & cu & hc & hlen & hi & hfield & hcompat & _).
  destruct (annotated_projection_inversion hu)
    as (md' & id' & cd' & pd' & hd' & cv & _ & _ & _ & hfield' & _ & _).
  assert (eq : md' = md × id' = id × cd' = cd × pd' = pd).
  { pose proof (hg := hd). pose proof (hg' := hd').
    unshelve eapply declared_projection_to_gen in hg; tea.
    unshelve eapply declared_projection_to_gen in hg'; tea.
    destruct (declared_projection_inj hg' hg) as [-> [-> [-> ->]]].
    now repeat split. }
  destruct eq as [-> [-> [-> ->]]].
  eapply (conversion_retype wfΣ); [|exact ht].
  eapply conv_Proj.
  - exact hd.
  - exact es.
  - exact (typing_wf_sort wfΣ hfield').
  - exact ei.
  - exact cu.
  - exact cv.
  - exact hlen.
  - exact hfield.
  - exact (conv_ctx_inst_refl hi).
  - exact (conv_Refl typing Σ Γ  c _ hc).
  - exact hcompat.
Qed.

Lemma deep_normal_whnf_construct_nonrecord_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s i k u nargs
    md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md' id' cd',
    t = tConstruct i k u args ×
    declared_constructor Σ (i, k) md' id' cd' ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs.
Proof.
  intros hd hp h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hup). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  - injection H as hi hki hu hnargs.
    apply normal_instance_injective in hu. subst.
    exists args, mdecl, idecl, cdecl.
    exact (eq_refl, (d, h2)).
  - (* the record rule builds the same node, and the two declarations agree,
       so the two sides disagree on whether the inductive is a record *)
    injection H as hi hki hu hnargs. subst i k.
    exfalso.
    pose proof hd as hdg. pose proof d as hdg'.
    unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
    destruct (declared_constructor_inj hdg hdg') as [_ [hid _]].
    rw -hid in hp. rw e in hp. discriminate hp.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_construct_positive_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s i k u nargs :
  k <> 0 ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md id cd T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    declared_constructor Σ (i, k) md id cd ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) nargs ×
    typing Σ Γ (tConstruct i k u args) T.
Proof.
  intros hk h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_construct_positive_shape Σ Γ t' A' nA s
    i k u nargs hk h3) as [args [md [id [cd [et [hd ha]]]]]].
  subst t'.
  exists args, md, id, cd, A'.
  exact (h2, (hd, (ha, normal_derivation_typing Σ _ h3))).
Qed.

Lemma deep_normal_construct_nonrecord_certificate {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s i k u nargs
    md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md' id' cd' T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    declared_constructor Σ (i, k) md' id' cd' ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs ×
    typing Σ Γ (tConstruct i k u args) T.
Proof.
  intros hd hp h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Γ t' A' nA s
    i k u nargs md id cd hd hp h3)
    as [args [md' [id' [cd' [et [hd' ha]]]]]].
  subst t'.
  exists args, md', id', cd', A'.
  exact (h2, (hd', (ha, normal_derivation_typing Σ _ h3))).
Qed.

(** A constructor node compared as a term across bridged contexts.  Both sides
    reduce to a fully applied constructor of the same block, and the arguments
    are compared along the declared telescope. *)
Theorem deep_normal_construct_positive_context_comparison
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) i k u n :
  k <> 0 ->
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfConstruct i k (normal_instance u) n).
Proof.
  intros hk hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_construct_positive_certificate Σ Γ t A nA s
    i k u n hk ht) as [args [md [id [cd [TL [hrT [hd [ha htL]]]]]]]].
  destruct (deep_normal_construct_positive_certificate Σ Δ w B mA s'
    i k v m2 hk hw) as [args' [md' [id' [cd' [TR [hrW [hd' [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL [idL [cdL [hdL cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR [idR [cdR [hdR cv]]]].
  pose proof hd as hdg. pose proof hdL as hdLg.
  pose proof hd' as hdg'. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdg', hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [eMd [eId eCd]].
  subst mdL idL cdL.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'.
  destruct (declared_constructor_inj hdg hdRg) as [eMd [eId eCd]].
  subst mdR idR cdR.
  pose proof (normal_constructor_args_retype wfΣ Γ Δ i k u v
    args args' md id cd n m2 TL hm hd cu cv htL eInst ha hb eArgs hat) as hc.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k v args') TL TR T s s'
    hm hrT hrW hc hT).
Qed.

(** Inversion for the record rule.  A constructor node at a record can only
    have been built by it, since the plain constructor rule asks for the
    inductive NOT to be a record and no neutral rule builds a constructor
    form. *)
Lemma deep_normal_whnf_record_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s ind u nargs md id cd :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  deep_normal_whnf Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA s ->
  ∑ params md' id' cd' nI sI,
    raises Σ Γ (tInd ind u params) A ×
    declared_constructor Σ (ind, 0) md' id' cd' ×
    typing Σ Γ t (tInd ind u params) ×
    deep_type_whnf Σ Γ (tInd ind u params) nI sI ×
    deep_args Σ Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md' id' u params t)
      (List.rev (cstr_telescope ind md' cd' u)) nargs.
Proof.
  intros hd heta h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hup). clear h0.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  - (* the plain constructor rule asks for the inductive not to be a record *)
    exfalso.
    injection H as hi hki hu hnargs. subst i k.
    pose proof hd as hdg. pose proof d as hdg'.
    unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
    destruct (declared_constructor_inj hdg hdg') as [_ [hid _]].
    rw -hid in heta. rw e in heta. discriminate heta.
  - injection H as hi hu hnargs.
    apply normal_instance_injective in hu. subst.
    exists params, mdecl, idecl, cdecl. do 2 eexists.
    refine (hr, (_, (_, (_, _)))); eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_record_certificate {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s ind u nargs md id cd :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) nargs) A nA s ->
  ∑ t' A' params md' id' cd' nI sI,
    deep_red_term Σ Γ t t' A' s ×
    raises Σ Γ (tInd ind u params) A' ×
    declared_constructor Σ (ind, 0) md' id' cd' ×
    typing Σ Γ t' (tInd ind u params) ×
    deep_type_whnf Σ Γ (tInd ind u params) nI sI ×
    deep_args Σ Γ
      (params ++ PCUICCumulativitySpec.record_projections ind md' id' u params t')
      (List.rev (cstr_telescope ind md' cd' u)) nargs.
Proof.
  intros hd heta h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_record_shape wfΣ Γ t' A' nA s ind u nargs
    md id cd hd heta h3)
    as [params [md' [id' [cd' [nI [sI [hr [hd' [ht' [hty hargs]]]]]]]]]].
  exists t', A', params, md', id', cd', nI, sI.
  refine (h2, (hr, (hd', (ht', (hty, hargs))))).
Qed.

(** The same across bridged contexts, for a constructor of an inductive that
    is not a record.  The index is unconstrained here: what rules out the
    record rule is the declaration, not [k <> 0]. *)
Theorem deep_normal_construct_nonrecord_context_comparison
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) i k u n md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfConstruct i k (normal_instance u) n).
Proof.
  intros hd0 hp hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u n md id cd hd0 hp ht)
    as [args [mdL [idL [cdL [TL [hrT [hd [ha htL]]]]]]]].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ w B mA s'
    i k v m2 md id cd hd0 hp hw)
    as [args' [mdR [idR [cdR [TR [hrW [hd' [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL' [idL' [cdL' [hdL' cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR' [idR' [cdR' [hdR' cv]]]].
  pose proof hd as hdg. pose proof hd' as hdg'.
  pose proof hdL' as hdL'g. pose proof hdR' as hdR'g.
  unshelve eapply declared_constructor_to_gen in hdg, hdg', hdL'g, hdR'g; tea.
  destruct (declared_constructor_inj hdg hdL'g) as [eMd [eId eCd]].
  subst mdL' idL' cdL'.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst mdR idR cdR.
  destruct (declared_constructor_inj hdg hdR'g) as [eMd [eId eCd]].
  subst mdR' idR' cdR'.
  pose proof (normal_constructor_args_retype wfΣ Γ Δ i k u v
    args args' mdL idL cdL n m2 TL hm hd cu cv htL eInst ha hb eArgs hat) as hc.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k v args') TL TR T s s'
    hm hrT hrW hc hT).
Qed.

(** What [eta_record] says, unpacked: one constructor, no indices, and every
    field projected. *)
Lemma eta_record_inv {id : one_inductive_body} :
  eta_record id = true ->
  ∑ cd, id.(ind_ctors) = [cd] × id.(ind_indices) = [] ×
    #|id.(ind_projs)| = context_assumptions cd.(cstr_args).
Proof.
  unfold eta_record.
  destruct id.(ind_ctors) as [|cd [|cd' cs]]; try discriminate.
  destruct id.(ind_indices) as [|d Δ]; try discriminate.
  intro e. apply Nat.eqb_eq in e.
  exists cd. exact (eq_refl, (eq_refl, e)).
Qed.

(** The walk an inductive node's typing carries, which is what fixes the
    number of its parameters. *)
Lemma typing_ind_args {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  forall i u args, t = tInd i u args ->
    ∑ md id, declared_inductive Σ i md id ×
      consistent_instance_ext Σ md.(ind_universes) u ×
      ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  induction h; intros i0 u0 args0 eqt; try discriminate eqt.
  all: try exact (IHh1 _ _ _ eqt).
  noconf eqt. exists mdecl, idecl. exact (d, (c, c0)).
Qed.

(** A record's type carries as many parameters as the declaration has, which
    is what the walk that its own typing records fixes. *)
Lemma record_params_length {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind md id u params S} :
  declared_inductive Σ ind md id ->
  id.(ind_indices) = [] ->
  typing Σ Γ (tInd ind u params) (tSort S) ->
  #|params| = context_assumptions md.(ind_params).
Proof.
  intros hd eindices hind.
  destruct (typing_ind_args hind ind u params eq_refl)
    as [md' [id' [hd' [cu hpar]]]].
  pose proof hd as hdg. pose proof hd' as hd'g.
  unshelve eapply declared_inductive_to_gen in hdg, hd'g; tea.
  destruct (declared_inductive_inj hdg hd'g) as [-> ->].
  pose proof (ctx_inst_length hpar) as hlen.
  rw context_assumptions_rev in hlen.
  unfold ind_telescope in hlen.
  rw eindices in hlen.
  rw /app_context /= context_assumptions_subst_instance in hlen.
  exact hlen.
Qed.

(** The eta expansion of a record value is typed at the record's type.  It is
    a constructor node, and [cstr_node_type] of it is that type: a record has
    no indices, so the constructor contributes none. *)
Lemma typing_record_eta {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ ind md id cd u params t S} :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  typing Σ Γ (tInd ind u params) (tSort S) ->
  ctx_inst (typing Σ) Γ
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params t)
    (List.rev (cstr_telescope ind md cd u)) ->
  typing Σ Γ (record_eta ind md id cd u params t) (tInd ind u params).
Proof.
  intros hd heta hind hci.
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  destruct (typing_ind_args hind ind u params eq_refl)
    as [md' [id' [hd' [cu _]]]].
  pose proof (proj1 hd) as hdi.
  pose proof hdi as hdig. pose proof hd' as hd'g.
  unshelve eapply declared_inductive_to_gen in hdig, hd'g; tea.
  destruct (declared_inductive_inj hdig hd'g) as [-> ->].
  pose proof (record_params_length wfΣ hdi eindices hind) as hlen.
  (* the constructor contributes no indices *)
  pose proof (declared_constructor_indices_length (wfΣ := wfΣ) hd) as hidx.
  rw eindices /= in hidx.
  apply length_zero_iff_nil in hidx.
  pose proof (type_Construct Σ Γ ind 0 u
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params t)
    md id cd (typing_wf_local hind) hd cu hci) as hT.
  unfold record_eta. rw /cstr_node_type /cstr_node_indices hidx /= in hT.
  rw app_nil_r in hT.
  rw firstn_app_left in hT; [now symmetry|exact hT].
Qed.

Lemma All2_prefix {A B} {R : A -> B -> Type} {l1 l2 r1 r2} :
  #|l1| = #|r1| -> All2 R (l1 ++ l2) (r1 ++ r2) -> All2 R l1 r1.
Proof.
  induction l1 in r1 |- *; intros hlen h; destruct r1; try discriminate hlen.
  - constructor.
  - depelim h. constructor; [assumption|].
    apply (IHl1 r1); [now injection hlen|assumption].
Qed.

(** The two record types' PARAMETERS compare: they are a prefix of known
    length in the walk of each eta expansion, so its pairwise soundness
    restricts to them. *)
Lemma deep_record_params_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ ind md id u v params params'
    projsL projsR SL SR :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ ind md id ->
  id.(ind_indices) = [] ->
  typing Σ Γ (tInd ind u params) (tSort SL) ->
  typing Σ Δ (tInd ind v params') (tSort SR) ->
  All2 (normal_sound_arg_pair Σ Γ Δ) (params ++ projsL) (params' ++ projsR) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ params params'
    (List.rev (ind_telescope md id u)).
Proof.
  intros hm hd eindices hindL hindR hpairs.
  pose proof (record_params_length wfΣ hd eindices hindL) as hlenL.
  pose proof (record_params_length wfΣ hd eindices hindR) as hlenR.
  destruct (typing_ind_args hindL ind u params eq_refl)
    as [md' [id' [hd' [_ hpar]]]].
  pose proof hd as hdg. pose proof hd' as hd'g.
  unshelve eapply declared_inductive_to_gen in hdg, hd'g; tea.
  destruct (declared_inductive_inj hdg hd'g) as [-> ->].
  assert (hlen : #|params| = #|params'|) by (rw hlenL hlenR; reflexivity).
  exact (conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ params params' _
    hm hpar (All2_prefix hlen hpairs)).
Qed.

(** The right scrutinee, retyped at the LEFT record type, by the inductive
    congruence.  Taken in this direction it concludes at the sort the left
    type is already typed at; see [deep-normalization.md]. *)
Lemma record_scrutinee_retype {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ ind md id u v params params' x :
  declared_inductive Σ ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  ctx_inst (typing Σ) Γ params (List.rev (ind_telescope md id u)) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ params params'
    (List.rev (ind_telescope md id u)) ->
  typing Σ Γ x (tInd ind v params') ->
  typing Σ Γ x (tInd ind u params).
Proof.
  intros hd cu cv euv hpar hargs hx.
  pose proof (typing_wf_local hx) as hwΓ.
  pose proof (type_Ind Σ Γ ind u params md id hwΓ hd cu hpar) as hindL.
  eapply type_Conv; [exact hx|exact hindL|].
  apply conv_Sym.
  eapply conv_Ind; try eassumption.
  (* [typed_conv] carries the conversion boundary beside the conversion *)
  eapply conv_ctx_inst_impl; [exact hargs|].
  intros ? ? ? h. exact h.1.
Qed.

(** A projection of the same scrutinee can be read with either presentation
    of its record type.  This is the annotation transport needed before the
    record eta rule, whose two expansions use one common presentation. *)
Lemma record_projection_realign {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ p md id cd pd u v params params' x T :
  declared_projection Σ p md id cd pd ->
  #|params| = md.(ind_npars) ->
  #|params'| = md.(ind_npars) ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  ctx_inst (typing Σ) Γ params
    (List.rev (subst_instance u md.(ind_params))) ->
  ctx_inst (typing Σ) Γ params'
    (List.rev (subst_instance v md.(ind_params))) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ params params'
    (List.rev (subst_instance u md.(ind_params))) ->
  typing Σ Γ x (tInd p.(proj_ind) u params) ->
  typing Σ Γ x (tInd p.(proj_ind) v params') ->
  typing Σ Γ
    (tProj p u params (subst_instance_sort u pd.(proj_sort)) x) T ->
  convSpec0 typing Σ Γ
    (tProj p u params (subst_instance_sort u pd.(proj_sort)) x)
    (tProj p v params' (subst_instance_sort v pd.(proj_sort)) x) T.
Proof.
  intros hd hlen hlen' eInst hparU hparV hTyped hxU hxV hT.
  pose proof (conv_boundary_cstr_telescope (typing_wf_local hxU) (proj1 hd)
    (annotated_scrutinee_instance (proj1 (proj1 hd)) hxU)) as hwpars.
  assert (hwP : wf_local Σ (Γ ,,, subst_instance u md.(ind_params))).
  { unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    exact (All_local_env_app_inv hwpars).1. }
  destruct (conv_ctx_inst_subslet hwP hTyped) as [hparU' _].
  pose proof (@conv_ctx_inst_impl _ (fun Δ t0 u0 A0 =>
    convSpec0 typing Σ Δ  t0 u0 A0) Γ Γ params params' _ hTyped
    (fun t0 u0 A0 h => h.1)) as hConvArgs.
  pose proof (projection_scrutinee_right hd hparU' hConvArgs hxU hxU)
    as hxU'.
  set (su := subst_instance_sort u pd.(proj_sort)).
  set (sv := subst_instance_sort v pd.(proj_sort)).
  pose proof (declared_projection_sorting hd hxU hlen hparU) as hSortU.
  pose proof (declared_projection_sorting hd hxU' hlen' hparU') as hSortU'.
  pose proof (declared_projection_sorting hd hxV hlen' hparV) as hSortV.
  assert (cStep : convSpec0 typing Σ Γ
    (tProj p u params su x) (tProj p u params' su x)
    (subst0 (x :: List.rev params) pd.(proj_type)@[u])).
  { eapply conv_Proj;
      [exact hd|apply eq_sort_refl|exact (typing_wf_sort wfΣ hSortU)
      |apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hxU)
      |exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hxU)
      |exact hlen|exact hSortU|exact hConvArgs|
      apply conv_Refl; exact hxU|reflexivity]. }
  assert (hMid : typing Σ Γ (tProj p u params' su x)
    (subst0 (x :: List.rev params') pd.(proj_type)@[u])).
  { eapply type_Proj;
      [exact hd|exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hxU')
      |exact hxU'|exact hlen'|exact hparU'|exact hSortU'|reflexivity]. }
  assert (hRight : typing Σ Γ (tProj p v params' sv x)
    (subst0 (x :: List.rev params') pd.(proj_type)@[v])).
  { eapply type_Proj;
      [exact hd|exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hxV)
      |exact hxV|exact hlen'|exact hparV|exact hSortV|reflexivity]. }
  pose proof (proj1 (normal_instance_eqb_spec Σ u v) eInst) as hInst.
  assert (hSortEq : eq_sort Σ su sv)
    by exact (compare_sort_instances_agree pd.(proj_sort) hInst).
  pose proof (normal_projection_field_instance_conv wfΣ hd hInst
    (annotated_scrutinee_instance (proj1 (proj1 hd)) hxV) hxU' hlen' hparU')
    as cField.
  assert (hRightU : typing Σ Γ (tProj p v params' sv x)
    (subst0 (x :: List.rev params') pd.(proj_type)@[u])).
  { eapply type_Conv; [exact hRight|exact hSortU'|].
    now apply conv_Sym. }
  pose proof (conv_typing wfΣ _  _ _ _ cStep).2 as hMidAtLeft.
  pose proof (typing_unique_path wfΣ Γ (tProj p u params' su x)
    (subst0 (x :: List.rev params') pd.(proj_type)@[u])
    (subst0 (x :: List.rev params) pd.(proj_type)@[u])
    hMid hMidAtLeft) as hPath.
  pose proof (typing_along_conv_path Γ (tProj p v params' sv x)
    _ _ hPath hRightU) as hRightAtLeft.
  assert (eSort : normal_sort_eqb Σ su sv = true).
  { apply normal_sort_eqb_spec. exact hSortEq. }
  pose proof (normal_projection_annotation_alpha wfΣ Γ p u v params'
    su sv x _ hMidAtLeft hRightAtLeft eInst eSort) as cAlpha.
  pose proof (conv_Trans typing Σ Γ  _ _ _ _
    (typing_closed_context hT) cStep cAlpha) as cFull.
  exact (conversion_along_conv_path Γ  _ _ _ T
    (typing_unique_path wfΣ Γ _ _ T
      (conv_typing wfΣ _  _ _ _ cFull).1 hT) cFull).
Qed.

Lemma record_params_reverse {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ params params' Ξ :
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ params params' Ξ ->
  All2 (fun b a => forall T, typing Σ Γ b T ->
    convSpec0 typing Σ Γ  b a T) params' params.
Proof.
  intro h. pose proof (conv_ctx_inst_All2 h) as hp. clear h.
  induction hp as [|a b rest rest' [A [c _]] hp ih].
  - constructor.
  - constructor; [|exact ih].
    intros T hb. pose proof (conv_Sym typing Σ Γ  _ _ _ c) as cs.
    exact (conversion_along_conv_path Γ  _ _ _ T
      (typing_unique_path wfΣ Γ _ _ T
        (conv_typing wfΣ _  _ _ _ cs).1 hb) cs).
Qed.

Lemma record_mapi_pairwise {A} {f g : nat -> A -> term}
    {R : term -> term -> Type} {n} {l : list A} :
  Alli (fun i x => R (f i x) (g i x)) n l ->
  All2 R (mapi_rec f l n) (mapi_rec g l n).
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma record_projections_reverse {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ ind md id cd u v params params' x :
  declared_constructor Σ (ind, 0) md id cd ->
  #|params| = md.(ind_npars) ->
  #|params'| = md.(ind_npars) ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  ctx_inst (typing Σ) Γ params
    (List.rev (subst_instance u md.(ind_params))) ->
  ctx_inst (typing Σ) Γ params'
    (List.rev (subst_instance v md.(ind_params))) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ params params'
    (List.rev (subst_instance u md.(ind_params))) ->
  typing Σ Γ x (tInd ind u params) ->
  typing Σ Γ x (tInd ind v params') ->
  All2 (fun b a => forall T, typing Σ Γ b T ->
    convSpec0 typing Σ Γ  b a T)
    (PCUICCumulativitySpec.record_projections ind md id v params' x)
    (PCUICCumulativitySpec.record_projections ind md id u params x).
Proof.
  intros hd hlen hlen' eInst hparU hparV hTyped hxU hxV.
  unfold PCUICCumulativitySpec.record_projections, mapi.
  apply record_mapi_pairwise.
  apply forall_nth_error_Alli. intros i pd hi. cbn [Nat.add].
  set (p := mkProjection ind md.(ind_npars) i).
  assert (hdp : declared_projection Σ p md id cd pd).
  { split; [exact hd|split; [exact hi|reflexivity]]. }
  pose proof (declared_projection_sorting hdp hxU hlen hparU) as hSort.
  assert (hSortRefl : eq_sort Σ
    (subst_instance_sort u pd.(proj_sort))
    (subst_instance_sort u pd.(proj_sort))) by reflexivity.
  pose proof (type_Proj Σ Γ p x u md id cd pd params
    (subst_instance_sort u pd.(proj_sort))
    hdp (annotated_scrutinee_instance (proj1 (proj1 hdp)) hxU)
    hxU hlen hparU hSort hSortRefl) as hProj.
  pose proof (record_projection_realign wfΣ Γ p md id cd pd u v
    params params' x _ hdp hlen hlen' eInst hparU hparV hTyped
    hxU hxV hProj) as c.
  intros T hb. pose proof (conv_Sym typing Σ Γ  _ _ _ c) as cs.
  exact (conversion_along_conv_path Γ  _ _ _ T
    (typing_unique_path wfΣ Γ _ _ T
      (conv_typing wfΣ _  _ _ _ cs).1 hb) cs).
Qed.

(** A record with NO fields, which is eta for unit.  Its expansion mentions
    no field, hence not the scrutinee, so the eta rule's premise is
    reflexivity and only the record TYPE has to be agreed on. *)
Theorem deep_normal_record_unit_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind u n md id cd :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  id.(ind_projs) = [] ->
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfConstruct ind 0 (normal_instance u) n).
Proof.
  intros hd heta hprojs hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_record_certificate wfΣ Γ t A nA s ind u n md id cd
    hd heta ht)
    as [t' [TL [params [mdL [idL [cdL [nIL [sIL [hrT [hrsL [hdL [htL [htyL hargsL]]]]]]]]]]]]].
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind v m2 md id cd
    hd heta hw)
    as [w' [TR [params' [mdR [idR [cdR [nIR [sIR [hrW [hrsR [hdR [htR [htyR hargsR]]]]]]]]]]]]].
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [eM [eI eC]].
  subst mdL idL cdL.
  destruct (declared_constructor_inj hdg hdRg) as [eM [eI eC]].
  subst mdR idR cdR.
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  pose proof (normal_derivation_type_sorting Σ _ htyL) as hindL.
  pose proof (normal_derivation_type_sorting Σ _ htyR) as hindR.
  cbn [normalization_type_sorting] in hindL, hindR.
  (* with no projections the two walks run over the parameters alone *)
  pose proof (deep_args_sound_pairwise Σ Γ Δ _ _ _ _ n m2
    hargsL hargsR eArgs hat) as hpairs.
  unfold PCUICCumulativitySpec.record_projections in hpairs.
  rw hprojs /= !app_nil_r in hpairs.
  pose proof (deep_record_params_comparison wfΣ Γ Δ ind md id u v
    params params' [] [] sIL sIR hm (proj1 hd) eindices hindL hindR) as hparcmp.
  rw !app_nil_r in hparcmp.
  specialize (hparcmp hpairs).
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  destruct (typing_ind_args hindL ind u params eq_refl)
    as [mdA [idA [hdA [cu hpar]]]].
  destruct (typing_ind_args hindR ind v params' eq_refl)
    as [mdB [idB [hdB [cv _]]]].
  pose proof (proj1 hd) as hdi.
  pose proof hdi as hdig. pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdig, hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdig hdAg) as [-> ->].
  destruct (declared_inductive_inj hdig hdBg) as [-> ->].
  (* both scrutinees at ONE record type, which is what the eta rule wants *)
  pose proof (normal_ctx_bridge_typing wfΣ hm htR) as htRΓ.
  pose proof (record_scrutinee_retype wfΣ Γ ind md id u v params params' w'
    hdi cu cv hu hpar hparcmp htRΓ) as htW.
  pose proof (normal_derivation_typing Σ _ hargsL) as hciL.
  cbn [normalization_typing] in hciL.
  pose proof (typing_record_eta wfΣ hd heta hindL hciL) as hEtaL.
  (* the expansion does not mention the scrutinee, so the two coincide *)
  assert (eEta : record_eta ind md id cd u params t'
               = record_eta ind md id cd u params w').
  { unfold record_eta, PCUICCumulativitySpec.record_projections.
    rw hprojs. reflexivity. }
  assert (cPrem : convSpec0 typing Σ Γ
    (record_eta ind md id cd u params t')
    (record_eta ind md id cd u params w') (tInd ind u params)).
  { rw -eEta. apply conv_Refl. exact hEtaL. }
  pose proof (conv_η_record typing Σ Γ  t' w' ind md id cd u params
    hd heta htL htW cPrem) as cEta.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w t' w'
    TL TR T s s' hm hrT hrW (raises_conv hrsL cEta) hT).
Qed.

Theorem deep_normal_record_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind u n md id cd :
  declared_constructor Σ (ind, 0) md id cd ->
  eta_record id = true ->
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfConstruct ind 0 (normal_instance u) n).
Proof.
  intros hd heta hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_record_certificate wfΣ Γ t A nA s ind u n md id cd
    hd heta ht)
    as [t' [TL [params [mdL [idL [cdL [nIL [sIL [hrT [hrsL [hdL [htL [htyL hargsL]]]]]]]]]]]]].
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind v m2 md id cd
    hd heta hw)
    as [w' [TR [params' [mdR [idR [cdR [nIR [sIR [hrW [hrsR [hdR [htR [htyR hargsR]]]]]]]]]]]]].
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [eM [eI eC]].
  subst mdL idL cdL.
  destruct (declared_constructor_inj hdg hdRg) as [eM [eI eC]].
  subst mdR idR cdR.
  destruct (eta_record_inv heta) as [cd0 [ectors [eindices _]]].
  pose proof (normal_derivation_type_sorting Σ _ htyL) as hindL.
  pose proof (normal_derivation_type_sorting Σ _ htyR) as hindR.
  cbn [normalization_type_sorting] in hindL, hindR.
  pose proof (deep_args_sound_pairwise Σ Γ Δ _ _ _ _ n m2
    hargsL hargsR eArgs hat) as hpairs.
  pose proof (deep_record_params_comparison wfΣ Γ Δ ind md id u v
    params params' _ _ sIL sIR hm (proj1 hd) eindices hindL hindR hpairs)
    as hparcmp.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  destruct (typing_ind_args hindL ind u params eq_refl)
    as [mdA [idA [hdA [cu hpar]]]].
  destruct (typing_ind_args hindR ind v params' eq_refl)
    as [mdB [idB [hdB [cv hparVΔ]]]].
  pose proof (proj1 hd) as hdi.
  pose proof hdi as hdig. pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdig, hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdig hdAg) as [-> ->].
  destruct (declared_inductive_inj hdig hdBg) as [-> ->].
  pose proof (normal_ctx_bridge_typing wfΣ hm htR) as htRΓ.
  pose proof (record_scrutinee_retype wfΣ Γ ind md id u v params params' w'
    hdi cu cv hu hpar hparcmp htRΓ) as htW.
  pose proof (record_params_length wfΣ hdi eindices hindL) as hlenL.
  pose proof (record_params_length wfΣ hdi eindices hindR) as hlenR.
  pose proof (declared_minductive_ind_npars (wfΣ := wfΣ)
    (proj1 hdi)) as hnpars.
  rw -hnpars in hlenL hlenR.
  pose proof hparcmp as hparcmpP.
  pose proof hpar as hparU.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm hparVΔ) as hparV.
  unfold ind_telescope in hparcmpP, hparU, hparV.
  rw eindices /= in hparcmpP hparU hparV.
  pose proof (record_params_reverse wfΣ Γ params params' _ hparcmpP)
    as hParBack.
  pose proof (record_projections_reverse wfΣ Γ ind md id cd u v
    params params' w' hd hlenL hlenR eInst hparU hparV hparcmpP
    htW htRΓ) as hProjBack.
  assert (hAdjust : All2
    (fun b a => forall U, typing Σ Γ b U -> convSpec0 typing Σ Γ  b a U)
    (params' ++ PCUICCumulativitySpec.record_projections ind md id v params' w')
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params w')).
  { apply All2_app; assumption. }
  assert (hAligned : All2
    (fun a b => forall U, typing Σ Γ a U -> convSpec0 typing Σ Γ  a b U)
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params t')
    (params ++ PCUICCumulativitySpec.record_projections ind md id u params w')).
  { eapply All2_trans'; [|exact hpairs|exact hAdjust].
    intros a b c [hab hbc] U ha.
    pose proof (normal_sound_arg_pair_sound Γ Δ a b U hm hab ha) as cab.
    pose proof (hbc U (conv_typing wfΣ _  _ _ _ cab).2) as cbc.
    exact (conv_Trans typing Σ Γ  a b c U
      (typing_closed_context ha) cab cbc). }
  pose proof (normal_derivation_typing Σ _ hargsL) as hciL.
  cbn [normalization_typing] in hciL.
  pose proof (typing_record_eta wfΣ hd heta hindL hciL) as hEtaL.
  pose proof (conv_ctx_inst_of_conv_pairs wfΣ Γ _ _ _ hciL hAligned)
    as hCtorArgs.
  assert (cPrem : convSpec0 typing Σ Γ
    (record_eta ind md id cd u params t')
    (record_eta ind md id cd u params w') (tInd ind u params)).
  { unfold record_eta.
    assert (cCtor : convSpec0 typing Σ Γ
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t'))
      (tConstruct ind 0 u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params w'))
      (cstr_node_type ind md cd u
        (params ++ PCUICCumulativitySpec.record_projections ind md id u params t'))).
    { eapply conv_Construct; [exact (typing_wf_local hEtaL)|exact hd|
        exact cu|exact cu|reflexivity|].
      eapply conv_ctx_inst_impl; [exact hCtorArgs|].
      intros ? ? ? h. exact h.1. }
    exact (conversion_along_conv_path Γ  _ _ _ _
      (typing_unique_path wfΣ Γ _ _ _
        (conv_typing wfΣ _  _ _ _ cCtor).1 hEtaL) cCtor). }
  pose proof (conv_η_record typing Σ Γ  t' w' ind md id cd u params
    hd heta htL htW cPrem) as cEta.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w t' w'
    TL TR T s s' hm hrT hrW (raises_conv hrsL cEta) hT).
Qed.

Lemma deep_normal_ind_reduction_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA s i u nargs :
  deep_normal Σ Γ t (nfInd i (normal_instance u) nargs) A nA s ->
  ∑ t' A' args S U,
    deep_red_type Σ Γ A A' s ×
    deep_red_term Σ Γ t t' A' s ×
    t' = tInd i u args ×
    raises Σ Γ (tSort S) A' ×
    deep_normal_whnf Σ Γ t'
      (nfInd i (normal_instance u) nargs) (tSort S) (nfSort S) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_ind_shape Σ Γ t' A' nA s i u nargs h3)
    as [args [S [U [et [hr hw]]]]].
  subst t'.
  exists (tInd i u args), A', args, S, U.
  repeat split; try assumption; reflexivity.
Qed.

(** A lift is never an application spine with arguments. *)
Lemma mkApps_eq_up f l s s' X : mkApps f l = tUp s s' X -> f = tUp s s' X.
Proof.
  destruct l as [|a l] using rev_ind; [exact id|].
  rewrite PCUICAstUtils.mkApps_app; cbn; discriminate.
Qed.

(** A lift is never neutral. *)
Lemma certified_whne_not_up {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ s s' X :
  certified_derivation Σ (nj_whne Γ (tUp s s' X)) -> False.
Proof.
  intros h. inversion h.
  all: match goal with H : mkApps _ _ = _ |- _ =>
    apply mkApps_eq_up in H; discriminate H end.
Qed.

Lemma mkApps_eq_prod f l na sA sB A B :
  mkApps f l = tProd na sA sB A B -> f = tProd na sA sB A B.
Proof.
  destruct l as [|a l] using rev_ind; [exact id|].
  rewrite PCUICAstUtils.mkApps_app; cbn; discriminate.
Qed.

(** A product is never neutral. *)
Lemma certified_whne_not_prod {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ na sA sB A B :
  certified_derivation Σ (nj_whne Γ (tProd na sA sB A B)) -> False.
Proof.
  intros h. inversion h.
  all: match goal with H : mkApps _ _ = _ |- _ =>
    apply mkApps_eq_prod in H; discriminate H end.
Qed.

(** A stuck lift is not a lifted product or a nested lift. *)
Lemma whnf_up_not_intro {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ s s' X :
  whnf Σ Γ (tUp s s' X) ->
  match X with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end.
Proof.
  intro h. destruct X; cbn; try exact I; unfold whnf in h; inversion h; subst.
  all: try solve [eapply certified_whne_not_up; eassumption].
  all: try match goal with H : mkApps _ _ = _ |- _ =>
    apply mkApps_eq_up in H; discriminate H end.
  all: match goal with H : certified_derivation _ (nj_whne _ _) |- _ =>
    exfalso; first [eapply certified_whne_not_up; exact H
                   |eapply certified_whne_not_prod; exact H] end.
Qed.

(** The type a lambda is normalized at, below its lifts, is a product. *)
Lemma deep_normal_whnf_lambda_type_prod {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ f T nT S r sa sb nDom nCod nBody :
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) T nT S ->
  is_up T = false ->
  ∑ na Dom Cod, T = tProd na sa sb Dom Cod.
Proof.
  intros h hu. unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  injection H as hr hsa hsb hnDom hnCod hnBody. subst.
  do 3 eexists; reflexivity.
Qed.

Lemma deep_normal_whnf_lambda_inv {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ f T nT S r sa sb nDom nCod nBody :
  deep_normal_whnf Σ Γ f
    (nfLambda r sa sb nDom nCod nBody) T nT S ->
  ∑ na Dom Cod,
    T = tProd na sa sb Dom Cod ×
    nT = nfProd r sa sb nDom nCod ×
    na.(binder_relevance) = r ×
    typing Σ Γ f (tProd na sa sb Dom Cod) ×
    typing Σ Γ (tProd na sa sb Dom Cod) (tSort S) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ Dom nDom sa ×
    deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ×
    deep_normal Σ (Γ ,, vass na sa Dom)
      (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
      nBody Cod nCod sb.
Proof.
  intro h. dependent destruction h; try discriminate; try nf_up_absurd.
  - injection H as hr hsa hsb hnDom hnCod hnBody.
    subst r sa sb nDom nCod nBody.
    exists na, A, B. repeat split; try reflexivity; try assumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
  - (* a stuck lift is never a lifted product, but a lambda's type is one *)
    exfalso.
    match goal with hw : certified_derivation _ (nj_whnf _ (tUp _ _ ?X)),
        hi : certified_derivation _ (nj_normal_whnf _ _ (nfLambda _ _ _ _ _ _) ?X _ _) |- _ =>
      pose proof (whnf_up_not_intro _ _ _ _ _ hw) as hX;
      destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ hi I) as (Ar & nAr & sr & hr & hl & hu)
    end.
    destruct (deep_normal_whnf_lambda_type_prod _ _ _ _ _ _ _ _ _ _ _ _ hl hu)
      as (na0 & Dom0 & Cod0 & ->).
    inversion hr; subst; cbn in hX; exact hX.
Qed.

Lemma deep_normal_lambda_reduction_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ f A nA S r sa sb nDom nCod nBody :
  deep_normal Σ Γ f (nfLambda r sa sb nDom nCod nBody) A nA S ->
  ∑ f' T,
    deep_red_term Σ Γ f f' T S ×
    deep_normal_whnf Σ Γ f' (nfLambda r sa sb nDom nCod nBody) T nA S.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  exists t', A'. split; assumption.
Qed.

Lemma normal_eta_app_component_transport {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na sa sb Dom Dom' Cod Cod' g :
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  typing Σ Γ g (tProd na sa sb Dom Cod) ->
  convSpec0 typing Σ Γ  Dom Dom' (tSort sa) ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)  Cod Cod' (tSort sb) ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0))
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros tCod hg cDom cCod.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ Γ [vass na sa Dom] g
    (tProd na sa sb Dom Cod) wfΣ hw hg) as hgLift.
  cbn in hgLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ)
    (Γ' := [vass na sa Dom]) hw (typing_closed_context hg) cDom)
    as cDomLift.
  cbn in cDomLift.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw (typing_closed_context tCod) cCod)
    as cCodLift.
  cbn in cCodLift.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 2 by now rw eCod.
  eapply conv_App; [reflexivity|apply eq_sort_refl| |apply eq_sort_refl|
    |exact hjLift|exact cDomLift|exact cCodLift|
    exact (conv_Refl typing Σ _  _ _ hgLift)|
    exact (conv_Refl typing Σ _  _ _ hRel)].
  - exact (typing_wf_sort wfΣ (unlift_TypUniv hjLift)).
  - exact (typing_wf_sort wfΣ tCod).
Qed.

Lemma normal_eta_app_annotation_alpha {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sb sa' sb' Dom Dom' Cod Cod' g :
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)  Cod Cod' (tSort sb) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod' ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros tCod cCod er eSA eSB hInter hActual.
  assert (hActualCod : typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod).
  { eapply type_Conv; [exact hActual|exact tCod|].
    now apply conv_Sym. }
  (* the two nodes differ in their annotations alone, which is the
     application's own congruence *)
  exact (normal_app_annotation_alpha wfΣ _ na na' sa sa' sb sb'
           (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0) Cod
           hInter hActualCod er eSA eSB).
Qed.

Lemma normal_lambda_eta_from_components {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sb sa' sb' Dom Dom' Cod Cod' f g S S' :
  typing Σ Γ f (tProd na sa sb Dom Cod) ->
  typing Σ Γ g (tProd na' sa' sb' Dom' Cod') ->
  typing Σ Γ (tProd na sa sb Dom Cod) (tSort S) ->
  typing Σ Γ (tProd na' sa' sb' Dom' Cod') (tSort S') ->
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sa' sb') = true ->
  convSpec0 typing Σ Γ  Dom Dom' (tSort sa) ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)  Cod Cod' (tSort sb) ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod' ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod)
      (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod ->
  convSpec0 typing Σ Γ  f g (tProd na sa sb Dom Cod).
Proof.
  intros tf tg tPi tPi' hCod er eSA eSB eS eS' cDom cCod
    tActual cBody.
  pose proof (typing_wf_local hCod) as hwL.
  pose proof (All_local_env_tip hwL).2 as hj.
  pose proof (normal_product_comparison_from_components wfΣ
    hj tPi tPi' hCod er cDom cCod eSA eSB eS eS') as cPi.
  assert (tgLeft : typing Σ Γ g (tProd na sa sb Dom Cod)).
  { eapply type_Conv; [exact tg|exact tPi|now apply conv_Sym]. }
  pose proof (normal_eta_app_component_transport wfΣ Γ na sa sb
    Dom Dom' Cod Cod' g hCod tgLeft cDom cCod) as cComponents.
  pose proof (conv_typing wfΣ _  _ _ _ cComponents).2 as tIntermediate.
  pose proof (normal_eta_app_annotation_alpha wfΣ Γ na na'
    sa sb sa' sb' Dom Dom' Cod Cod' g
    hCod cCod er eSA eSB tIntermediate tActual) as cAlpha.
  assert (cCanonical : convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod).
  { pose proof (conv_typing wfΣ _  _ _ _ cBody).1 as tBody.
    eapply conv_Trans; [exact (typing_closed_context tBody)|exact cBody|].
    eapply conv_Trans; [exact (typing_closed_context tBody)|
      now apply conv_Sym|now apply conv_Sym]. }
  eapply conv_η_fun; [exact hj|exact hCod|
    exact tf|exact tgLeft|exact cCanonical].
Qed.

(** * Lifts *)

(** A stuck lift has depth one: nested lifts merge by [dn_up_up], so the body
    of a weak head normal lift is itself weak head normal and not a lift. *)
Lemma certified_whnf_up_body {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ s s' A :
  whnf Σ Γ (tUp s s' A) ->
  whnf Σ Γ A × is_up A = false.
Proof.
  intro h. split.
  - unfold whnf in h |- *. inversion h; subst.
    all: try solve [exfalso; eapply certified_whne_not_up; eassumption].
    all: try match goal with H : mkApps _ _ = _ |- _ =>
      apply mkApps_eq_up in H; discriminate H end.
    + apply dn_whnf_ne; assumption.
    + apply dn_whnf_ind.
    + apply dn_whnf_sort.
  - pose proof (whnf_up_not_intro Σ Γ s s' A h) as hX.
    destruct A; cbn in *; trivial; contradiction.
Qed.

Lemma deep_type_whnf_up_inv {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ T s s' nA S :
  deep_type_whnf Σ Γ T (nfUp s s' nA) S ->
  ∑ A, T = tUp s s' A ×
    typing Σ Γ (tUp s s' A) (tSort S) × wf_sort Σ s' ×
    normal_sort_eqb Σ S s' = true × leq_sort (global_ext_constraints Σ) s s' ×
    deep_type_whnf Σ Γ A nA s.
Proof.
  intro h. unfold deep_type_whnf in h. depelim h; try discriminate; try nf_up_absurd.
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  repeat match goal with
    | H : nf_up _ _ _ = nfUp _ _ _ |- _ => apply nf_up_nfUp_inv in H as [[? [? ?]] _]; subst
    | H : nfUp _ _ _ = nf_up _ _ _ |- _ => symmetry in H end.
  exists A. repeat split; assumption.
Qed.

(** The congruence for lifts, at the sort the left derivation records. *)
Theorem deep_type_up_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) s s' nA :
  DeepTypeContextComparisonAt Σ nA ->
  DeepTypeContextComparisonAt Σ (nfUp s s' nA).
Proof.
  intros hIn Γ Δ A B m S S' hm hA hB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  match goal with e : normal_sort_eqb _ _ ?a && normal_sort_eqb _ _ ?b && _ = true |- _ =>
    rename a into t, b into t' end.
  rename m into q.
  apply andb_true_iff in e as [e0 eq].
  apply andb_true_iff in e0 as [es es'].
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA) as [A' [hRed hAwh]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' hB) as [B' [hB1 hB2]].
  destruct (deep_type_whnf_up_inv Σ Γ A' s s' nA S hAwh)
    as [A0 [-> [hUL [ws' [eSL [lL hA0]]]]]].
  destruct (deep_type_whnf_up_inv Σ Δ B' t t' q S' hB2)
    as [B0 [-> [hUR [wt' [eSR [lR hB0]]]]]].
  assert (hwA' : whnf Σ Γ (tUp s s' A0)).
  { clear -hRed. unfold deep_red_type in hRed. depelim hRed. assumption. }
  assert (hwB' : whnf Σ Δ (tUp t t' B0)).
  { clear -hB1. unfold deep_red_type in hB1. depelim hB1. assumption. }
  destruct (certified_whnf_up_body Σ Γ s s' A0 hwA') as [hwA0 _].
  destruct (certified_whnf_up_body Σ Δ t t' B0 hwB') as [hwB0 _].
  pose proof (deep_type_whnf_to_type Σ Γ A0 nA s hwA0 hA0) as hA0t.
  pose proof (deep_type_whnf_to_type Σ Δ B0 q t hwB0 hB0) as hB0t.
  pose proof (hIn Γ Δ A0 B0 q s t hm hA0t hB0t eq) as cIn.
  pose proof (typing_wf_sort wfΣ (normal_derivation_type_sorting Σ _ hA0)) as ws.
  pose proof (typing_wf_sort wfΣ (normal_derivation_type_sorting Σ _ hB0)) as wt.
  assert (cUp : convSpec0 typing Σ Γ  (tUp s s' A0) (tUp t t' B0) (tSort s')).
  { eapply conv_Up; try eassumption.
    - now apply normal_sort_eqb_spec.
    - now apply normal_sort_eqb_spec. }
  pose proof (normal_conversion_retype_sort wfΣ
    (normal_derivation_type_sorting Σ _ hAwh) cUp) as cMid.
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [hAT cAA'].
  destruct (normal_derivation_atom_sound wfΣ _ hB1) as [_ cBB'].
  pose proof (normal_ctx_bridge_conv wfΣ hm cBB') as cBB'Γ.
  pose proof (conv_typing wfΣ _  _ _ _ cMid).2 as hB'Γ.
  assert (cB'B : convSpec0 typing Σ Γ  (tUp t t' B0) B (tSort S'))
    by now apply conv_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'Γ cB'B) as cB'Br.
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply conv_Trans; [exact (typing_closed_context hAT)|exact cMid|exact cB'Br].
Qed.

(** * Comparison up to lifts *)

(** The left lift of a comparison up to lifts walks to its body. *)
Lemma el_gen_up_l eqf phi sx s s' x sy y :
  el_gen eqf phi sx (nfUp s s' x) sy y = el_gen eqf phi s x sy y.
Proof. reflexivity. Qed.

(** A weak head normal type form is a tower of lifts over a core form, the
    one the comparison up to lifts reaches at the sort it carries there; the
    tower collapses at any sort above its top. *)
Lemma deep_type_whnf_strip_up_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) m :
  forall Γ B S, whnf Σ Γ B -> deep_type_whnf Σ Γ B m S ->
  ∑ B0, whnf Σ Γ B0 ×
    deep_type_whnf Σ Γ B0 (nf_strip_up m) (nf_core_sort S m) ×
    leq_sort (global_ext_constraints Σ) (nf_core_sort S m) S ×
    (forall U, wf_sort Σ U -> leq_sort (global_ext_constraints Σ) S U ->
      convSpec0 typing Σ Γ  (tUp S U B) (tUp (nf_core_sort S m) U B0)
        (tSort U)).
Proof.
  induction m; intros Γ B S hw hB.
  all: try (exists B; cbn [nf_strip_up nf_core_sort];
    split; [exact hw|split; [exact hB|split; [reflexivity|]]];
    intros U wU lSU;
    exact (conv_Refl typing Σ Γ  (tUp S U B) (tSort U)
      (type_Up Σ Γ B S U (normal_derivation_type_sorting Σ _ hB) wU lSU))).
  cbn [nf_strip_up nf_core_sort].
  destruct (deep_type_whnf_up_inv Σ Γ B _ _ _ S hB)
    as [A [-> [hUA [ws' [eS [lss' hA]]]]]].
  destruct (certified_whnf_up_body Σ Γ _ _ A hw) as [hwA _].
  destruct (IHm Γ A _ hwA hA) as [B0 [hwB0 [hB0 [lc cA]]]].
  pose proof (normal_derivation_type_sorting Σ _ hA) as tA.
  pose proof (typing_wf_sort wfΣ tA) as ws.
  pose proof (typing_wf_sort wfΣ hUA) as wS.
  assert (eSs' : eq_sort Σ  S _) by now apply normal_sort_eqb_spec.
  assert (lS : leq_sort (global_ext_constraints Σ) s' S).
  { apply eq_leq_sort. symmetry. exact eSs'. }
  exists B0. split; [exact hwB0|split; [exact hB0|split]].
  - transitivity s; [exact lc|]. transitivity s'; [exact lss'|exact lS].
  - intros U wU lSU.
    pose proof (typing_closed_context hUA) as hcl.
    assert (ls'U : leq_sort (global_ext_constraints Σ) s' U)
      by (transitivity S; assumption).
    assert (lsU : leq_sort (global_ext_constraints Σ) s U)
      by (transitivity s'; assumption).
    eapply conv_Trans; [exact hcl| |].
    + exact (conv_Up typing Σ Γ  (tUp s s' A) (tUp s s' A) S U s' U
        wS wU ws' wU eSs' (eq_sort_refl U) lSU ls'U
        (conv_Refl typing Σ Γ  (tUp s s' A) (tSort S) hUA)).
    + eapply conv_Trans; [exact hcl| |].
      * exact (conv_up_up typing Σ Γ  A s s' U tA ws' wU lss' ls'U).
      * exact (cA U wU lsU).
Qed.

(** A form compared strictly after erasing the other side's lifts. *)
Lemma deep_type_el_core_upper {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  nf_el_core n = true ->
  DeepTypeContextComparisonAt Σ n ->
  DeepTypeElUpperAt Σ n.
Proof.
  intros hcore hStrict Γ Δ A B m S S' hm hA hB e.
  rw (el_gen_generic _ _ _ _ _ _ hcore) in e.
  apply andb_true_iff in e as [eS e].
  destruct (deep_type_reduction_certificate Σ Δ B m S' hB) as [B' [hRed hBwh]].
  assert (hwB' : whnf Σ Δ B').
  { clear -hRed. unfold deep_red_type in hRed. depelim hRed. assumption. }
  destruct (deep_type_whnf_strip_up_conv wfΣ m Δ B' S' hwB' hBwh)
    as [B0 [hwB0 [hB0 [lc cB]]]].
  pose proof (deep_type_whnf_to_type Σ Δ B0 _ _ hwB0 hB0) as hB0t.
  pose proof (hStrict Γ Δ A B0 _ S _ hm hA hB0t e) as cAB0.
  assert (eSc : eq_sort Σ  S (nf_core_sort S' m))
    by now apply normal_sort_eqb_spec.
  split.
  - exists S. split; [reflexivity|].
    transitivity (nf_core_sort S' m); [|exact lc].
    apply eq_leq_sort. exact eSc.
  - intros U wU lSU lS'U.
    pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
    pose proof (typing_wf_sort wfΣ tA) as wS.
    destruct (normal_derivation_atom_sound wfΣ _ hRed) as [tB cBB'].
    pose proof (typing_wf_sort wfΣ tB) as wS'.
    pose proof (typing_wf_sort wfΣ (deep_type_has_type Σ _ _ _ _ hB0t)) as wc.
    pose proof (normal_ctx_bridge_conv wfΣ hm cBB') as cBB'Γ.
    pose proof (normal_ctx_bridge_conv wfΣ hm (cB U wU lS'U)) as cB'Γ.
    pose proof (typing_closed_context tA) as hcl.
    assert (lcU : leq_sort (global_ext_constraints Σ) (nf_core_sort S' m) U)
      by (transitivity S'; assumption).
    eapply conv_Trans; [exact hcl| |].
    + exact (conv_Up typing Σ Γ  A B0 S U _ U wS wU wc wU eSc
        (eq_sort_refl U) lSU lcU cAB0).
    + apply conv_Sym.
      eapply conv_Trans; [exact hcl| |exact cB'Γ].
      exact (conv_Up typing Σ Γ  B B' S' U S' U wS' wU wS' wU
        (eq_sort_refl S') (eq_sort_refl U)
        lS'U lS'U cBB'Γ).
Qed.

(** A lift on the left: its body is compared at the body's sort. *)
Lemma deep_type_el_up_upper {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) s s' n :
  DeepTypeElUpperAt Σ n ->
  DeepTypeElUpperAt Σ (nfUp s s' n).
Proof.
  intros hIn Γ Δ A B m S S' hm hA hB e.
  rw el_gen_up_l in e.
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA) as [A' [hRed hAwh]].
  destruct (deep_type_whnf_up_inv Σ Γ A' s s' n S hAwh)
    as [A0 [-> [hUA [ws' [eS [lss' hA0]]]]]].
  assert (hwA' : whnf Σ Γ (tUp s s' A0)).
  { clear -hRed. unfold deep_red_type in hRed. depelim hRed. assumption. }
  destruct (certified_whnf_up_body Σ Γ s s' A0 hwA') as [hwA0 _].
  pose proof (deep_type_whnf_to_type Σ Γ A0 n s hwA0 hA0) as hA0t.
  destruct (hIn Γ Δ A0 B m s S' hm hA0t hB e) as [[c [lcs lcS']] cUp].
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [tA cAA'].
  pose proof (typing_wf_sort wfΣ tA) as wS.
  pose proof (deep_type_has_type Σ _ _ _ _ hA0t) as tA0.
  pose proof (typing_wf_sort wfΣ tA0) as ws.
  assert (eSs' : eq_sort Σ  S s') by now apply normal_sort_eqb_spec.
  assert (ls'S : leq_sort (global_ext_constraints Σ) s' S).
  { apply eq_leq_sort. symmetry. exact eSs'. }
  assert (lsS : leq_sort (global_ext_constraints Σ) s S)
    by (transitivity s'; assumption).
  split.
  - exists c. split; [transitivity s; assumption|exact lcS'].
  - intros U wU lSU lS'U.
    pose proof (typing_closed_context tA) as hcl.
    assert (ls'U : leq_sort (global_ext_constraints Σ) s' U)
      by (transitivity S; assumption).
    assert (lsU : leq_sort (global_ext_constraints Σ) s U)
      by (transitivity s'; assumption).
    eapply conv_Trans; [exact hcl| |].
    + exact (conv_Up typing Σ Γ  A (tUp s s' A0) S U S U wS wU wS wU
        (eq_sort_refl S) (eq_sort_refl U) lSU lSU cAA').
    + eapply conv_Trans; [exact hcl| |].
      * exact (conv_Up typing Σ Γ  (tUp s s' A0) (tUp s s' A0) S U s' U
          wS wU ws' wU eSs' (eq_sort_refl U) lSU ls'U
          (conv_Refl typing Σ Γ  (tUp s s' A0) (tSort S) hUA)).
      * eapply conv_Trans; [exact hcl| |exact (cUp U wU lsU lS'U)].
        exact (conv_up_up typing Σ Γ  A0 s s' U tA0 ws' wU lss' ls'U).
Qed.

(** Two domain sorts above a common one: the product of their join with any
    upper bound of the two products lives at that bound. *)
Lemma sort_of_product_sup_up ϕ c sa sa' sb sb' U :
  leq_sort ϕ c sa -> leq_sort ϕ c sa' ->
  leq_sort ϕ (Sort.sort_of_product sa sb) U ->
  leq_sort ϕ (Sort.sort_of_product sa' sb') U ->
  eq_sort ϕ (Sort.sort_of_product (Sort.sup sa sa') U) U.
Proof.
  intros h1 h2 h3 h4.
  destruct U as [| |u]; [reflexivity|reflexivity|].
  destruct sb as [| |ub]; [cbn in h3; contradiction|cbn in h3; contradiction|].
  destruct sb' as [| |ub']; [cbn in h4; contradiction|cbn in h4; contradiction|].
  destruct c, sa, sa'; cbn in h1, h2, h3, h4 |- *; try contradiction; try reflexivity.
  all: unfold eq_universe, eq0_universe, leq_universe, leq0_universe in *.
  all: intros v Hv; specialize (h3 v Hv); specialize (h4 v Hv).
  all: rw ?val_sup in h3 h4 |- *; Lia.lia.
Qed.

(** Swapping the domain of a product for one related to it up to lifts
    (note 37): both domains are lifted to a common sort [V] by
    [conv_up_dom], where they are convertible, and the lifts are trivial
    because the product sorts agree. *)
Lemma prod_domain_swap {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ na na' sa sa' V s2 Dom Dom' C :
  lift_typing typing Σ Γ (j_vass_s na Dom sa) ->
  lift_typing typing Σ Γ (j_vass_s na' Dom' sa') ->
  eq_binder_annot na na' ->
  typing Σ (Γ ,, vass na sa Dom) C (tSort s2) ->
  typing Σ (Γ ,, vass na' sa' Dom') C (tSort s2) ->
  wf_sort Σ V -> wf_sort Σ (Sort.sort_of_product V s2) ->
  leq_sort (global_ext_constraints Σ) sa V ->
  leq_sort (global_ext_constraints Σ) sa' V ->
  eq_sort Σ  (Sort.sort_of_product sa s2) (Sort.sort_of_product V s2) ->
  eq_sort Σ  (Sort.sort_of_product sa' s2) (Sort.sort_of_product V s2) ->
  convSpec0 typing Σ Γ  (tUp sa V Dom) (tUp sa' V Dom') (tSort V) ->
  convSpec0 typing Σ Γ  (tProd na sa s2 Dom C) (tProd na' sa' s2 Dom' C)
    (tSort (Sort.sort_of_product sa s2)).
Proof.
  intros hj hj' en hC hC' wV wVs lsa lsa' esa esa' cD.
  pose proof (unlift_TypUniv hj) as tDom.
  pose proof (unlift_TypUniv hj') as tDom'.
  pose proof (typing_wf_local tDom) as hwΓ.
  pose proof (typing_closed_context tDom) as hcl.
  pose proof (typing_wf_sort wfΣ hC) as ws2.
  assert (side : forall n s D, lift_typing typing Σ Γ (j_vass_s n D s) ->
    typing Σ (Γ ,, vass n s D) C (tSort s2) ->
    leq_sort (global_ext_constraints Σ) s V ->
    eq_sort Σ  (Sort.sort_of_product s s2) (Sort.sort_of_product V s2) ->
    (lift_typing typing Σ Γ (j_vass_s n (tUp s V D) V) ×
     typing Σ (Γ ,, vass n V (tUp s V D)) C (tSort s2) ×
     convSpec0 typing Σ Γ  (tProd n V s2 (tUp s V D) C) (tProd n s s2 D C)
       (tSort (Sort.sort_of_product V s2)))%type).
  { intros n s D hjD hCD ls es.
    pose proof (unlift_TypUniv hjD) as tD.
    pose proof hjD as hjD0.
    destruct hjD0 as [_ [s0 [_ [[e0 hr]]]]]. cbn in e0. subst s0.
    assert (hjU : lift_typing typing Σ Γ (j_vass_s n (tUp s V D) V)).
    { split; [exact tt|]. exists V.
      exact (type_Up Σ Γ D s V tD wV ls, (box (conj eq_refl (leq_relevance ls hr)))). }
    assert (hwU : wf_local Σ (Γ ,, vass n V (tUp s V D))).
    { apply All_local_env_snoc; [exact hwΓ|exact hjU]. }
    pose proof (chain_sym (chain_raise tD wV ls (chain_nil _ _ _))) as ch.
    pose proof (normal_swap_typing wfΣ (Θ := []) hwU ch hCD) as hCU.
    pose proof (conv_up_dom typing Σ Γ  n D C s V s2 hjD hCD hCU wV wVs ls) as c1.
    pose proof (type_Prod Σ Γ n D C s s2 hjD hCD) as tP.
    pose proof (conv_up_refl typing Σ Γ  (tProd n s s2 D C) _ _ tP wVs es) as c2.
    split; [exact hjU|split; [exact hCU|]].
    eapply conv_Trans; [exact hcl|exact c1|exact c2]. }
  destruct (side na sa Dom hj hC lsa esa) as [hjU [hCU c1]].
  destruct (side na' sa' Dom' hj' hC' lsa' esa') as [_ [_ c1']].
  pose proof (conv_Prod typing Σ Γ  na na' (tUp sa V Dom) (tUp sa' V Dom')
    C C V V s2 s2 en (eq_sort_refl V) wV
    (eq_sort_refl s2) ws2 hjU cD
    (conv_Refl typing Σ _  C (tSort s2) hCU)) as c3.
  assert (c : convSpec0 typing Σ Γ  (tProd na sa s2 Dom C)
    (tProd na' sa' s2 Dom' C) (tSort (Sort.sort_of_product V s2))).
  { eapply conv_Trans; [exact hcl|apply conv_Sym; exact c1|].
    eapply conv_Trans; [exact hcl|exact c3|exact c1']. }
  exact (conversion_retype wfΣ c (type_Prod Σ Γ na Dom C sa s2 hj hC)).
Qed.

(** Two products lifted to a common sort [U], with domains related up to
    lifts and lifted codomains convertible over the left domain, are
    convertible at [U] (note 37). *)
Lemma prod_lifted_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ na na' sa sa' sb sb' cd U Dom Dom' Cod Cod' :
  lift_typing typing Σ Γ (j_vass_s na Dom sa) ->
  lift_typing typing Σ Γ (j_vass_s na' Dom' sa') ->
  eq_binder_annot na na' ->
  typing Σ (Γ ,, vass na sa Dom) Cod (tSort sb) ->
  Chain Σ Γ Dom Dom' ->
  leq_sort (global_ext_constraints Σ) cd sa ->
  leq_sort (global_ext_constraints Σ) cd sa' ->
  (forall V, wf_sort Σ V -> leq_sort (global_ext_constraints Σ) sa V ->
    leq_sort (global_ext_constraints Σ) sa' V ->
    convSpec0 typing Σ Γ  (tUp sa V Dom) (tUp sa' V Dom') (tSort V)) ->
  wf_sort Σ U ->
  leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa sb) U ->
  leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa' sb') U ->
  convSpec0 typing Σ (Γ ,, vass na sa Dom)  (tUp sb U Cod) (tUp sb' U Cod')
    (tSort U) ->
  typing Σ Γ (tProd na sa U Dom (tUp sb U Cod)) (tSort U) ->
  typing Σ Γ (tProd na' sa' U Dom' (tUp sb' U Cod')) (tSort U) ->
  convSpec0 typing Σ Γ  (tProd na sa U Dom (tUp sb U Cod))
    (tProd na' sa' U Dom' (tUp sb' U Cod')) (tSort U).
Proof.
  intros hj hj' eRel tCod chDom lcd lcd' cUpDom wU lPU lPU' cCod tL tR.
  pose proof (unlift_TypUniv hj) as tDom.
  pose proof (unlift_TypUniv hj') as tDom'Γ.
  pose proof (typing_wf_local tDom) as hwΓ.
  pose proof (typing_closed_context tDom) as hcl.
  assert (hwR'Γ : wf_local Σ (Γ ,, vass na' sa' Dom')).
  { apply All_local_env_snoc; [exact hwΓ|exact hj']. }
  pose proof (typing_wf_sort wfΣ tDom) as wsa.
  pose proof (typing_wf_sort wfΣ tDom'Γ) as wsa'.
  assert (lsbU : leq_sort (global_ext_constraints Σ) sb U).
  { transitivity (Sort.sort_of_product sa sb); [|exact lPU].
    apply leq_sort_product. }
  set (V := Sort.sup sa sa').
  destruct (leq_sort_sup_of_common _ cd sa sa' lcd lcd') as [lsaV lsa'V].
  pose proof (wf_sort_sup wsa wsa') as wV.
  pose proof (sort_of_product_sup_up _ cd sa sa' sb sb' U lcd lcd' lPU lPU')
    as eVU.
  assert (eaU : eq_sort Σ  (Sort.sort_of_product sa U)
    (Sort.sort_of_product V U)).
  { cbn. transitivity U; [exact (sort_of_product_up _ _ _ _ lPU).2|].
    symmetry. exact eVU. }
  assert (ea'U : eq_sort Σ  (Sort.sort_of_product sa' U)
    (Sort.sort_of_product V U)).
  { cbn. transitivity U; [exact (sort_of_product_up _ _ _ _ lPU').2|].
    symmetry. exact eVU. }
  pose proof (type_Up Σ _ Cod sb U tCod wU lsbU) as tUCod.
  pose proof (normal_swap_typing wfΣ (Θ := []) hwR'Γ (chain_sym chDom) tUCod)
    as tUCod'.
  pose proof (prod_domain_swap wfΣ Γ na na' sa sa' V U Dom Dom' (tUp sb U Cod)
    hj hj' eRel tUCod tUCod' wV (wf_sort_product wV wU) lsaV lsa'V eaU ea'U
    (cUpDom V wV lsaV lsa'V)) as cSwap.
  pose proof (conversion_retype wfΣ cSwap tL) as cSwapU.
  pose proof (normal_swap_conv wfΣ (Θ := []) hwR'Γ (chain_sym chDom) cCod)
    as cCod'.
  assert (eRel' : eq_binder_annot na' na') by reflexivity.
  pose proof (conv_Prod typing Σ Γ  na' na' Dom' Dom'
    (tUp sb U Cod) (tUp sb' U Cod') sa' sa' U U eRel'
    (eq_sort_refl sa') wsa'
    (eq_sort_refl U) wU hj' (conv_Refl typing Σ Γ  _ _ tDom'Γ)
    cCod') as cMid.
  assert (cMid' : convSpec0 typing Σ Γ
    (tProd na' sa' U Dom' (tUp sb' U Cod')) (tProd na' sa' U Dom' (tUp sb U Cod))
    (tSort (Sort.sort_of_product sa' U))) by now apply conv_Sym.
  pose proof (conversion_retype wfΣ cMid' tR) as cMidU.
  eapply conv_Trans; [exact hcl|exact cSwapU|].
  now apply conv_Sym.
Qed.

(** The chain a comparison up to lifts yields. *)
Lemma deep_type_el_upper_chain {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  DeepTypeElUpperAt Σ n ->
  DeepTypeElContextComparisonAt Σ n.
Proof.
  intros hUp Γ Δ A B m S S' hm hA hB e.
  destruct (hUp Γ Δ A B m S S' hm hA hB e) as [[c [lc lc']] cUp].
  pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
  pose proof (normal_ctx_bridge_typing wfΣ hm
    (deep_type_has_type Σ _ _ _ _ hB)) as tB.
  destruct (leq_sort_sup_of_common _ c S S' lc lc') as [lS lS'].
  pose proof (wf_sort_sup (typing_wf_sort wfΣ tA) (typing_wf_sort wfΣ tB)) as wU.
  exact (chain_of_upper Γ A B S S' _ tA tB wU lS lS' (cUp _ wU lS lS')).
Qed.

(** A product: the domains and the codomains are compared up to lifts
    (note 37).  Both products lifted to a common upper sort push the lift
    into the codomain; [prod_domain_swap] then trades the left domain for the
    right one, and the codomains' comparison applies. *)
Lemma deep_type_el_prod_upper {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) r sa sb nDom nCod :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeElUpperAt Σ nCod ->
  DeepTypeElUpperAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDomUp hCodomain Γ Δ A B m S S' hm hA hB e.
  destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ e)
    as [sa' [sb' [mDom [mCod [eStrip [eSA [eSB [eDom eCod]]]]]]]].
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA) as [A' [hRedA hAwh]].
  destruct (deep_type_whnf_product_inv Γ A' r sa sb nDom nCod S hAwh)
    as [na [Dom [Cod [-> [er [hProd [eS [hDom hCod]]]]]]]].
  destruct (deep_type_reduction_certificate Σ Δ B m S' hB) as [B' [hRedB hBwh]].
  assert (hwB' : whnf Σ Δ B').
  { clear -hRedB. unfold deep_red_type in hRedB. depelim hRedB. assumption. }
  destruct (deep_type_whnf_strip_up_conv wfΣ m Δ B' S' hwB' hBwh)
    as [B0 [hwB0 [hB0 [lc cB]]]].
  rw eStrip in hB0.
  destruct (deep_type_whnf_product_inv Δ B0 r sa' sb' mDom mCod _ hB0)
    as [na' [Dom' [Cod' [-> [er' [hProd' [eS' [hDom' hCod']]]]]]]].
  apply eqb_eq in eSB.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod) as tCod.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod') as tCod'.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (typing_wf_local tCod') as hwR.
  pose proof (All_local_env_tip hwL).2 as hj.
  destruct (hDomUp Γ Δ Dom Dom' mDom sa sa' hm hDom hDom' eDom)
    as [[cd [lcd lcd']] cUpDom].
  pose proof (deep_type_el_upper_chain wfΣ nDom hDomUp Γ Δ Dom Dom' mDom sa sa'
    hm hDom hDom' eDom) as chDom.
  assert (eRel : eq_binder_annot na na').
  { unfold eq_binder_annot. rw er er'. reflexivity. }
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chDom) as hmCod.
  destruct (hCodomain _ _ Cod Cod' mCod sb sb' hmCod hCod hCod' eCod)
    as [[c0 [lc0 lc0']] cUpCod].
  destruct (normal_derivation_atom_sound wfΣ _ hRedA) as [tA cAA'].
  destruct (normal_derivation_atom_sound wfΣ _ hRedB) as [tB cBB'].
  pose proof (typing_wf_sort wfΣ tA) as wS.
  pose proof (typing_wf_sort wfΣ tB) as wS'.
  pose proof (typing_wf_sort wfΣ hProd') as wc'.
  pose proof (typing_wf_sort wfΣ (deep_type_has_type Σ _ _ _ _ hDom)) as wsa.
  pose proof (typing_wf_sort wfΣ (deep_type_has_type Σ _ _ _ _ hDom')) as wsa'.
  pose proof (typing_wf_sort wfΣ tCod) as wsb.
  pose proof (typing_wf_sort wfΣ tCod') as wsb'.
  assert (eSP : eq_sort Σ  S (Sort.sort_of_product sa sb))
    by now apply normal_sort_eqb_spec.
  assert (eSP' : eq_sort Σ  (nf_core_sort S' m)
    (Sort.sort_of_product sa' sb')) by now apply normal_sort_eqb_spec.
  assert (lS : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa sb) S).
  { apply eq_leq_sort. symmetry. exact eSP. }
  assert (lS' : leq_sort (global_ext_constraints Σ)
    (Sort.sort_of_product sa' sb') S').
  { transitivity (nf_core_sort S' m); [|exact lc].
    apply eq_leq_sort. symmetry. exact eSP'. }
  pose proof (leq_sort_product (global_ext_constraints Σ) sa sb) as lsb.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa' sb') as lsb'.
  split.
  - exists c0. split.
    + transitivity sb; [exact lc0|].
      transitivity (Sort.sort_of_product sa sb); assumption.
    + transitivity sb'; [exact lc0'|].
      transitivity (Sort.sort_of_product sa' sb'); assumption.
  - intros U wU lSU lS'U.
    pose proof (typing_closed_context tA) as hcl.
    assert (lPU : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sa sb) U)
      by (transitivity S; assumption).
    assert (lPU' : leq_sort (global_ext_constraints Σ)
      (Sort.sort_of_product sa' sb') U) by (transitivity S'; assumption).
    assert (lsbU : leq_sort (global_ext_constraints Σ) sb U)
      by (transitivity (Sort.sort_of_product sa sb); assumption).
    assert (lsbU' : leq_sort (global_ext_constraints Σ) sb' U)
      by (transitivity (Sort.sort_of_product sa' sb'); assumption).
    assert (lcU : leq_sort (global_ext_constraints Σ) (nf_core_sort S' m) U)
      by (transitivity S'; assumption).
    (* The left product, lifted to [U]. *)
    pose proof (conv_up_Prod typing Σ Γ  na Dom Cod sa sb U hj tCod wU lPU)
      as cL.
    assert (cLeft : convSpec0 typing Σ Γ  (tUp S U A)
      (tProd na sa U Dom (tUp sb U Cod)) (tSort U)).
    { eapply conv_Trans; [exact hcl| |exact cL].
      exact (conv_Up typing Σ Γ  A (tProd na sa sb Dom Cod) S U
        (Sort.sort_of_product sa sb) U wS wU (wf_sort_product wsa wsb) wU eSP
        (eq_sort_refl U) lSU lPU cAA'). }
    (* The right one, moved to the left context. *)
    pose proof (normal_ctx_bridge_typing wfΣ hm hProd') as hProd'Γ.
    pose proof (annotated_prod_decl hProd'Γ) as hj'.
    pose proof (inversion_Prod_codom hProd'Γ) as tCod'Γ.
    pose proof (conv_up_Prod typing Σ Γ  na' Dom' Cod' sa' sb' U
      hj' tCod'Γ wU lPU') as cR.
    assert (cRight : convSpec0 typing Σ Γ  (tUp S' U B)
      (tProd na' sa' U Dom' (tUp sb' U Cod')) (tSort U)).
    { eapply conv_Trans; [exact hcl| |exact cR].
      eapply conv_Trans; [exact hcl| |].
      - exact (conv_Up typing Σ Γ  B B' S' U S' U wS' wU wS' wU
          (eq_sort_refl S') (eq_sort_refl U)
          lS'U lS'U (normal_ctx_bridge_conv wfΣ hm cBB')).
      - eapply conv_Trans; [exact hcl| |].
        + exact (normal_ctx_bridge_conv wfΣ hm (cB U wU lS'U)).
        + exact (conv_Up typing Σ Γ  (tProd na' sa' sb' Dom' Cod')
            (tProd na' sa' sb' Dom' Cod') (nf_core_sort S' m) U
            (Sort.sort_of_product sa' sb') U wc' wU (wf_sort_product wsa' wsb') wU
            eSP' (eq_sort_refl U) lcU lPU'
            (conv_Refl typing Σ Γ  _ _ hProd'Γ)). }
    (* The two lifted products. *)
    pose proof (prod_lifted_comparison wfΣ Γ na na' sa sa' sb sb' cd U
      Dom Dom' Cod Cod' hj hj' eRel tCod chDom lcd lcd' cUpDom wU lPU lPU'
      (cUpCod U wU lsbU lsbU') (conv_typing wfΣ _  _ _ _ cL).2
      (conv_typing wfΣ _  _ _ _ cR).2) as cMidU.
    eapply conv_Trans; [exact hcl|exact cLeft|].
    eapply conv_Trans; [exact hcl|exact cMidU|].
    now apply conv_Sym.
Qed.

(** The eta expansion of a function along its own product: the body applies
    the weakened function to the bound variable at the weakened product. *)
Lemma normal_eta_body_typing {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) D na sa sb A B g :
  typing Σ (D ,, vass na sa A) B (tSort sb) ->
  typing Σ D g (tProd na sa sb A B) ->
  typing Σ (D ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0)) B.
Proof.
  intros tCod hg.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := D) (Γ' := [vass na sa A])
    (Γ'' := [vass na sa A]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ D [vass na sa A] g
    (tProd na sa sb A B) wfΣ hw hg) as hgLift.
  cbn in hgLift.
  pose proof (type_Rel Σ _ 0 (vass na sa A) hw eq_refl) as hRel.
  cbn in hRel.
  assert (eCod : (lift 1 1 B){0 := tRel 0} = B).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 B (le_n 0)). apply lift0_id. }
  enough (h : typing Σ (D ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0))
    ((lift 1 1 B){0 := tRel 0})) by (rw eCod in h; exact h).
  eapply type_App; [exact hjLift|exact tCodLift|exact hgLift|exact hRel].
Qed.

Lemma normal_lift_subst_rel0 t : (lift 1 1 t){0 := tRel 0} = t.
Proof.
  unfold subst1. change 1 with (Datatypes.S 0) at 2.
  rw (subst_reli_lift_id 0 0 t (le_n 0)). apply lift0_id.
Qed.

Lemma normal_eta_expansion_conv_gen {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) D na sa sb A B g body :
  body = tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 g) (tRel 0) ->
  lift_typing typing Σ D (j_vass_s na A sa) ->
  typing Σ (D ,, vass na sa A) B (tSort sb) ->
  typing Σ D g (tProd na sa sb A B) ->
  convSpec0 typing Σ D  g (tLambda na sa sb A B body)
    (tProd na sa sb A B).
Proof.
  intros eBody hj tCod hg.
  assert (hBody : typing Σ (D ,, vass na sa A) body B).
  { rw eBody. exact (normal_eta_body_typing wfΣ D na sa sb A B g tCod hg). }
  assert (hh : typing Σ D (tLambda na sa sb A B body) (tProd na sa sb A B)).
  { eapply type_Lambda; [exact hj|exact tCod|exact hBody]. }
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := D) (Γ' := [vass na sa A])
    (Γ'' := [vass na sa A]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := D) (Γ' := [vass na sa A])
    (Γ'' := [vass na sa A]) hw hBody) as hBodyLift.
  cbn in hBodyLift.
  pose proof (weakening Σ D [vass na sa A] _ _ wfΣ hw hh) as hhLift.
  cbn in hhLift.
  pose proof (type_Rel Σ _ 0 (vass na sa A) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (conv_beta typing Σ (D ,, vass na sa A)  na (lift0 1 A)
    (lift 1 1 body) (tRel 0) (lift 1 1 B) sa sb na (lift0 1 A) (lift 1 1 B)
    sa sb hjLift tCodLift hBodyLift hRel hhLift) as cBeta.
  rw !normal_lift_subst_rel0 in cBeta.
  eapply conv_η_fun; [exact hj|exact tCod|exact hg|exact hh|].
  cbn. rw -eBody.
  now apply conv_Sym.
Qed.

(** An application of a function typed at two products, compared across the
    two nodes.  The right node's eta expansion [h] is convertible to the
    function at the right product, hence at the left one by unicity of
    typing; the left node then applies [h], and the relaxed [conv_beta]
    reduces it to the right node.  The codomains need only be chain related,
    which retypes the right node's body at the left codomain. *)
Lemma normal_app_codomain_transport {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ na na' sa sa' sb sb' A A' B B' g b :
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,, vass na sa A) (Δ ,, vass na' sa' A') ->
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  lift_typing typing Σ Δ (j_vass_s na' A' sa') ->
  typing Σ (Δ ,, vass na' sa' A') B' (tSort sb') ->
  typing Σ Γ g (tProd na sa sb A B) ->
  typing Σ Δ g (tProd na' sa' sb' A' B') ->
  typing Σ Γ b A ->
  Chain Σ (Γ ,, vass na sa A) B' B ->
  convSpec0 typing Σ Γ
    (tApp na sa sb A B g b) (tApp na' sa' sb' A' B' g b) (B {0 := b}).
Proof.
  intros hm hmCod hj hB hj' hB' hgL hgR hb chB.
  pose proof (normal_eta_body_typing wfΣ Δ na' sa' sb' A' B' g hB' hgR)
    as hBodyΔ.
  pose proof (normal_eta_expansion_conv_gen wfΣ Δ na' sa' sb' A' B' g _
    eq_refl hj' hB' hgR) as cEtaΔ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cEtaΔ) as cEta.
  pose proof (normal_ctx_bridge_typing wfΣ hm hgR) as hgRΓ.
  pose proof (typing_unique_path wfΣ Γ g _ _ hgRΓ hgL) as hP.
  pose proof (conversion_along_conv_path Γ  _ _ _ _ hP cEta) as cEtaL.
  pose proof (conv_typing wfΣ _  _ _ _ cEtaL).2 as hhL.
  pose proof (normal_ctx_bridge_typing wfΣ hmCod hBodyΔ) as hBodyL.
  pose proof (type_chain_with_sortings chB
    (chain_target_sortings_of wfΣ chB) _ hBodyL) as hBodyB.
  pose proof (conv_App typing Σ Γ  na na g _ b b A A B B sa sa sb sb
    eq_refl (eq_sort_refl sa)
    (typing_wf_sort wfΣ (unlift_TypUniv hj))
    (eq_sort_refl sb) (typing_wf_sort wfΣ hB)
    hj (conv_Refl typing Σ Γ  A (tSort sa) (unlift_TypUniv hj))
    (conv_Refl typing Σ _  B (tSort sb) hB) cEtaL
    (conv_Refl typing Σ Γ  b A hb)) as cApp.
  pose proof (conv_beta typing Σ Γ  na A _ b B sa sb na' A' B' sa' sb'
    hj hB hBodyB hb hhL) as cBeta.
  assert (eRed : (tApp na' sa' sb' (lift0 1 A') (lift 1 1 B')
      (lift0 1 g) (tRel 0)){0 := b} = tApp na' sa' sb' A' B' g b).
  { unfold subst1. cbn.
    rw !simpl_subst_k //. f_equal. apply lift0_id. }
  rw eRed in cBeta.
  eapply conv_Trans; [exact (typing_closed_context hb)|exact cApp|exact cBeta].
Qed.

(** Two families of types raised along their domain and their conclusion
    ([PCUICIndMovable.arity_raise_typing]) are convertible as soon as their
    bodies are convertible under the common lift (TO_REVIEW note 127): eta
    at the raised product, [conv_upA_beta] on both sides, and the two
    application nodes moved between the domain and its lift. *)
Lemma arity_raise_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ na a a' J k k' K X X' g g' :
  wf_local Σ Γ ->
  wf_sort Σ J ->
  leq_sort (global_ext_constraints Σ) a J -> leq_sort (global_ext_constraints Σ) a' J ->
  convSpec0 typing Σ Γ (tUp a J X) (tUp a' J X') (tSort J) ->
  wf_sort Σ K ->
  leq_sort (global_ext_constraints Σ) k K -> leq_sort (global_ext_constraints Σ) k' K ->
  typing Σ Γ g (tProd na a (Sort.super k) X (tSort k)) ->
  typing Σ Γ g' (tProd na a' (Sort.super k') X' (tSort k')) ->
  convSpec0 typing Σ (Γ ,, vass na a X)
    (tUp k K (tApp na a (Sort.super k) (lift0 1 X) (tSort k) (lift0 1 g) (tRel 0)))
    (tUp k' K (tApp na a' (Sort.super k') (lift0 1 X') (tSort k') (lift0 1 g') (tRel 0)))
    (tSort K) ->
  convSpec0 typing Σ Γ
    (tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K g)
    (tUpA (tProd na J (Sort.super k') (tUp a' J X') (tSort k')) K g')
    (tProd na J (Sort.super K) (tUp a J X) (tSort K)).
Proof.
  intros wfΓ wJ lJ lJ' cX wK lK lK' hg hg' cbody.
  destruct (arity_raise_typing Γ na a J k K X g wfΓ wJ lJ wK lK hg)
    as (hj & hjJ & wk & hg1 & hy).
  destruct (arity_raise_typing Γ na a' J k' K X' g' wfΓ wJ lJ' wK lK' hg')
    as (hj' & hjJ' & wk' & hg1' & hy').
  pose proof (unlift_TypUniv hj) as tX.
  pose proof (unlift_TypUniv hj') as tX'.
  pose proof (typing_closed_context hg) as hcl.
  set (XJ := tUp a J X) in *. set (XJ' := tUp a' J X') in *.
  assert (wfΓ1 : wf_local Σ (Γ ,, vass na J XJ)).
  { apply All_local_env_snoc; [exact wfΓ|exact hjJ]. }
  assert (wfΓ1' : wf_local Σ (Γ ,, vass na J XJ')).
  { apply All_local_env_snoc; [exact wfΓ|exact hjJ']. }
  assert (wfΓX : wf_local Σ (Γ ,, vass na a X)).
  { apply All_local_env_snoc; [exact wfΓ|exact hj]. }
  assert (wfΓX' : wf_local Σ (Γ ,, vass na a' X')).
  { apply All_local_env_snoc; [exact wfΓ|exact hj']. }
  pose proof (type_Sort Σ _ K wfΓ1 wK) as hSK.
  pose proof (typing_wf_sort wfΣ hSK) as wsK.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjJ hSK) as hTJ.
  (* the right raised family at the left raised product *)
  assert (hy'L : typing Σ Γ
    (tUpA (tProd na J (Sort.super k') XJ' (tSort k')) K g')
    (tProd na J (Sort.super K) XJ (tSort K))).
  { refine (type_Conv _ _ _ _ _ _ hy' hTJ _).
    exact (conv_Prod typing Σ Γ na na XJ' XJ (tSort K) (tSort K) J J
      (Sort.super K) (Sort.super K) eq_refl (eq_sort_refl J) wJ
      (eq_sort_refl (Sort.super K)) wsK hjJ' (conv_Sym _ _ _ _ _ _ cX)
      (conv_Refl typing Σ _ _ _ (type_Sort Σ _ K wfΓ1' wK))). }
  eapply conv_η_fun; [exact hjJ|exact hSK|exact hy|exact hy'L|].
  (* chains between the domains and their lifts *)
  pose proof (chain_sym (chain_raise tX wJ lJ (chain_nil _ _ _))) as chXJ.
  pose proof (chain_sym (chain_raise tX' wJ lJ' (chain_nil _ _ _))) as chXJ'.
  assert (chJJ' : Chain Σ Γ XJ XJ').
  { refine (chain_cons _ (chain_nil _ _ _)). exists J. exact cX. }
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na J XJ]) wfΓ1 chXJ) as wchXJ.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na J XJ]) wfΓ1 chXJ') as wchXJ'.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na J XJ]) wfΓ1 chJJ') as wchJJ'.
  cbn in wchXJ, wchXJ', wchJJ'.
  (* the variable at its three types *)
  pose proof (type_Rel Σ _ 0 (vass na J XJ) wfΓ1 eq_refl) as hRel.
  cbn in hRel.
  pose proof (type_chain_with_sortings wchJJ'
    (chain_target_sortings_of wfΣ wchJJ') _ hRel) as hRel'.
  pose proof (typing_closed_context hRel) as hcl1.
  (* the weakened families *)
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hg) as wg. cbn in wg.
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hg1) as wg1. cbn in wg1.
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hy) as wy. cbn in wy.
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hg') as wg'. cbn in wg'.
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hg1') as wg1'. cbn in wg1'.
  pose proof (weakening Σ Γ [vass na J XJ] _ _ wfΣ wfΓ1 hy'L) as wy'. cbn in wy'.
  (* the four binder contexts over the extended context *)
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na J XJ])
    (Γ'' := [vass na J XJ]) wfΓ1 (type_Sort Σ _ k wfΓ1 wk)) as sJ. cbn in sJ.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na a X])
    (Γ'' := [vass na J XJ]) wfΓ1 (type_Sort Σ _ k wfΓX wk)) as sX. cbn in sX.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na J XJ'])
    (Γ'' := [vass na J XJ]) wfΓ1 (type_Sort Σ _ k' wfΓ1' wk')) as sJ'. cbn in sJ'.
  pose proof (weakening_typing (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na a' X'])
    (Γ'' := [vass na J XJ]) wfΓ1 (type_Sort Σ _ k' wfΓX' wk')) as sX'. cbn in sX'.
  pose proof (typing_wf_local sJ) as wL. pose proof (typing_wf_local sX) as wR.
  pose proof (typing_wf_local sJ') as wL'. pose proof (typing_wf_local sX') as wR'.
  pose proof (All_local_env_tip wL).2 as jL. pose proof (All_local_env_tip wR).2 as jR.
  pose proof (All_local_env_tip wL').2 as jL'. pose proof (All_local_env_tip wR').2 as jR'.
  pose proof (normal_ctx_bridge_refl wfΓ1) as br.
  pose proof (normal_ctx_bridge_vass_chain wfΣ br wL wR wchXJ) as brX.
  pose proof (normal_ctx_bridge_vass_chain wfΣ br wL' wR' wchXJ') as brX'.
  (* the application nodes moved between a domain and its lift *)
  pose proof (normal_app_codomain_transport wfΣ _ _ na na J a (Sort.super k) (Sort.super k)
    _ _ (tSort k) (tSort k) (lift0 1 g) (tRel 0) br brX jL sJ jR sX wg1 wg hRel
    (chain_nil _ _ _)) as t1.
  pose proof (normal_app_codomain_transport wfΣ _ _ na na J a' (Sort.super k') (Sort.super k')
    _ _ (tSort k') (tSort k') (lift0 1 g') (tRel 0) br brX' jL' sJ' jR' sX' wg1' wg' hRel'
    (chain_nil _ _ _)) as t1'.
  cbn in t1, t1'.
  pose proof (conv_Up typing Σ _ _ _ k K k K wk wK wk wK
    (eq_sort_refl k) (eq_sort_refl K) lK lK t1) as u1.
  pose proof (conv_Up typing Σ _ _ _ k' K k' K wk' wK wk' wK
    (eq_sort_refl k') (eq_sort_refl K) lK' lK' t1') as u1'.
  pose proof (normal_swap_conv wfΣ (Θ := []) wfΓ1 chXJ cbody) as cb1.
  (* the two arity lift redexes *)
  pose proof (type_Sort Σ _ K wL wK) as hSKL.
  pose proof (type_Up Σ _ _ k K (conv_typing wfΣ _ _ _ _ t1).1 wK lK) as hup.
  pose proof (type_Up Σ _ _ k' K (conv_typing wfΣ _ _ _ _ t1').1 wK lK') as hup'.
  pose proof (conv_upA_beta typing Σ _ na J (Sort.super K) _ (tSort K)
    na J (Sort.super k) _ (tSort k) k K (lift0 1 g) (tRel 0)
    jL hSKL hRel eq_refl wy hup) as b1.
  pose proof (conv_upA_beta typing Σ _ na J (Sort.super K) _ (tSort K)
    na J (Sort.super k') _ (tSort k') k' K (lift0 1 g') (tRel 0)
    jL hSKL hRel eq_refl wy' hup') as b1'.
  cbn in b1, b1' |- *.
  eapply conv_Trans; [exact hcl1|exact b1|].
  eapply conv_Trans; [exact hcl1|exact u1|].
  eapply conv_Trans; [exact hcl1|exact cb1|].
  eapply conv_Trans; [exact hcl1|apply conv_Sym; exact u1'|].
  apply conv_Sym. exact b1'.
Qed.

(** The same for two families given up to conversion: the raised arguments
    of [g] and [g'] are convertible when their reducts [f] and [f'] have
    convertible bodies. *)
Lemma arity_raise_conv_red {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ na a a' J k k' K X X' g g' f f' T :
  wf_local Σ Γ ->
  wf_sort Σ J ->
  leq_sort (global_ext_constraints Σ) a J -> leq_sort (global_ext_constraints Σ) a' J ->
  convSpec0 typing Σ Γ (tUp a J X) (tUp a' J X') (tSort J) ->
  wf_sort Σ K ->
  leq_sort (global_ext_constraints Σ) k K -> leq_sort (global_ext_constraints Σ) k' K ->
  typing Σ Γ g (tProd na a (Sort.super k) X (tSort k)) ->
  typing Σ Γ g' (tProd na a' (Sort.super k') X' (tSort k')) ->
  convSpec0 typing Σ Γ g f (tProd na a (Sort.super k) X (tSort k)) ->
  convSpec0 typing Σ Γ g' f' (tProd na a' (Sort.super k') X' (tSort k')) ->
  convSpec0 typing Σ (Γ ,, vass na a X)
    (tUp k K (tApp na a (Sort.super k) (lift0 1 X) (tSort k) (lift0 1 f) (tRel 0)))
    (tUp k' K (tApp na a' (Sort.super k') (lift0 1 X') (tSort k') (lift0 1 f') (tRel 0)))
    (tSort K) ->
  typing Σ Γ (tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K g) T ->
  convSpec0 typing Σ Γ
    (tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K g)
    (tUpA (tProd na J (Sort.super k') (tUp a' J X') (tSort k')) K g')
    T.
Proof.
  intros wfΓ wJ lJ lJ' cX wK lK lK' hg hg' cg cg' cbody hT.
  pose proof (conv_typing wfΣ _ _ _ _ cg).2 as hf.
  pose proof (conv_typing wfΣ _ _ _ _ cg').2 as hf'.
  pose proof (arity_raise_conv wfΣ Γ na a a' J k k' K X X' f f'
    wfΓ wJ lJ lJ' cX wK lK lK' hf hf' cbody) as cff.
  destruct (arity_raise_typing Γ na a J k K X g wfΓ wJ lJ wK lK hg)
    as (_ & _ & _ & hg1 & hy).
  destruct (arity_raise_typing Γ na a J k K X f wfΓ wJ lJ wK lK hf)
    as (_ & _ & _ & _ & hyf).
  destruct (arity_raise_typing Γ na a' J k' K X' g' wfΓ wJ lJ' wK lK' hg')
    as (_ & _ & _ & hg1' & hy').
  destruct (arity_raise_typing Γ na a' J k' K X' f' wfΓ wJ lJ' wK lK' hf')
    as (_ & _ & _ & _ & hyf').
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hg1) as [sT hTJ].
  destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary hg1') as [sT' hTJ'].
  pose proof (typing_closed_context hg) as hcl.
  assert (c1 : convSpec0 typing Σ Γ
    (tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K g)
    (tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K f)
    (tProd na J (Sort.super K) (tUp a J X) (tSort K))).
  { exact (conv_UpA typing Σ Γ _ _ K K g f sT hy hyf
      (conv_Refl typing Σ Γ _ _ hTJ) ltac:(reflexivity)
      (conversion_retype wfΣ cg hg1)). }
  assert (c2 : convSpec0 typing Σ Γ
    (tUpA (tProd na J (Sort.super k') (tUp a' J X') (tSort k')) K g')
    (tUpA (tProd na J (Sort.super k') (tUp a' J X') (tSort k')) K f')
    (tProd na J (Sort.super K) (tUp a' J X') (tSort K))).
  { exact (conv_UpA typing Σ Γ _ _ K K g' f' sT' hy' hyf'
      (conv_Refl typing Σ Γ _ _ hTJ') ltac:(reflexivity)
      (conversion_retype wfΣ cg' hg1')). }
  pose proof (conv_typing wfΣ _ _ _ _ cff).2 as hR.
  pose proof (conversion_retype wfΣ (conv_Sym _ _ _ _ _ _ c2) hR) as c2'.
  refine (conversion_retype wfΣ _ hT).
  eapply conv_Trans; [exact hcl|exact c1|].
  eapply conv_Trans; [exact hcl|exact cff|exact c2'].
Qed.

Lemma deep_neutral_rel_context_comparison
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) i :
  DeepNeutralContextComparisonAt Σ (nfRel i).
Proof.
  intros Γ Δ t u A B s s' m hm ht hu e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply Nat.eqb_eq in e. subst index.
  destruct (normal_derivation_atom_sound wfΣ _ ht (tRel i) eq_refl)
    as [htRel cT].
  destruct (normal_derivation_atom_sound wfΣ _ hu (tRel i) eq_refl)
    as [huRel cU].
  pose proof (normal_ctx_bridge_typing wfΣ hm huRel) as huRelΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cU) as cUΓ.
  pose proof (conversion_along_conv_path Γ  u (tRel i) B A
    (typing_unique_path wfΣ Γ (tRel i) B A huRelΓ htRel) cUΓ) as cUA.
  eapply conv_Trans; [exact (typing_closed_context htRel)|exact cT|].
  now apply conv_Sym.
Qed.

Lemma normal_neutral_const_context_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ f g A B s s' c u v :
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ f (nfConst c (normal_instance u)) A s ->
  deep_neutral Σ Δ g (nfConst c (normal_instance v)) B s' ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  convSpec0 typing Σ Γ  f g A.
Proof.
  intros hm hf hg e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ ei].
  apply normal_instance_eqb_spec in ei.
  assert (ef : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eg : normal_atom (nfConst c (normal_instance v)) = Some (tConst c v))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (normal_derivation_atom_sound wfΣ _ hf (tConst c u) ef)
    as [hConstU cF].
  destruct (normal_derivation_atom_sound wfΣ _ hg (tConst c v) eg)
    as [hConstV cG].
  destruct (conv_boundary_Const_consistent hConstU) as [declU [hdU cu]].
  destruct (conv_boundary_Const_consistent hConstV) as [declV [hdV cv]].
  pose proof hdU as hdUg. pose proof hdV as hdVg.
  unshelve eapply declared_constant_to_gen in hdUg, hdVg; tea.
  pose proof (declared_constant_inj declU declV hdUg hdVg) as heq.
  subst declV.
  assert (cConst : convSpec0 typing Σ Γ  (tConst c u) (tConst c v)
    declU.(cst_type)@[u]).
  { eapply conv_Const; [exact (typing_wf_local hConstU)|exact hdU|
      exact cu|exact cv|exact ei]. }
  pose proof (conversion_along_conv_path Γ  (tConst c u) (tConst c v)
    _ A (typing_unique_path wfΣ Γ (tConst c u) _ A
      (conv_typing wfΣ _  _ _ _ cConst).1 hConstU) cConst) as cConstA.
  pose proof (conv_typing wfΣ _  _ _ _ cConstA).2 as hConstVA.
  pose proof (normal_ctx_bridge_typing wfΣ hm hConstV) as hConstVΓ.
  pose proof (normal_ctx_bridge_conv wfΣ hm cG) as cGΓ.
  pose proof (conversion_along_conv_path Γ  g (tConst c v) B A
    (typing_unique_path wfΣ Γ (tConst c v) B A hConstVΓ hConstVA)
    cGΓ) as cGA.
  eapply conv_Trans; [exact (typing_closed_context hConstU)|exact cF|].
  eapply conv_Trans; [exact (typing_closed_context hConstU)|exact cConstA|].
  now apply conv_Sym.
Qed.

Lemma deep_neutral_const_context_comparison
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) c u :
  DeepNeutralContextComparisonAt Σ (nfConst c (normal_instance u)).
Proof.
  intros Γ Δ f g A B s s' m hm hf hg e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [ec ei].
  apply eqb_eq in ec. subst name.
  destruct (normal_instance_eqb_shape Σ u _ ei) as [v ->].
  assert (e' : normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true).
  { cbn [normal_form_eqb]. now rw eqb_refl ei. }
  exact (normal_neutral_const_context_sound wfΣ Γ Δ f g A B s s'
    c u v hm hf hg e').
Qed.

Theorem normal_neutral_app_comparison_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u r r' sa sa' sb sb' nf mf nDom mDom nCod mCod nArg mArg T T' s s' :
  DeepTypeElContextComparisonAt Σ nDom ->
  DeepTypeElContextComparisonAt Σ nCod ->
  DeepNeutralContextComparisonAt Σ nf ->
  DeepNormalContextComparisonAt Σ nArg ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_neutral Σ Γ t (nfApp r sa sb nf nDom nCod nArg) T s ->
  deep_neutral Σ Δ u (nfApp r' sa' sb' mf mDom mCod mArg) T' s' ->
  normal_form_eqb Σ (nfApp r sa sb nf nDom nCod nArg)
    (nfApp r' sa' sb' mf mDom mCod mArg) = true ->
  convSpec0 typing Σ Γ  t u T.
Proof.
  intros hDomain hCodomain hFunction hArgument hm hl hr e.
  destruct (normal_derivation_neutral_app_inv hl) as [na [A [B [f [a [S [Tf [-> [er [hj [hft [hf [hA [hB ha]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_app_inv hr) as [na' [A' [B' [g [b [S' [Tg [-> [er' [hj' [hgt [hg [hA' [hB' hb]]]]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArg].
  apply andb_true_iff in e0 as [e0 eCod].
  apply andb_true_iff in e0 as [e0 eDom].
  apply andb_true_iff in e0 as [e0 eFn].
  apply andb_true_iff in e0 as [e0 eSB].
  apply andb_true_iff in e0 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (normal_derivation_typing Σ _ hl) as ht.
  pose proof (typing_wf_local ht) as hwΓ.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB)) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwR.
  pose proof (hDomain Γ Δ A A' mDom sa sa' hm hA hA' eDom) as chA.
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chA) as hmCod.
  pose proof (hCodomain (Γ ,, vass na sa A) (Δ ,, vass na' sa' A')
    B B' mCod sb sb' hmCod hB hB' eCod) as chB.
  (* The two heads are compared at their OWN types, which the nodes' stored
     products need only be convertible to, so the comparison is retyped at the
     left node's product; unicity of typing up to conversion is what connects
     the two. *)
  pose proof (hFunction Γ Δ f g Tf Tg S S' mf hm hf hg eFn) as cF0.
  pose proof (conversion_retype wfΣ cF0 hft) as cF.
  pose proof (hArgument Γ Δ a b A A' mArg nDom mDom
    sa sa' A hm ha hb eArg (normal_derivation_typing Σ _ ha)) as cArg.
  pose proof (conv_typing wfΣ _  _ _ _ cF).2 as hgL.
  pose proof (conv_typing wfΣ _  _ _ _ cArg).2 as hbA.
  pose proof (deep_type_has_type Σ _ _ _ _ hB) as tB.
  assert (huL : typing Σ Γ (tApp na sa sb A B g b) (B{0 := b})).
  { eapply type_App; [exact hj|exact tB|exact hgL|exact hbA]. }
  (* First the head and the argument, at the left node. *)
  pose proof (normal_app_comparison_step_of_result_conv wfΣ Γ na na
    sa sa sb sb A A B B f g a b T hj tB
    (conv_Refl typing Σ Γ  A (tSort sa) (unlift_TypUniv hj))
    (conv_Refl typing Σ _  B (tSort sb) tB) cF cArg ht huL eq_refl
    (normal_sort_eqb_refl Σ sa) (normal_sort_eqb_refl Σ sb)) as c1.
  (* Then the node, whose codomain is related to the right one up to lifts. *)
  pose proof (normal_app_codomain_transport wfΣ Γ Δ na na' sa sa' sb sb'
    A A' B B' g b hm hmCod hj tB hj' (deep_type_has_type Σ _ _ _ _ hB')
    hgL hgt hbA (chain_sym chB)) as c2.
  pose proof (typing_unique_path wfΣ Γ _ _ _ huL
    (conv_typing wfΣ _  _ _ _ c1).2) as hP.
  pose proof (conversion_along_conv_path Γ  _ _ _ _ hP c2) as c2T.
  eapply conv_Trans; [exact (typing_closed_context ht)|exact c1|exact c2T].
Qed.

Theorem deep_neutral_app_context_comparison_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nf nDom nCod nArg :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeElUpperAt Σ nCod ->
  DeepNeutralContextComparisonAt Σ nf ->
  DeepNormalContextComparisonAt Σ nArg ->
  DeepNeutralContextComparisonAt Σ (nfApp r sa sb nf nDom nCod nArg).
Proof.
  intros hDomain hCodomain hFunction hArgument.
  intros Γ Δ t u A B s s' m hm ht hu e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  exact (normal_neutral_app_comparison_step wfΣ Γ Δ t u
    r r0 sa domain_sort sb codomain_sort nf m1 nDom m2 nCod m3 nArg m4
    A B s s' (deep_type_el_upper_chain wfΣ nDom hDomain)
    (deep_type_el_upper_chain wfΣ nCod hCodomain)
    hFunction hArgument hm ht hu e).
Qed.

(** The inductive case at the type level, with the right instance recovered
    from the comparison rather than given. *)
Theorem deep_type_ind_args_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) i u n :
  args_comparison_sound Σ n ->
  DeepTypeContextComparisonAt Σ (nfInd i (normal_instance u) n).
Proof.
  intros hat Γ Δ A B m S S' hm hA hB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  exact (deep_type_ind_args_context_sound wfΣ Γ Δ A B i u v n m2 S S'
    hm hA hB e hat).
Qed.

(** A neutral comparison also settles the type judgment: a type whose form is
    neutral reduces to a neutral at a sort, and the sort the type derivation
    records is the one the conversion is retyped at. *)
Theorem deep_type_of_neutral_context_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  neutral_nf n = true ->
  DeepNeutralContextComparisonAt Σ n ->
  DeepTypeContextComparisonAt Σ n.
Proof.
  intros hn hNeutral Γ Δ A B m S S' hm hA hB e.
  unfold deep_type in hA. depelim hA.
  eapply (deep_type_reduction_comparison_step wfΣ hm hA1 hA2 hB e).
  intros Δ0 X p R hm0 hX ep.
  destruct (deep_type_whnf_neutral_inv Γ A' n S hn hA2)
    as [TL [UL hNL]].
  destruct (deep_type_whnf_neutral_inv Δ0 X p R
    (neutral_nf_eqb Σ n p hn ep) hX) as [TR [UR hNR]].
  pose proof (hNeutral Γ Δ0 A' X TL TR UL UR p
    hm0 hNL hNR ep) as cMid.
  exact (normal_conversion_retype wfΣ
    (normal_derivation_type_sorting Σ _ hA2) cMid).
Qed.

(** A product type compared from the comparisons of its components, which is
    the type-level counterpart of the abstraction case. *)
(** Two types whose forms agree strictly and whose sorts agree are
    convertible at that sort: the comparison up to lifts gives the two lifts
    to the sort itself convertible there, and both lifts are trivial. *)
Lemma deep_type_upper_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  DeepTypeElUpperAt Σ n ->
  (forall Γ Δ A B m S S', normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    normal_form_eqb Σ n m = true -> normal_sort_eqb Σ S S' = true) ->
  DeepTypeContextComparisonAt Σ n.
Proof.
  intros hUp hS Γ Δ A B m S S' hm hA hB e.
  pose proof (hS Γ Δ A B m S S' hm hA hB e) as eSS'.
  pose proof (normal_form_eqb_el Σ n m S S' e eSS') as el.
  destruct (hUp Γ Δ A B m S S' hm hA hB el) as [_ cUp].
  pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
  pose proof (normal_ctx_bridge_typing wfΣ hm
    (deep_type_has_type Σ _ _ _ _ hB)) as tB.
  pose proof (typing_wf_sort wfΣ tA) as wS.
  assert (eS : eq_sort Σ  S S') by now apply normal_sort_eqb_spec.
  assert (lS'S : leq_sort (global_ext_constraints Σ) S' S).
  { apply eq_leq_sort. symmetry. exact eS. }
  assert (lSS : leq_sort (global_ext_constraints Σ) S S) by reflexivity.
  assert (eSS : eq_sort Σ  S S) by reflexivity.
  assert (eS'S : eq_sort Σ  S' S) by (symmetry; exact eS).
  pose proof (cUp S wS lSS lS'S) as c.
  pose proof (conv_up_refl typing Σ Γ  A S S tA wS eSS) as cA.
  pose proof (conv_up_refl typing Σ Γ  B S' S tB wS eS'S) as cB.
  pose proof (typing_closed_context tA) as hcl.
  eapply conv_Trans; [exact hcl|exact (conv_Sym _ _ _  _ _ _ cA)|].
  eapply conv_Trans; [exact hcl|exact c|exact cB].
Qed.

(** A product compared strictly: the clause pins the two product sorts
    together, each certificate pins its sort to its product sort, and the
    comparison up to lifts collapses at that sort. *)
Theorem deep_type_product_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) r sa sb nDom nCod :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeElUpperAt Σ nCod ->
  DeepTypeContextComparisonAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDom hCodUp.
  apply (deep_type_upper_context_comparison wfΣ);
    [exact (deep_type_el_prod_upper wfΣ r sa sb nDom nCod hDom hCodUp)|].
  intros Γ Δ A B m S S' hm hA hB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [e _].
  apply andb_true_iff in e as [_ eProd].
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA) as [A' [_ hAwh]].
  destruct (deep_type_whnf_product_inv Γ A' r sa sb nDom nCod S hAwh)
    as [na [Dom [Cod [_ [_ [_ [eS _]]]]]]].
  destruct (deep_type_reduction_certificate Σ Δ B _ S' hB) as [B' [_ hBwh]].
  destruct (deep_type_whnf_product_inv Δ B' r0 domain_sort codomain_sort
    m1 m2 S' hBwh) as [na' [Dom' [Cod' [_ [_ [_ [eS' _]]]]]]].
  eapply normal_sort_eqb_trans; [exact eS|].
  eapply normal_sort_eqb_trans; [exact eProd|].
  now apply normal_sort_eqb_sym.
Qed.

(** The two comparisons of a product, of a lift and of a form compared
    strictly after erasing the other side's lifts. *)
Lemma deep_type_product_both {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) r sa sb nDom nCod :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeElUpperAt Σ nCod ->
  DeepTypeBothAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDom hCodUp. split.
  - exact (deep_type_product_context_comparison wfΣ r sa sb nDom nCod hDom hCodUp).
  - exact (deep_type_el_prod_upper wfΣ r sa sb nDom nCod hDom hCodUp).
Qed.

Lemma deep_type_up_both {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) s s' nA :
  DeepTypeContextComparisonAt Σ nA ->
  DeepTypeElUpperAt Σ nA ->
  DeepTypeBothAt Σ (nfUp s s' nA).
Proof.
  intros hA hAUp. split.
  - exact (deep_type_up_context_comparison wfΣ s s' nA hA).
  - exact (deep_type_el_up_upper wfΣ s s' nA hAUp).
Qed.

Lemma deep_type_core_both {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  nf_el_core n = true ->
  DeepTypeContextComparisonAt Σ n ->
  DeepTypeBothAt Σ n.
Proof.
  intros hcore h. split; [exact h|exact (deep_type_el_core_upper wfΣ n hcore h)].
Qed.

Lemma deep_type_of_neutral_both {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  neutral_nf n = true ->
  DeepNeutralContextComparisonAt Σ n ->
  DeepTypeBothAt Σ n.
Proof.
  intros hneu h. apply (deep_type_core_both wfΣ).
  - destruct n; cbn in hneu |- *; first [discriminate hneu|reflexivity].
  - exact (deep_type_of_neutral_context_sound wfΣ n hneu h).
Qed.

Lemma deep_type_ind_args_both {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) i u n :
  args_comparison_sound Σ n ->
  DeepTypeBothAt Σ (nfInd i (normal_instance u) n).
Proof.
  intro h. apply (deep_type_core_both wfΣ); [reflexivity|].
  exact (deep_type_ind_args_context_comparison wfΣ i u n h).
Qed.

(** An inductive node compared as a term: both sides reduce to a fully applied
    inductive, and the comparison of the two as types carries over. *)
Theorem deep_normal_ind_args_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) i u n :
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfInd i (normal_instance u) n).
Proof.
  intros hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_ind_reduction_certificate Σ Γ t A nA s i u n ht)
    as [t' [TL [args [S [U [hrA [hrT [-> [hrS hW]]]]]]]]].
  destruct (deep_normal_ind_reduction_certificate Σ Δ w B mA s' i v m2 hw)
    as [w' [TR [args' [S' [U' [hrB [hrW [-> [hrS' hW']]]]]]]]].
  pose proof (deep_type_whnf_to_type Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) n) S (dn_whnf_ind Σ Γ i u args)
    (deep_normal_whnf_ind_as_type Σ Γ i u args S U n hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ (tInd i v args')
    (nfInd i (normal_instance v) m2) S' (dn_whnf_ind Σ Δ i v args')
    (deep_normal_whnf_ind_as_type Σ Δ i v args' S' U' m2 hW')) as hB.
  pose proof (deep_type_ind_args_context_sound wfΣ Γ Δ
    (tInd i u args) (tInd i v args') i u v n m2 S S'
    hm hA hB e hat) as cInd.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tInd i u args) (tInd i v args') TL TR T s s'
    hm hrT hrW (raises_conv hrS cInd) hT).
Qed.

(** A product compared as a term, by the same route. *)
Theorem deep_normal_product_context_comparison
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nDom nCod :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeElUpperAt Σ nCod ->
  DeepNormalContextComparisonAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDom hCodUp Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_product_reduction_certificate Σ Γ t A nA s
    r sa sb nDom nCod ht)
    as [t' [TL [na [Dom [Cod [S [U [hrA [hrT [-> [er [hrS hW]]]]]]]]]]]].
  destruct (deep_normal_product_reduction_certificate Σ Δ w B mA s'
    r0 domain_sort codomain_sort m1 m2 hw)
    as [w' [TR [na' [Dom' [Cod' [S' [U' [hrB [hrW [-> [er' [hrS' hW']]]]]]]]]]]].
  subst r r0.
  pose proof (deep_normal_whnf_product_as_type Σ Γ na sa sb Dom Cod
    S U nDom nCod hW) as hA.
  pose proof (deep_normal_whnf_product_as_type Σ Δ na'
    domain_sort codomain_sort Dom' Cod' S' U' m1 m2 hW') as hB.
  pose proof (deep_type_product_context_comparison wfΣ
    na.(binder_relevance) sa sb nDom nCod hDom hCodUp
    Γ Δ (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S S'
    hm
    (deep_type_whnf_to_type Σ Γ (tProd na sa sb Dom Cod)
      (nfProd na.(binder_relevance) sa sb nDom nCod) S
      (dn_whnf_prod Σ Γ na sa sb Dom Cod) hA)
    (deep_type_whnf_to_type Σ Δ
      (tProd na' domain_sort codomain_sort Dom' Cod')
      (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S'
      (dn_whnf_prod Σ Δ na' domain_sort codomain_sort Dom' Cod') hB)
    e) as cProd.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    TL TR T s s' hm hrT hrW (raises_conv hrS cProd) hT).
Qed.

(** A neutral comparison lifts to the normal judgment without any restriction
    on the contexts or on the types: each side's reduction certificate carries
    the typing of its source, and uniqueness of typing moves the conversion
    from the neutral's own type to the one the caller asks for. *)
Theorem deep_normal_of_neutral_context_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) n :
  neutral_nf n = true ->
  DeepNeutralContextComparisonAt Σ n ->
  DeepNormalContextComparisonAt Σ n.
Proof.
  intros hn hNeutral Γ Δ t u A B m nA mA s s' T hm ht hu e hT.
  pose proof (neutral_nf_eqb Σ n m hn e) as hmNeutral.
  destruct (deep_normal_neutral_reduction_certificate Σ Γ t n A nA s hn ht)
    as [t' [TL [AL [nAL [sAL [hrT [hL hAL]]]]]]].
  destruct (deep_normal_neutral_reduction_certificate Σ Δ u m B mA s'
    hmNeutral hu) as [u' [TR [AR [nAR [sAR [hrU [hR hAR]]]]]]].
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htTL cT].
  pose proof (hNeutral Γ Δ t' u' AL AR sAL sAR m hm hL hR e) as cMid.
  pose proof (normal_derivation_typing Σ _ hL) as htAL.
  pose proof (conv_typing wfΣ _  _ _ _ cT).2 as htTL'.
  pose proof (conversion_along_conv_path Γ  t' u' AL TL
    (typing_unique_path wfΣ Γ t' AL TL htAL htTL') cMid) as cMidTL.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t u t' u'
    TL TR T s s' hm hrT hrU cMidTL hT).
Qed.

(** Proof irrelevance across bridged contexts.  The right proof is retyped at
    the left proposition, which the conversion of the two propositions
    provides. *)
Lemma deep_normal_proof_context_retype_of_type_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B p q nA mA sa sb T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfProof p) A nA sa ->
  deep_normal Σ Δ u (nfProof q) B mA sb ->
  convSpec0 typing Σ Γ  A B (tSort sSProp) ->
  typing Σ Γ t T -> convSpec0 typing Σ Γ  t u T.
Proof.
  intros hm ht hu cAB hT.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  destruct (normal_derivation_proof_sound Σ _ ht p eq_refl) as [htA hiA].
  destruct (normal_derivation_proof_sound Σ _ hu q eq_refl) as [huB _].
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  assert (huA : typing Σ Γ u A).
  { eapply type_Conv; [exact huBΓ|
      exact (deep_type_has_type Σ Γ A p sSProp hA)|].
    now apply conv_Sym. }
  assert (cProof : convSpec0 typing Σ Γ  t u A)
    by now apply conv_PI.
  exact (conversion_along_conv_path Γ  t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cProof).
Qed.

Theorem deep_normal_proof_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) p :
  DeepTypeContextComparisonAt Σ p ->
  DeepNormalContextComparisonAt Σ (nfProof p).
Proof.
  intros hp Γ Δ t u A B m nA mA s s' T hm ht hu e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hu m eq_refl) as hB.
  pose proof (hp Γ Δ A B m sSProp sSProp hm hA hB e) as cAB.
  exact (deep_normal_proof_context_retype_of_type_conv wfΣ Γ Δ t u A B
    p m nA mA s s' T hm ht hu cAB hT).
Qed.

(** The eta step across bridged contexts.  The right abstraction is typed in
    its own context and moved to the left one, where the two eta expansions are
    compared at the left product. *)
Theorem normal_whnf_lambda_context_comparison_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ f g TL TR nTL nTR S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepTypeElUpperAt Σ nCod ->
  DeepNormalContextComparisonAt Σ nBody ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) TL nTL S ->
  deep_normal_whnf Σ Δ g (nfLambda r' sa' sb' mDom mCod mBody) TR nTR S' ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod nBody)
    (nfLambda r' sa' sb' mDom mCod mBody) = true ->
  convSpec0 typing Σ Γ  f g TL.
Proof.
  intros hDomain hCodomain hCodUp hBodyCompare hm hl hr e.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S
    r sa sb nDom nCod nBody hl)
    as [na [Dom [Cod [eTL [eNL [er [tf [tPi [eS
      [hDom [hCod hBodyL]]]]]]]]]]].
  destruct (deep_normal_whnf_lambda_inv Σ Δ g TR nTR S'
    r' sa' sb' mDom mCod mBody hr)
    as [na' [Dom' [Cod' [eTR [eNR [er' [tg [tPi'
      [eS' [hDom' [hCod' hBodyR]]]]]]]]]]].
  subst TL TR nTL nTR r r'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [ePi eBody].
  apply andb_true_iff in ePi as [e0 eCod].
  apply andb_true_iff in e0 as [e1 eDom].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod) as tCod.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod') as tCod'.
  pose proof (typing_wf_local tCod) as hwL.
  pose proof (typing_wf_local tCod') as hwR.
  pose proof (All_local_env_tip hwL).2 as hj.
  destruct (hDomain Γ Δ Dom Dom' mDom sa sa' hm hDom hDom' eDom)
    as [[cd [lcd lcd']] cUpDom].
  pose proof (deep_type_el_upper_chain wfΣ nDom hDomain Γ Δ Dom Dom' mDom sa sa'
    hm hDom hDom' eDom) as chDom.
  pose proof (normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chDom) as hmBody.
  destruct (hCodUp (Γ ,, vass na sa Dom) (Δ ,, vass na' sa' Dom')
    Cod Cod' mCod sb sb' hmBody hCod hCod' eCod) as [[c0 [lc0 lc0']] cUpCod].
  pose proof (hBodyCompare
    (Γ ,, vass na sa Dom) (Δ ,, vass na' sa' Dom')
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0))
    Cod Cod' mBody nCod mCod sb sb' Cod
    hmBody hBodyL hBodyR eBody
    (normal_derivation_typing Σ _ hBodyL)) as cBody.
  pose proof (normal_ctx_bridge_typing wfΣ hm tg) as tgΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm tPi') as tPiΓ.
  pose proof (annotated_prod_decl tPiΓ) as hj'.
  pose proof (inversion_Prod_codom tPiΓ) as tCod'Γ.
  (* The common upper sort of the two products. *)
  pose proof (typing_wf_sort wfΣ (deep_type_has_type Σ _ _ _ _ hDom)) as wsa.
  pose proof (typing_wf_sort wfΣ (deep_type_has_type Σ _ _ _ _ hDom')) as wsa'.
  pose proof (typing_wf_sort wfΣ tCod) as wsb.
  pose proof (typing_wf_sort wfΣ tCod') as wsb'.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa sb) as lsb.
  pose proof (leq_sort_product (global_ext_constraints Σ) sa' sb') as lsb'.
  assert (lc0P : leq_sort (global_ext_constraints Σ) c0 (Sort.sort_of_product sa sb))
    by (transitivity sb; assumption).
  assert (lc0P' : leq_sort (global_ext_constraints Σ) c0
    (Sort.sort_of_product sa' sb')) by (transitivity sb'; assumption).
  destruct (leq_sort_sup_of_common _ c0 _ _ lc0P lc0P') as [lPU lPU'].
  set (U := Sort.sup (Sort.sort_of_product sa sb) (Sort.sort_of_product sa' sb'))
    in *.
  pose proof (wf_sort_sup (wf_sort_product wsa wsb) (wf_sort_product wsa' wsb'))
    as wU.
  change (wf_sort Σ U) in wU.
  assert (lsbU : leq_sort (global_ext_constraints Σ) sb U)
    by (transitivity (Sort.sort_of_product sa sb); assumption).
  assert (lsbU' : leq_sort (global_ext_constraints Σ) sb' U)
    by (transitivity (Sort.sort_of_product sa' sb'); assumption).
  pose proof (cUpCod U wU lsbU lsbU') as cCodU.
  (* The chain between the two products, through [U]. *)
  pose proof (typing_retype_sort_eqb wfΣ (wf_sort_product wsa wsb)
    (normal_sort_eqb_sym _ _ _ eS) tPi) as tPiP.
  pose proof (typing_retype_sort_eqb wfΣ (wf_sort_product wsa' wsb')
    (normal_sort_eqb_sym _ _ _ eS') tPiΓ) as tPiP'.
  pose proof (conv_up_Prod typing Σ Γ  na Dom Cod sa sb U hj tCod wU lPU)
    as cL.
  pose proof (conv_up_Prod typing Σ Γ  na' Dom' Cod' sa' sb' U
    hj' tCod'Γ wU lPU') as cR.
  pose proof (prod_lifted_comparison wfΣ Γ na na' sa sa' sb sb' cd U
    Dom Dom' Cod Cod' hj hj' eRel tCod chDom lcd lcd' cUpDom wU lPU lPU'
    cCodU (conv_typing wfΣ _  _ _ _ cL).2
    (conv_typing wfΣ _  _ _ _ cR).2) as cMidU.
  assert (chPi : Chain Σ Γ (tProd na sa sb Dom Cod)
    (tProd na' sa' sb' Dom' Cod')).
  { apply (chain_raise tPiP wU lPU).
    apply (chain_cons (existT _ U cL)).
    apply (chain_cons (existT _ U cMidU)).
    apply (chain_cons (existT _ U (conv_Sym typing Σ Γ  _ _ _ cR))).
    apply (chain_lower tPiP' wU lPU').
    apply chain_nil. }
  pose proof (type_chain_with_sortings (chain_sym chPi)
    (chain_target_sortings_of wfΣ (chain_sym chPi)) g tgΓ) as tgLeft.
  (* The right node's body under the left binder, with the left annotations:
     the two applications of the weakened [g] to the bound variable. *)
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL tgLeft) as tgL1.
  pose proof (weakening Σ Γ [vass na sa Dom] g _ wfΣ hwL tgΓ) as tgR1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL tPi) as tPiL1.
  pose proof (weakening Σ Γ [vass na sa Dom] _ _ wfΣ hwL tPiΓ) as tPiR1.
  cbn in tgL1, tgR1, tPiL1, tPiR1.
  pose proof (annotated_prod_decl tPiL1) as hjL1.
  pose proof (annotated_prod_decl tPiR1) as hjR1.
  pose proof (inversion_Prod_codom tPiL1) as tCodL1.
  pose proof (inversion_Prod_codom tPiR1) as tCodR1.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hwL eq_refl) as hRel.
  cbn in hRel.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na sa Dom]) hwL chDom)
    as chDom1.
  cbn in chDom1.
  pose proof (weakening_convSpec0 (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hwL (typing_closed_context tCod) cCodU)
    as cCodU1.
  cbn in cCodU1.
  pose proof (normal_ctx_bridge_vass_chain wfΣ (normal_ctx_bridge_refl hwL)
    (typing_wf_local tCodL1) (typing_wf_local tCodR1) chDom1)
    as hmCod1.
  pose proof (normal_ctx_bridge_typing wfΣ hmCod1 tCodR1) as tCodR1L.
  pose proof (chain_of_upper _ _ _ sb' sb U tCodR1L tCodL1 wU lsbU' lsbU
    (conv_Sym typing Σ _  _ _ _ cCodU1)) as chCod1.
  pose proof (normal_app_codomain_transport wfΣ _ _ na na' sa sa' sb sb'
    (lift0 1 Dom) (lift0 1 Dom') (lift 1 1 Cod) (lift 1 1 Cod')
    (lift0 1 g) (tRel 0) (normal_ctx_bridge_refl hwL) hmCod1
    hjL1 tCodL1 hjR1 tCodR1 tgL1 tgR1 hRel chCod1) as cTransport.
  rw normal_lift_subst_rel0 in cTransport.
  assert (cCanonical : convSpec0 typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod).
  { pose proof (conv_typing wfΣ _  _ _ _ cBody).1 as tBody.
    eapply conv_Trans; [exact (typing_closed_context tBody)|exact cBody|].
    now apply conv_Sym. }
  eapply conv_η_fun; [exact hj|exact tCod|
    exact tf|exact tgLeft|exact cCanonical].
Qed.

Theorem deep_normal_lambda_context_comparison_step
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nDom nCod nBody :
  DeepTypeElUpperAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepTypeElUpperAt Σ nCod ->
  DeepNormalContextComparisonAt Σ nBody ->
  DeepNormalContextComparisonAt Σ (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hDomain hCodomain hCodUp hBodyCompare
    Γ Δ f g A B m nA mA S S' T hm hf hg e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_lambda_reduction_certificate Σ Γ f A nA S
    r sa sb nDom nCod nBody hf) as [f' [TL [hrF hF]]].
  destruct (deep_normal_lambda_reduction_certificate Σ Δ g B mA S'
    r0 domain_sort codomain_sort m1 m2 m3 hg) as [g' [TR [hrG hG]]].
  pose proof (normal_whnf_lambda_context_comparison_step wfΣ Γ Δ f' g'
    TL TR nA mA S S' r r0 sa sb domain_sort codomain_sort
    nDom nCod nBody m1 m2 m3
    hDomain hCodomain hCodUp hBodyCompare hm hF hG e) as cMid.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ f g f' g'
    TL TR T S S' hm hrF hrG cMid hT).
Qed.

(** A projection node compared across bridged contexts.  The parameters and
    the scrutinee are compared by their own soundness, the congruence rule
    settles those two, and the instance and field sort recorded on the node are
    then transported by the alpha rule, for which the right projection has to
    be retyped at the left field type. *)
Theorem deep_neutral_proj_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) p u nparams sp nc :
  args_comparison_sound Σ nparams ->
  DeepNeutralContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ (nfProj p (normal_instance u) nparams sp nc).
Proof.
  intros hpar hscrut Γ Δ t w A B s s' m hm ht hw e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eScrut].
  apply andb_true_iff in e0 as [e1 eSort].
  apply andb_true_iff in e1 as [e2 eParams].
  apply andb_true_iff in e2 as [eProj eInst].
  apply eqb_eq in eProj. subst projection.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (normal_derivation_neutral_proj_inv ht) as
    [u0 [params [c [md [id [cd [pd [sr [nI [nfield [Tc [src [-> [eu0 [hd [hlen [hI [hargs [hct [hc [hfield hsort]]]]]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (normal_derivation_neutral_proj_inv hw) as
    [v0 [params' [c' [md' [id' [cd' [pd' [sr' [nI' [nfield' [Tc' [src' [-> [ev0 [hd' [hlen' [hI' [hargs' [hct' [hc' [hfield' hsort']]]]]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in ev0. subst v0.
  destruct (annotated_projection_unique hd hd') as [-> [-> [-> ->]]].
  (* The two scrutinees are compared at their OWN types, which the nodes'
     stored inductive types need only be convertible to, so the comparison is
     retyped at the left node's. *)
  pose proof (hscrut Γ Δ c c' Tc Tc' src src' m3 hm hc hc' eScrut) as cScrut0.
  pose proof (conversion_retype wfΣ cScrut0 hct) as cScrut.
  pose proof hct as htc.
  pose proof (normal_derivation_typing Σ _ hargs) as hiL.
  pose proof (deep_args_sound_pairwise Σ Γ Δ params params' _ _ nparams m2
    hargs hargs' eParams hpar) as hpairs.
  pose proof (conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ params params'
    _ hm hiL hpairs) as hTyped.
  cbn [normalization_typing] in htc, hiL.
  pose proof (conv_boundary_cstr_telescope (typing_wf_local htc) (proj1 hd)
    (annotated_scrutinee_instance (proj1 (proj1 hd)) htc)) as hwpars.
  assert (hwP : wf_local Σ (Γ ,,, subst_instance u md'.(ind_params))).
  { unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    exact (All_local_env_app_inv hwpars).1. }
  destruct (conv_ctx_inst_subslet hwP hTyped)
    as [hiR [ss [ss' [hcs [hcs' hsub2]]]]].
  pose proof (@conv_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    convSpec0 typing Σ Δ0  t0 u0 A0) Γ Γ params params' _ hTyped
    (fun t0 u0 A0 h => h.1)) as hConvArgs.
  pose proof (projection_scrutinee_right hd hiR hConvArgs htc
    (conv_typing wfΣ _  _ _ _ cScrut).2) as htcu'.
  pose proof (deep_type_has_type Σ _ _ _ _ hfield) as hA0sort.
  assert (cStep : convSpec0 typing Σ Γ
    (tProj p u params sp c) (tProj p u params' sp c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])).
  { eapply conv_Proj;
      [exact hd|apply eq_sort_refl|exact (typing_wf_sort wfΣ hA0sort)
      |apply cmp_universe_instance_refl; intro z; reflexivity
      |exact (annotated_scrutinee_instance (proj1 (proj1 hd)) htc)
      |exact (annotated_scrutinee_instance (proj1 (proj1 hd)) htc)
      |exact hlen|exact hA0sort|exact hConvArgs|exact cScrut|exact hsort]. }
  pose proof (declared_projection_sorting hd htcu' hlen' hiR) as hM0su.
  assert (hM0sp : typing Σ Γ
    (subst0 (c' :: List.rev params') (proj_type pd')@[u]) (tSort sp)).
  { eapply (typing_retype_sort_eqb wfΣ);
      [exact (typing_wf_sort wfΣ hA0sort)| |exact hM0su].
    apply normal_sort_eqb_spec. now symmetry. }
  assert (htMid : typing Σ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Proj;
      [exact hd|exact (annotated_scrutinee_instance (proj1 (proj1 hd)) htcu')
      |exact htcu'|exact hlen'|exact hiR|exact hM0sp|exact hsort]. }
  pose proof (normal_ctx_bridge_typing wfΣ hm
    (deep_type_has_type Σ _ _ _ _ hfield')) as hB0sort.
  assert (hsu : eq_sort Σ (subst_instance_sort u (proj_sort pd')) field_sort).
  { etransitivity;
      [exact (compare_sort_instances_agree (proj_sort pd')
        (proj1 (normal_instance_eqb_spec Σ u v) eInst))|exact hsort']. }
  pose proof (normal_projection_field_instance_conv wfΣ hd
    (proj1 (normal_instance_eqb_spec Σ u v) eInst)
    (annotated_scrutinee_instance (proj1 (proj1 hd))
       hct')
    htcu' hlen' hiR) as cMB.
  assert (htwΔ : typing Σ Δ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[v])).
  { eapply type_Proj;
      [exact hd
      |exact (annotated_scrutinee_instance (proj1 (proj1 hd))
                hct')
      |exact hct'|exact hlen'|
       exact (normal_derivation_typing Σ _ hargs')|
       exact (deep_type_has_type Σ _ _ _ _ hfield')|exact hsort']. }
  assert (htw : typing Σ Γ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Conv;
      [exact (normal_ctx_bridge_typing wfΣ hm htwΔ)|exact hM0su|].
    now apply conv_Sym. }
  pose proof (conv_typing wfΣ _  _ _ _ cStep) as [htA0 htMidA0].
  pose proof (typing_unique_path wfΣ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMid htMidA0) as hpath.
  pose proof (typing_along_conv_path Γ (tProj p v params' field_sort c')
    _ _ hpath htw) as htwA0.
  pose proof (normal_projection_annotation_alpha wfΣ Γ p u v params'
    sp field_sort c' (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMidA0 htwA0 eInst eSort) as cAlpha.
  pose proof (conv_Trans typing Σ Γ
    (tProj p u params sp c) (tProj p u params' sp c')
    (tProj p v params' field_sort c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    (typing_closed_context htA0) cStep cAlpha) as cFull.
  exact (conversion_along_conv_path Γ
    (tProj p u params sp c) (tProj p v params' field_sort c') _ A
    (typing_unique_path wfΣ Γ (tProj p u params sp c) _ A htA0
      (normal_derivation_typing Σ _ ht)) cFull).
Qed.

(** Inversion for a context walk: the shape of the context determines the
    shape of its normal form and exposes the derivations of the components. *)
Definition normal_context_inv_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      (Δ = [] -> n = nfNil) ×
      (forall na s A Θ, Δ = vass na s A :: Θ ->
        ∑ nA nΘ,
          n = nfCons (nfAssum na.(binder_relevance) s nA) nΘ ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s) ×
      (forall na s b A Θ, Δ = vdef na s b A :: Θ ->
        ∑ nA nb nΘ,
          n = nfCons (nfDef na.(binder_relevance) s nA nb) nΘ ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s ×
          deep_normal Σ (Γ ,,, Θ) b nb A nA s)
  | _ => unit
  end.

Lemma normal_derivation_context_inv {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_context_inv_property Σ j.
Proof.
  induction h; cbn [normal_context_inv_property] in *; try exact tt.
  - split; [reflexivity|].
    split; intros; discriminate.
  - split; [intro eq; discriminate eq|].
    split.
    + intros na0 s0 A0 Θ eq. injection eq as <- <- <- <-.
      exists nA, nΔ. exact (eq_refl, (h1, h2)).
    + intros; discriminate.
  - split; [intro eq; discriminate eq|].
    split.
    + intros; discriminate.
    + intros na0 s0 b0 A0 Θ eq. injection eq as <- <- <- <- <-.
      exists nA, nb, nΔ. exact (eq_refl, (h1, (h2, h3))).
Qed.

(** A context whose declarations compare: each type by its own comparison,
    each let body by the comparison of its normal form. *)
Fixpoint context_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfAssum _ _ nA) tail =>
      DeepTypeContextComparisonAt Σ nA × context_comparison_sound Σ tail
  | nfCons (nfDef _ _ nA nb) tail =>
      DeepTypeContextComparisonAt Σ nA ×
      DeepNormalContextComparisonAt Σ nb ×
      context_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two contexts whose normal forms agree extend the bridge.  This is what
    lets a comparison go under the binders a case or a fixed point opens. *)
Theorem deep_context_bridge_ext {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ0 Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_move Σ Γ Ξ0 -> normal_ctx_data_eq Δ Ξ0 -> wf_local Σ Ξ0 ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  context_comparison_sound Σ nΘ ->
  ∑ Ξ, normal_ctx_move Σ (Γ ,,, Θ) (Ξ0 ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Ξ0 ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hm0 he0 hw0 hwL hwR hL hR e hsound.
  - pose proof ((normal_derivation_context_inv Σ _ hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exact (existT _ ([] : context) (hm0, (normal_ctx_data_eq_refl, hw0))).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_context_inv Σ _ hR).2.2 na' s' b' A' Θ'
          eq_refl) as [nA' [nb' [nΘ0 [-> _]]]].
        discriminate e.
      * destruct ((normal_derivation_context_inv Σ _ hR).2.1 na' s' A' Θ'
          eq_refl) as [nA' [nΘ0 [-> _]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_context_inv Σ _ hL).2.2 na sd b A Θ eq_refl)
        as [nA [nb [nΘ0 [-> [hΘ [hA hb]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl)
             as [nA' [nb' [nΘ0' [-> [hΘ' [hA' hb']]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eBody].
           apply andb_true_iff in e1 as [e2 eType].
           apply andb_true_iff in e2 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA [hNb hrest]].
           pose proof (All_local_env_tip hwL).1 as hwLΘ.
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app;
                 [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' eBody (normal_derivation_typing Σ _ hb)) as cb.
           destruct (normal_ctx_bridge_vdef_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA cb eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vdef na' sd b' A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> _]]].
           discriminate e.
    + destruct ((normal_derivation_context_inv Σ _ hL).2.1 na sd A Θ eq_refl)
        as [nA [nΘ0 [-> [hΘ hA]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl) as [nA' [nb' [nΘ0' [-> _]]]].
           discriminate e.
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> [hΘ' hA']]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eType].
           apply andb_true_iff in e1 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA hrest].
           pose proof (All_local_env_tip hwL).1 as hwLΘ.
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app;
                 [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           destruct (normal_ctx_bridge_vass_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vass na' sd A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
Qed.

Theorem deep_context_bridge {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  context_comparison_sound Σ nΘ ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros Θ' nΘ nΘ' [Ξ0 [hm0 [he0 hw0]]] hwL hwR hL hR e hsound.
  destruct (deep_context_bridge_ext wfΣ Γ Δ Ξ0 Θ Θ' nΘ nΘ'
    hm0 he0 hw0 hwL hwR hL hR e hsound) as [Ξ [hmΞ [heΞ hwΞ]]].
  exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
  unfold app_context. apply All2_app; [exact heΞ|exact he0].
Qed.

(** The same comparison, as a context conversion over the LEFT base.  The
    case congruence compares predicate contexts this way, and the declaration
    types of the right context with the left sorts form the middle context. *)
Theorem deep_context_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  context_comparison_sound Σ nΘ ->
  ∑ Ξ, conv_ctx Σ (Γ ,,, Θ) (Γ ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Γ ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hm hwL hwR hL hR e hsound.
  - pose proof ((normal_derivation_context_inv Σ _ hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exists ([] : context).
      exact (conv_ctx_refl hwL, (normal_ctx_data_eq_refl, hwL)).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_context_inv Σ _ hR).2.2 na' s' b' A' Θ'
          eq_refl) as [nA' [nb' [nΘ0 [-> _]]]].
        discriminate e.
      * destruct ((normal_derivation_context_inv Σ _ hR).2.1 na' s' A' Θ'
          eq_refl) as [nA' [nΘ0 [-> _]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_context_inv Σ _ hL).2.2 na sd b A Θ eq_refl)
        as [nA [nb [nΘ0 [-> [hΘ [hA hb]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl)
             as [nA' [nb' [nΘ0' [-> [hΘ' [hA' hb']]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eBody].
           apply andb_true_iff in e1 as [e2 eType].
           apply andb_true_iff in e2 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA [hNb hrest]].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hcΞ [heΞ hwΞ]]].
           pose proof (hmΘ := deep_context_bridge wfΣ Γ Δ Θ Θ' nΘ0 nΘ0'
             hm hwLΘ hwRΘ hΘ hΘ' eTail hrest).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' eBody (normal_derivation_typing Σ _ hb)) as cb.
           pose proof (conv_typing wfΣ _  _ _ _ cA).2 as hA'L.
           pose proof (conv_typing wfΣ _  _ _ _ cb).2 as hb'L.
           pose proof (hcΞ' := conv_ctx_sym hwLΘ hwΞ hcΞ).
           cbn in hjL. destruct hjL as [_ [sr [_ [[esr hr]]]]].
           cbn in esr. subst sr.
           assert (hwΞ' : wf_local Σ (Γ ,,, Ξ ,, vdef na' sd b' A')).
           { apply All_local_env_snoc; [exact hwΞ|].
             cbn. split.
             - apply (context_conversion_typing hcΞ' hwΞ).
               eapply type_Conv; [exact hb'L|exact hA'L|].
               eapply id; exact cA.
             - exists sd. split; [exact (context_conversion_typing hcΞ' hwΞ hA'L)|].
               constructor. split; [reflexivity|]. cbn. rw -eRel. exact hr. }
           exists (Ξ ,, vdef na' sd b' A'). split; [|split].
           ++ constructor; [exact hcΞ|].
              eapply all_decls_alpha_vdef; [exact eRel|apply eq_sort_refl| |].
              ** split; [exact cb|exact hb'L].
              ** split; [exact cA|exact hA'L].
           ++ apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
           ++ exact hwΞ'.
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> _]]].
           discriminate e.
    + destruct ((normal_derivation_context_inv Σ _ hL).2.1 na sd A Θ eq_refl)
        as [nA [nΘ0 [-> [hΘ hA]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl) as [nA' [nb' [nΘ0' [-> _]]]].
           discriminate e.
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> [hΘ' hA']]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eType].
           apply andb_true_iff in e1 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA hrest].
           pose proof (All_local_env_tip hwL) as [hwLΘ hjL].
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hcΞ [heΞ hwΞ]]].
           pose proof (hmΘ := deep_context_bridge wfΣ Γ Δ Θ Θ' nΘ0 nΘ0'
             hm hwLΘ hwRΘ hΘ hΘ' eTail hrest).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           pose proof (conv_typing wfΣ _  _ _ _ cA).2 as hA'L.
           pose proof (hcΞ' := conv_ctx_sym hwLΘ hwΞ hcΞ).
           cbn in hjL. destruct hjL as [_ [sr [_ [[esr hr]]]]].
           cbn in esr. subst sr.
           assert (hwΞ' : wf_local Σ (Γ ,,, Ξ ,, vass na' sd A')).
           { apply All_local_env_snoc; [exact hwΞ|].
             cbn. split; [exact tt|].
             exists sd. split; [exact (context_conversion_typing hcΞ' hwΞ hA'L)|].
             constructor. split; [reflexivity|]. cbn. rw -eRel. exact hr. }
           exists (Ξ ,, vass na' sd A'). split; [|split].
           ++ constructor; [exact hcΞ|].
              eapply all_decls_alpha_vass; [exact eRel|apply eq_sort_refl|].
              split; [exact cA|exact hA'L].
           ++ apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
           ++ exact hwΞ'.
Qed.

(** The branch types the walk visits, in the order it visits them. *)
Fixpoint case_branch_types ci md id p ptm (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) : list term :=
  match ctors, brs with
  | cdecl :: ctors', br :: brs' =>
      (case_branch_type ci.(ci_ind) md id p br ptm k cdecl).2
        :: case_branch_types ci md id p ptm (S k) ctors' brs'
  | _, _ => []
  end.

(** Inversion for a branch walk, keyed on the constructors it walks. *)
Definition normal_branches_inv_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      (ctors = [] -> brs = [] × n = nfNil) ×
      (forall cdecl ctors', ctors = cdecl :: ctors' ->
        ∑ br brs' s nctx nty nb nbs,
          brs = br :: brs' ×
          n = nfCons (nfBranch nctx nty nb) nbs ×
          deep_context Σ Γ
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1 nctx ×
          deep_type Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_normal Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            br.(bbody) nb
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_branches Σ Γ ci md id p (S k) ctors' brs' nbs)
  | _ => unit
  end.

Lemma normal_derivation_branches_inv {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_branches_inv_property Σ j.
Proof.
  induction h; cbn [normal_branches_inv_property] in *; try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq; discriminate eq|].
    intros cdecl0 ctors0 eq. injection eq as <- <-.
    exists br, brs, s, nctx, nty, nb, nbs.
    exact (eq_refl, (eq_refl, (h1, (h2, (h3, h4))))).
Qed.

(** Branches whose components compare: the context of each branch and its
    body. *)
Fixpoint branches_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfBranch nctx _ nb) tail =>
      context_comparison_sound Σ nctx ×
      DeepNormalContextComparisonAt Σ nb ×
      branches_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two branch walks whose normal forms agree compare branch by branch.  Each
    body is compared under the bridge its own branch context opens, and the
    stored contexts are the declared one up to names on both sides, which is
    what the congruence compares them by. *)
Theorem deep_branches_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ ci md id p p' :
  forall ctors k brs brs' nbs nbs' sx sy,
  normal_ctx_bridge Σ Γ Δ ->
  deep_branches Σ Γ ci md id p k ctors brs nbs ->
  deep_branches Σ Δ ci md id p' k ctors brs' nbs' ->
  branches_el_gen (normal_form_eqb Σ) Σ sx nbs sy nbs' = true ->
  branches_comparison_sound Σ nbs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs' ->
  conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A)
    Γ p brs brs'
    (case_branch_types ci md id p (case_predicate_term ci md id p) k ctors brs).
Proof.
  induction ctors as [|cdecl ctors ih];
    intros k brs brs' nbs nbs' sx sy hm hL hR e hsound halphaL halphaR.
  - destruct ((normal_derivation_branches_inv Σ _ hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_branches_inv Σ _ hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_branches_inv Σ _ hL).2 cdecl ctors eq_refl)
      as [br [brs0 [s [nctx [nty [nb [nbs0
        [-> [-> [hctx [hty [hbody hrest]]]]]]]]]]]].
    destruct ((normal_derivation_branches_inv Σ _ hR).2 cdecl ctors eq_refl)
      as [br' [brs0' [s' [nctx' [nty' [nb' [nbs0'
        [-> [-> [hctx' [hty' [hbody' hrest']]]]]]]]]]]].
    rw branches_el_gen_cons in e. cbn [branch_el_gen] in e.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eBody].
    apply andb_true_iff in e1 as [eCtx eType].
    cbn [branches_comparison_sound] in hsound.
    destruct hsound as [hCtxSound [hBodySound hrestSound]].
    depelim halphaL. depelim halphaR.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty)) as hwL.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty')) as hwR.
    pose proof (deep_context_bridge wfΣ Γ Δ _ _ nctx nctx'
      hm hwL hwR hctx hctx' eCtx hCtxSound) as hmBody.
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' s s'
      _ hmBody hbody hbody' eBody
      (normal_derivation_typing Σ _ hbody)) as cBody.
    cbn [case_branch_types]. constructor.
    + split.
      * transitivity (cstr_branch_context ci md cdecl); [exact a|now symmetry].
      * rw case_branch_type_fst (case_branch_context_eq a) in cBody.
        exact cBody.
    + exact (ih (S k) brs0 brs0' nbs0 nbs0' sx sy hm hrest hrest' eTail hrestSound
        halphaL halphaR).
Qed.

(** ** Re-annotating the sorts of a context

    A declaration comparison is indexed by ONE sort, which both declarations
    must record, so two contexts at equal universe instances are comparable
    only after the right one is given the left one's sort annotations.  This
    is the device [normal_ctx_move] already uses.  Nothing that a walk reads
    sees the annotations, so they are put back at the end. *)
Definition subst_instance_at (u v : Instance.t) (X : context) : context :=
  map (fun d =>
    {| decl_name := d.(decl_name);
       decl_body := option_map (subst_instance v) d.(decl_body);
       decl_type := subst_instance v d.(decl_type);
       decl_sort := subst_instance_sort u d.(decl_sort) |}) X.

Definition ctx_sorts_eq (Δ Δ' : context) : Type :=
  All2 (fun d d' => d.(decl_name) = d'.(decl_name) ×
    d.(decl_body) = d'.(decl_body) × d.(decl_type) = d'.(decl_type)) Δ Δ'.

(** A typing derivation reads the names, the bodies and the types of a
    context, and never a sort annotation: [urenaming] is the witness, since it
    compares exactly those three fields.  So the identity renaming carries a
    derivation from a context to one that differs only in its annotations. *)
Lemma urenaming_sorts_eq (P : nat -> bool) {Δ Δ' : context} :
  ctx_sorts_eq Δ Δ' -> urenaming P Δ Δ' ren_id.
Proof.
  intros h i decl _ hnth.
  destruct (All2_nth_error_Some _ _ h hnth) as [decl' [hnth' [en [eb et]]]].
  exists decl'. split; [exact hnth'|].
  unfold ren_id. repeat split.
  - rw en. apply eq_binder_annot_refl.
  - rw et. now apply rename_ext.
  - destruct decl as [na [b|] T sd]; cbn in eb |- *; [|exact I].
    rw -eb. cbn. now f_equal.
Qed.

Lemma typing_sorts_eq {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Δ Δ' t T} :
  ctx_sorts_eq Δ Δ' -> wf_local Σ Δ' -> typing Σ Δ t T -> typing Σ Δ' t T.
Proof.
  intros he hw ht.
  pose proof (h := typing_rename (Σ := Σ) (f := ren_id) hw
    (urenaming_sorts_eq _ he) ht).
  assert (e : forall x, rename ren_id x = x) by (intro x; apply rename_ren_id).
  now rw !e in h.
Qed.

(** The re-annotated context is well formed.  Its types are those of the right
    instance, so a derivation moves there by the transfer above; its
    annotations are those of the left, and the two instances being equal, the
    two sorts are convertible, so the recorded one types the same type. *)
Lemma wf_local_subst_instance_at {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ u v Θ :
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ (Γ ,,, subst_instance u Θ) ->
  wf_local Σ (Γ ,,, subst_instance v Θ) ->
  wf_local Σ (Γ ,,, subst_instance_at u v Θ).
Proof.
  intro hi.
  induction Θ as [|d Θ ih]; intros hu hv; [exact hv|].
  cbn in hu, hv |- *.
  apply All_local_env_tip in hu as [hwu hdu].
  apply All_local_env_tip in hv as [hwv hdv].
  pose proof (hw := ih hwu hwv).
  apply All_local_env_snoc; [exact hw|].
  assert (hcs : ctx_sorts_eq (Γ ,,, subst_instance v Θ)
    (Γ ,,, subst_instance_at u v Θ)).
  { unfold app_context. apply All2_app.
    - clear. induction Θ as [|d Θ ih]; [constructor|].
      constructor; [|exact ih].
      destruct d as [na' [b'|] T' sd']; cbn; repeat split; reflexivity.
    - clear. induction Γ as [|d Γ ih]; [constructor|].
      constructor; [|exact ih]. repeat split; reflexivity. }
  destruct hdu as [hbu [su [hTu [[esu hrelu]]]]].
  destruct hdv as [hb [s [hT [[es hrel]]]]].
  cbn in hTu, esu, hrelu, hT, es, hrel.
  rw -esu in hTu. rw -es in hT. rw -es in hrel.
  destruct d as [na [b|] T sd]; cbn in hb, hTu, hT, hrel |- *.
  all: assert (ecmp : eq_sort Σ  sd@[v] sd@[u])
    by (symmetry; exact (compare_sort_instances_agree sd hi)).
  all: pose proof (hT' := typing_sorts_eq wfΣ hcs hw hT);
       pose proof (wsu := typing_wf_sort wfΣ hTu);
       pose proof (wfΔ := typing_wf_local hT');
       assert (hTat : typing Σ (Γ ,,, subst_instance_at u v Θ) T@[v]
         (tSort sd@[u]))
         by (eapply type_Conv;
               [exact hT'|apply type_Sort; [exact wfΔ|exact wsu]|
                apply conv_Sort;
                  [exact wfΔ|exact (typing_wf_sort wfΣ hT')|exact wsu|
                   exact ecmp]]).
  - split; [exact (typing_sorts_eq wfΣ hcs hw hb)|].
    exists sd@[u]. split; [exact hTat|].
    constructor; split; [reflexivity|destruct sd; cbn in hrel |- *; exact hrel].
  - split; [exact tt|].
    exists sd@[u]. split; [exact hTat|].
    constructor; split; [reflexivity|destruct sd; cbn in hrel |- *; exact hrel].
Qed.

Lemma conv_subslet2_retype_right {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ ss ss'} {Ξ0 Ξ1 Ξ1' : context} :
  normal_ctx_data_eq Ξ1 Ξ1' ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Ξ0 Ξ1 ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Ξ0 Ξ1'.
Proof.
  intros he h. induction h in Ξ1', he |- *.
  - depelim he. constructor.
  - depelim he. destruct y as [na1 [b1|] T1 sd1]; destruct p as [et eb];
      cbn in eb, et; try discriminate eb.
    subst T1. constructor; [exact (IHh _ he)|assumption|assumption|assumption].
  - depelim he. destruct y as [na1 [b1|] T1 sd1]; destruct p as [et eb];
      cbn in eb, et; try discriminate eb.
    injection eb as <-. subst T1.
    constructor; [exact (IHh _ he)|assumption|assumption|assumption].
Qed.

(** The walk splits a spine along the declared telescope, so its index half
    lives under the substitution the PARAMETERS make, whereas the predicate
    context is written with the parameters substituted into the expanded
    indices.  The two are the same context: expanding the lets of the
    parameters is what the parameter substitution does to them. *)
Lemma subst_context_params_expand_lets u (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) params sparams :
  context_assumptions (ind_params mdecl) = #|params| ->
  context_subst (subst_instance u (ind_params mdecl)) params sparams ->
  subst_context sparams 0 (subst_instance u (ind_indices idecl)) =
  subst_context (List.rev params) 0
    (subst_instance u (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))).
Proof.
  intros hnp hsub.
  assert (hcapars : context_assumptions (subst_instance u (ind_params mdecl))
    = #|List.rev params|) by (rw List.length_rev -hnp; len).
  rw (context_subst_subst_extended_subst _ _ _ hsub).
  rw (subst_context_map_subst_expand_lets _ _ _ hcapars).
  now rw subst_instance_expand_lets_ctx.
Qed.

(** Splitting the walk at the parameters.  What the walk relates is a
    substitution for the whole declared telescope; its index half is a
    substitution for the predicate context, and its parameter half is what the
    expansion of the parameters' lets consumes. *)
Lemma conv_subslet2_indices {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    u v params params' sparams sparams' sind sind' :
  context_assumptions (ind_params mdecl) = #|params| ->
  context_assumptions (ind_params mdecl) = #|params'| ->
  #|sind| = #|ind_indices idecl| ->
  #|sind'| = #|ind_indices idecl| ->
  context_subst (subst_instance u (ind_params mdecl)) params sparams ->
  context_subst (subst_instance v (ind_params mdecl)) params' sparams' ->
  conv_subslet2 (Σ := Σ) Γ (sind ++ sparams) (sind' ++ sparams')
    (ind_telescope mdecl idecl u) (ind_telescope mdecl idecl v) ->
  conv_subslet2 (Σ := Σ) Γ sind sind'
    (subst_context (List.rev params) 0
       (subst_instance u
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))
    (subst_context (List.rev params') 0
       (subst_instance v
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))).
Proof.
  intros hnp hnp' hl hl' hsp hsp' h.
  rw /ind_telescope !subst_instance_app_ctx in h.
  assert (elen : #|subst_instance u (ind_indices idecl)|
    = #|subst_instance v (ind_indices idecl)|) by (len; lia).
  pose proof (hs := conv_subslet2_firstn (Σ := Σ) (Γ := Γ)
    (subst_instance u (ind_params mdecl)) (subst_instance v (ind_params mdecl))
    (subst_instance u (ind_indices idecl))
    (subst_instance v (ind_indices idecl)) elen h).
  assert (e1 : #|subst_instance u (ind_indices idecl)| = #|sind|)
    by (len; lia).
  assert (e2 : #|subst_instance v (ind_indices idecl)| = #|sind'|)
    by (len; lia).
  rw e1 e2 in hs.
  rw (firstn_app_left _ _ _ eq_refl) (skipn_all_app_eq _ _ _ eq_refl) in hs.
  rw (firstn_app_left _ _ _ eq_refl) (skipn_all_app_eq _ _ _ eq_refl) in hs.
  rw (subst_context_params_expand_lets u mdecl idecl params sparams hnp hsp)
     (subst_context_params_expand_lets v mdecl idecl params' sparams' hnp' hsp')
     in hs.
  exact hs.
Qed.

(** The substitution the predicate context asks for, on both sides at once.
    The walk relates the two spines along the declared telescope; its index
    half is the substitution for the index part of the predicate context, and
    the scrutinee extends both, which is the [as] binder the context ends
    . *)
Lemma case_predicate_conv_subslet {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' mdecl idecl ps ps' c c'} :
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  convSpec0 typing Σ Γ  c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  ∑ sind sind',
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (p.(pindices) ++ [c]) (c :: sind) ×
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p')
      (p'.(pindices) ++ [c']) (c' :: sind') ×
    conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind')
      (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (case_predicate_context ci.(ci_ind) mdecl idecl p').
Proof.
  intros hwΓ hd hside hside' hc hc' hu hargs hcc.
  pose proof (hsu := hside). pose proof (hsv := hside').
  destruct (case_predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd hside hc)
    as [na [sd [ty [Δidx [sind [epred [csind [ciind [subind [halpha hty]]]]]]]]]].
  destruct (case_predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd hside' hc')
    as [na' [sd' [ty' [Δidx' [sind' [epred' [csind' [ciind' [subind'
        [halpha' hty']]]]]]]]]].
  pose proof (halphaS := halpha). symmetry in halphaS.
  pose proof (halphaS' := halpha'). symmetry in halphaS'.
  destruct hsu as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst
                   notcofin noprojs eqindices eqsort].
  destruct hsv as [eqnpars' wfpred' cu' wfpctx' convpctx' allowelim' elimrel'
                   indinst' notcofin' noprojs' eqindices' eqsort'].
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params mdecl) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  (* the walk along the declared telescope, at each side's instance *)
  unfold ind_telescope in hargs.
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup hd) cu cu' hu hwΓ
    (conv_boundary_ind_telescope_decl hd) hargs)
    as [_ [ss [ss' [hcss [hcss' hss]]]]].
  (* split each spine at the parameters *)
  pose proof (hcsu := hcss). pose proof (hcsv := hcss').
  rw !subst_instance_app_ctx /app_context in hcsu, hcsv.
  destruct (context_subst_app hcsu) as [hidx hpar].
  destruct (context_subst_app hcsv) as [hidx' hpar'].
  assert (hcau : context_assumptions (subst_instance p.(puinst)
    (ind_params mdecl)) = #|p.(pparams)|) by (len; lia).
  assert (hcav : context_assumptions (subst_instance p'.(puinst)
    (ind_params mdecl)) = #|p'.(pparams)|) by (len; lia).
  rw hcau in hidx, hpar. rw hcav in hidx', hpar'.
  rw (firstn_app_left _ _ _ eq_refl) in hpar.
  rw (firstn_app_left _ _ _ eq_refl) in hpar'.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx'.
  assert (hl1 : #|firstn #|subst_instance p.(puinst) (ind_indices idecl)| ss|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx); len).
  assert (hl2 : #|firstn #|subst_instance p'.(puinst) (ind_indices idecl)| ss'|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx'); len).
  (* the index halves of the two substitutions relate *)
  rw -(firstn_skipn #|subst_instance p.(puinst) (ind_indices idecl)| ss)
     -(firstn_skipn #|subst_instance p'.(puinst) (ind_indices idecl)| ss')
     in hss.
  pose proof (hind := conv_subslet2_indices (Σ := Σ) Γ mdecl idecl
    p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) _ _ _ _
    hnp hnp' hl1 hl2 hpar hpar' hss).
  (* and they are the substitutions the two splits produced *)
  rw (subst_context_params_expand_lets p.(puinst) mdecl idecl _ _ hnp hpar)
     in hidx.
  rw (subst_context_params_expand_lets p'.(puinst) mdecl idecl _ _ hnp' hpar')
     in hidx'.
  pose proof (e := context_subst_fun
    (context_subst_alpha halphaS hidx) csind).
  pose proof (e' := context_subst_fun
    (context_subst_alpha halphaS' hidx') csind').
  rw e e' in hind.
  pose proof (hia := conv_subslet2_alpha hind halphaS halphaS').
  exists sind, sind'. rw epred epred'.
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind)|].
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind')|].
  refine (conv_subslet2_ass Γ Δidx Δidx' sind sind' na na' sd sd' ty ty' c c'
    hia _ _ _).
  - rw hty. exact hc.
  - rw hty'. exact hc'.
  - rw hty. exact hcc.
Qed.

(** The predicate comparison that [conv_Case] asks for.  Three of its four
    components are already at hand: the walk over the declared telescope, the
    equality of the two instances, and the comparison of the two returns.  The
    fourth is the syntactic agreement of the two predicate contexts, which
    both sides inherit from the declaration they cache. *)
Lemma case_conv_predicate {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ ci p p' mdecl idecl ps ps'} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
     p.(preturn) p'.(preturn) (tSort ps) ->
  conv_predicate (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A)
    (eq_universe Σ ) Γ p p'
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ps.
Proof.
  intros hside hside' hargs hu hret.
  destruct hside as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel
                     indinst notcofin noprojs eqindices eqsort].
  destruct hside' as [eqnpars' wfpred' cu' wfpctx' convpctx' allowelim'
                      elimrel' indinst' notcofin' noprojs' eqindices' eqsort'].
  rw (case_predicate_context_eq convpctx) in hret.
  refine (conv_ctx_inst_impl hargs (fun _ _ _ h => h.1), (box hu, (_, hret))).
  etransitivity; [exact convpctx|]. symmetry. exact convpctx'.
Qed.

(** A context whose declarations record the same types and bodies is
    interchangeable under any extension: the identity substitution carries
    each judgement of the extension across, one declaration at a time. *)
Lemma wf_local_data_eq_app {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Ξ} Θ :
  normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Δ ,,, Θ) -> wf_local Σ (Ξ ,,, Θ).
Proof.
  intros he hwΞ.
  induction Θ as [|d Θ ih]; intro hw; [exact hwΞ|].
  cbn in hw |- *.
  apply All_local_env_tip in hw as [hwΘ hjd].
  pose proof (hw' := ih hwΘ).
  assert (hdataF : normal_ctx_data_eq (Δ ,,, Θ) (Ξ ,,, Θ))
    by (unfold app_context; apply All2_app;
        [apply normal_ctx_data_eq_refl|exact he]).
  apply All_local_env_snoc; [exact hw'|].
  eapply lift_typing_impl; [exact hjd|].
  intros tm T htm. exact (normal_ctx_data_eq_typing wfΣ hdataF hw' htm).
Qed.

(** The three transports a bridge gives under a common extension.  A neutral
    node reads the right side's judgements over the left context, and the
    ones it reads live under the binders the node opens, so the bridge has to
    reach past them: the extension moves onto the bridge's own context, which
    differs from the right base by its annotations alone, and context
    conversion carries it the rest of the way. *)
Lemma normal_ctx_bridge_wf_local_app {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  wf_local Σ (Δ ,,, Θ) -> wf_local Σ (Γ ,,, Θ).
Proof.
  intros [Ξ0 [hm0 [he0 hw0]]] hwΓ hw.
  pose proof (hwΞ := wf_local_data_eq_app wfΣ Θ he0 hw0 hw).
  exact (fst (fst hm0) Θ hwΞ).
Qed.

Lemma normal_ctx_bridge_typing_app {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ Θ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  wf_local Σ (Δ ,,, Θ) ->
  typing Σ (Δ ,,, Θ) t T -> typing Σ (Γ ,,, Θ) t T.
Proof.
  intros [Ξ0 [hm0 [he0 hw0]]] hwΓ hw ht.
  pose proof (hwΞ := wf_local_data_eq_app wfΣ Θ he0 hw0 hw).
  assert (hdataF : normal_ctx_data_eq (Δ ,,, Θ) (Ξ0 ,,, Θ))
    by (unfold app_context; apply All2_app;
        [apply normal_ctx_data_eq_refl|exact he0]).
  pose proof (htΞ := normal_ctx_data_eq_typing wfΣ hdataF hwΞ ht).
  exact (fst (snd (fst hm0)) Θ t T htΞ).
Qed.

(** A spine instantiating a telescope moves with the bridge as well, which is
    the one premise of the side conditions that is a judgement. *)
Lemma ctx_inst_bridge {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ args Ξ} :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Δ args Ξ -> ctx_inst (typing Σ) Γ args Ξ.
Proof.
  intros hm h.
  induction h as [|na sd t i inst Ξ' hty h ih|na sd b t inst Ξ' h ih];
    constructor.
  - exact (normal_ctx_bridge_typing wfΣ hm hty).
  - exact ih.
  - exact ih.
Qed.

(** The two bundles a case node carries move with the bridge as well.  Neither
    is a judgement, but what is a judgement inside them is one of the three
    transports above: the well formedness of a context the node opens, a
    spine instantiating a telescope, and the typing of a branch's body and
    type under the branch's own context. *)
Lemma case_side_conditions_bridge {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ ci p ps md id indices predctx} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p ps md id
    indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx.
Proof.
  intros hm hwΓ [eqnp wfp cu wfpc convpc ae er ii ncf np ie se].
  constructor; try assumption.
  - exact (normal_ctx_bridge_wf_local_app wfΣ predctx hm hwΓ wfpc).
  - exact (ctx_inst_bridge wfΣ hm ii).
Qed.

Lemma case_branch_typing_bridge {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ ci p ps md id ptm brs} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p ps md id
    ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    ptm brs.
Proof.
  intros hm hwΓ [wfb hbrs].
  constructor; [exact wfb|].
  eapply All2i_impl; [exact hbrs|].
  intros i cdecl br [ebc [hwb [hbody htype]]].
  cbn in hwb, hbody, htype |- *.
  refine (ebc, (_, (_, _))).
  - exact (normal_ctx_bridge_wf_local_app wfΣ _ hm hwΓ hwb).
  - exact (normal_ctx_bridge_typing_app wfΣ hm hwΓ hwb hbody).
  - exact (normal_ctx_bridge_typing_app wfΣ hm hwΓ hwb htype).
Qed.

Lemma All2i_All2_forget {A B} {P : nat -> A -> B -> Type}
    {Q : A -> B -> Type} {n l l'} :
  All2i P n l l' -> (forall i x y, P i x y -> Q x y) -> All2 Q l l'.
Proof. intros h f. induction h; constructor; eauto. Qed.

Lemma nfNil_eqb_shape {cf : checker_flags} {Σ : global_env_ext} {n} :
  normal_form_eqb Σ nfNil n = true -> n = nfNil.
Proof. intro h. destruct n; cbn in h; try discriminate h. reflexivity. Qed.

Lemma nfCase_eqb_shape {cf : checker_flags} {Σ : global_env_ext}
    {i np r so u a ctx pr bs c ts n} :
  normal_form_eqb Σ (nfCase i np r so u a ctx pr bs c ts) n = true ->
  ∑ i' np' r' so' u' a' ctx' pr' bs' c' ts',
    n = nfCase i' np' r' so' u' a' ctx' pr' bs' c' ts'.
Proof.
  intro h. destruct n; cbn in h; try discriminate h.
  do 11 eexists. reflexivity.
Qed.

(** The case congruence at one context.  Every premise of the congruence is
    either a comparison of a component or data of one of the two sides; the
    only work left is to move the right predicate context's judgements onto
    the context the two comparisons are stated against, which differs from it
    by its annotations alone. *)
(** The result types of two compared cases convert at the left predicate's
    sort: the substitution congruence of [case_result_type_conv], fed with
    the same assembled data as the case comparison below.  The completeness
    steps use it to compare the retained result-type tests of a stuck
    singleton case, where typing uniqueness would only give a chain. *)
Lemma case_result_types_assembled {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' c c' mdecl idecl ps ps' Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) predctx ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) predctx' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  eq_sort Σ  ps' ps ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  convSpec0 typing Σ Γ  c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  convSpec0 typing Σ (Γ ,,, predctx)  p.(preturn) p'.(preturn)
    (tSort ps) ->
  normal_ctx_data_eq predctx' Ξ ->
  wf_local Σ (Γ ,,, Ξ) ->
  conv_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  conv_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  convSpec0 typing Σ Γ  (case_type predctx p p.(pindices) c)
    (case_type predctx' p' p'.(pindices) c') (tSort ps).
Proof.
  intros predctx predctx' hwΓ hd hret hside hc hret' hside' hc'
    es hu hargs cscrut cret hdata hwΞ hcc hcc2.
  assert (hdataF : normal_ctx_data_eq (Γ ,,, predctx') (Γ ,,, Ξ))
    by (unfold app_context; apply All2_app;
        [exact hdata|exact normal_ctx_data_eq_refl]).
  pose proof (hretΞ := normal_ctx_data_eq_typing wfΣ hdataF hwΞ hret').
  destruct (case_predicate_conv_subslet wfΣ hwΓ hd hside hside' hc hc' hu
    hargs cscrut) as [sind [sind' [hτ [hτ' hsub]]]].
  exact (case_result_type_conv (wfΣ := wfΣ) hd hret hside hc hret' hside' hc'
    hτ hτ' (conv_subslet2_retype_right hdata hsub) hretΞ hcc hcc2 cret es).
Qed.

Lemma case_comparison_assembled {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' c c' brs brs' mdecl idecl ps ps' typs Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    (case_motive predctx p) brs ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  eq_sort Σ  ps ps' -> eq_sort Σ  ps' ps ->
  cmp_universe_instance (eq_universe Σ ) p.(puinst) p'.(puinst) ->
  conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  convSpec0 typing Σ Γ  c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A)
    Γ p brs brs' typs ->
  convSpec0 typing Σ (Γ ,,, predctx)  p.(preturn) p'.(preturn)
    (tSort ps) ->
  normal_ctx_data_eq predctx' Ξ ->
  wf_local Σ (Γ ,,, Ξ) ->
  conv_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  conv_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  convSpec0 typing Σ Γ  (tCase ci p c brs) (tCase ci p' c' brs')
    (case_type predctx p p.(pindices) c).
Proof.
  intros predctx predctx' hwΓ hd hret hside hbr hc hret' hside' hbr' hc'
    esort es hu hargs cscrut cbrs cret hdata hwΞ hcc hcc2.
  assert (hdataF : normal_ctx_data_eq (Γ ,,, predctx') (Γ ,,, Ξ))
    by (unfold app_context; apply All2_app;
        [exact hdata|exact normal_ctx_data_eq_refl]).
  pose proof (hretΞ := normal_ctx_data_eq_typing wfΣ hdataF hwΞ hret').
  destruct (case_predicate_conv_subslet wfΣ hwΓ hd hside hside' hc hc' hu
    hargs cscrut) as [sind [sind' [hτ [hτ' hsub]]]].
  exact (case_comparison_step (wfΣ := wfΣ) hd hret hside hbr hc hret' hside'
    hbr' hc' esort (case_conv_predicate hside hside' hargs hu cret) cscrut
    cbrs hτ hτ' (conv_subslet2_retype_right hdata hsub) hretΞ hcc hcc2
    cret es).
Qed.

(** Inversion for a neutral fixed point.  One rule builds this node, so no
    side condition is needed to pin it down: the form determines the index,
    and the derivation hands back the block, the definition the index selects
    and the spine of arguments. *)
Lemma normal_derivation_neutral_fix_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t idx nds nargs T s} :
  deep_neutral Σ Γ t (nfFix idx nds nargs) T s ->
  ∑ mfix decl args A',
    t = mkApps (tFix mfix idx) args ×
    nth_error mfix idx = Some decl ×
    typing Σ Γ (mkApps (tFix mfix idx) args) A' ×
    fix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_fixpoint Σ mfix ×
    All (fun ob => typing Σ Γ (ob_lambda ob) (ob_pi ob) × typing Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tFix mfix idx) decl.(dtype) args nargs A'.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists mfix, decl, args, A.
  refine (eq_refl, (_, (_, (_, (_, (_, (_, (_, (_, _)))))))));
    eassumption.
Qed.

(** Inversion for a block walk, keyed on the list of definitions it visits.
    It is the counterpart, for the third list a node can carry, of the
    inversions for a context walk and for a branch walk. *)
Definition normal_mfix_inv_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      (defs = [] -> n = nfNil) ×
      (forall d ds, defs = d :: ds ->
        ∑ nty nty_lift nb nds,
          n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
            d.(dsort) nty nb) nds ×
          deep_type Σ Γ d.(dtype) nty d.(dsort) ×
          deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb
            (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort) ×
          deep_mfix Σ Γ Ξ ds nds)
  | _ => unit
  end.

Lemma normal_derivation_mfix_inv {cf : checker_flags} {gc : GuardChecker} Σ j
    (h : certified_derivation Σ j) : normal_mfix_inv_property Σ j.
Proof.
  induction h; cbn [normal_mfix_inv_property] in *; try exact tt.
  - split; [reflexivity|intros; discriminate].
  - split; [intro eq; discriminate eq|].
    intros d0 ds0 eq. injection eq as <- <-.
    exists nty, nty_lift, nb, nds.
    refine (eq_refl, (_, (_, _))); eassumption.
Qed.

(** A block whose definitions compare: each declared type by its own
    comparison, each body by the comparison of its normal form.  The sort and
    the recursive argument a definition records are duplicated data that the
    congruence compares itself. *)
Fixpoint mfix_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfMfix _ _ _ nty nb) tail =>
      DeepTypeBothAt Σ nty ×
      DeepNormalContextComparisonAt Σ nb ×
      mfix_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Inversion for an application spine.  Beside the argument it consumes it
    hands back the typing of the HEAD at the product the node stores, which is
    the premise the step carries; the incoming type of the walk need only be
    convertible to that product. *)
Definition normal_spine_inv_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h T args n A =>
      (n = nfNil -> args = [] ×
        (forall g, typing Σ Γ g T -> typing Σ Γ g A)) ×
      (forall r sa sb nA nB narg rest,
        n = nfCons (nfArg r sa sb nA nB narg) rest ->
        ∑ a args0 C,
          args = a :: args0 ×
          r = a.(aa_name).(binder_relevance) ×
          sa = a.(aa_sdom) × sb = a.(aa_scod) ×
          deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom) ×
          deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
            a.(aa_cod) nB a.(aa_scod) ×
          deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom) ×
          deep_spine Σ Γ
            (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
              h a.(aa_arg)) C args0 rest A ×
          (Σ ;;; Γ |- tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
              h a.(aa_arg) : C) ×
          (Σ ;;; Γ |- h : tProd a.(aa_name) a.(aa_sdom) a.(aa_scod)
              a.(aa_dom) a.(aa_cod)))
  | _ => unit
  end.

Lemma normal_derivation_spine_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) j
    (h : certified_derivation Σ j) : normal_spine_inv_property Σ j.
Proof.
  induction h; cbn [normal_spine_inv_property] in *; try exact tt.
  - (* the empty spine *)
    split; [intros _; exact (eq_refl, fun g hg => hg)|intros; discriminate].
  - (* one argument consumed *)
    split; [intro eq; discriminate eq|].
    intros r sa sb nA0 nB0 narg0 rest eq. injection eq as <- <- <- <- <- <-.
    exists a, args, (B'{0 := a.(aa_arg)}). subst rest.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_, (_, (_, _)))))))));
      eassumption.
Qed.

(** A spine whose arguments compare: each argument's domain and codomain by
    their own comparison, and the argument itself by the comparison of its
    normal form. *)
Fixpoint spine_comparison_sound {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfArg _ _ _ nA nB narg) tail =>
      DeepTypeElUpperAt Σ nA ×
      DeepTypeElUpperAt Σ nB ×
      DeepNormalContextComparisonAt Σ narg ×
      spine_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two spines whose forms agree carry a conversion of their heads along, one
    node at a time, by the application congruence at the node the left spine
    records. *)
Theorem deep_spine_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  forall nargs nargs' T T' A B args args' f g,
  normal_ctx_bridge Σ Γ Δ ->
  deep_spine Σ Γ f T args nargs A ->
  deep_spine Σ Δ g T' args' nargs' B ->
  normal_form_eqb Σ nargs nargs' = true ->
  spine_comparison_sound Σ nargs ->
  typing Σ Γ f T -> typing Σ Δ g T' ->
  convSpec0 typing Σ Γ  f g T ->
  convSpec0 typing Σ Γ  (mkApps f args) (mkApps g args') A.
Proof.
  intro nargs. induction nargs;
    intros nargs' T T' A B args args' f g hm hL hR e hsound htf htg cfg;
    cbn [spine_comparison_sound] in hsound; try solve [destruct hsound].
  - (* both spines are exhausted, and the conversion is read at the type the
       two walks have reached *)
    destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct ((normal_derivation_spine_inv wfΣ _ hL).1 eq_refl) as [-> hretL].
    destruct ((normal_derivation_spine_inv wfΣ _ hR).1 eq_refl) as [-> _].
    exact (conversion_retype wfΣ cfg (hretL f htf)).
  - (* one more argument on each side *)
    destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct nargs1; try solve [destruct hsound].
    destruct hsound as [hDom [hCod [hArg hrest]]].
    destruct nargs'1; cbn [normal_form_eqb] in e; try discriminate.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eArg].
    apply andb_true_iff in e1 as [e2 eCod].
    apply andb_true_iff in e2 as [e3 eDom].
    apply andb_true_iff in e3 as [e4 eSB].
    apply andb_true_iff in e4 as [eRel eSA].
    apply eqb_eq in eRel.
    destruct ((normal_derivation_spine_inv wfΣ _ hL).2 _ _ _ _ _ _ _ eq_refl)
      as [a [args0 [CL [-> [erL [esaL [esbL [hAL [hBL [hargL [hspL [hnextL hretL]]]]]]]]]]]].
    destruct ((normal_derivation_spine_inv wfΣ _ hR).2 _ _ _ _ _ _ _ eq_refl)
      as [b [args0' [CR [-> [erR [esaR [esbR [hAR [hBR [hargR [hspR [hnextR hretR]]]]]]]]]]]].
    subst.
    cbn [mkApps].
    (* each head is typed at the product its own node stores, which the step
       carries as a premise *)
    pose proof (htfP := hretL).
    pose proof (htgP := hretR).
    pose proof (cfgP := conversion_retype wfΣ cfg htfP).
    pose proof (hwL := typing_wf_local (deep_type_has_type Σ _ _ _ _ hBL)).
    pose proof (hwR := typing_wf_local (deep_type_has_type Σ _ _ _ _ hBR)).
    pose proof (hjL := (All_local_env_tip hwL).2).
    pose proof (chA := deep_type_el_upper_chain wfΣ _ hDom _ _ _ _ _ _ _
      hm hAL hAR eDom).
    pose proof (hmCod := normal_ctx_bridge_vass_chain wfΣ hm hwL hwR chA).
    (* the two codomains are compared up to lifts, which relates them by a
       chain under the left binder *)
    pose proof (chB := deep_type_el_upper_chain wfΣ _ hCod _ _ _ _ _ _ _
      hmCod hBL hBR eCod).
    pose proof (cArg := hArg Γ Δ _ _ _ _ _ _ _ _ _ _ hm hargL hargR eArg
      (normal_derivation_typing Σ _ hargL)).
    pose proof (conv_typing wfΣ _  _ _ _ cArg).2 as hbA.
    pose proof (conv_typing wfΣ _  _ _ _ cfgP).2 as hgL.
    pose proof (deep_type_has_type Σ _ _ _ _ hBL) as tB.
    assert (huL : typing Σ Γ (tApp (aa_name a) (aa_sdom a) (aa_scod a)
      (aa_dom a) (aa_cod a) g (aa_arg b)) ((aa_cod a){0 := aa_arg b})).
    { eapply type_App; [exact hjL|exact tB|exact hgL|exact hbA]. }
    (* first the head and the argument, at the left node *)
    pose proof (c1 := normal_app_comparison_step_of_result_conv wfΣ Γ
      (aa_name a) (aa_name a) (aa_sdom a) (aa_sdom a) (aa_scod a) (aa_scod a)
      (aa_dom a) (aa_dom a) (aa_cod a) (aa_cod a) f g (aa_arg a) (aa_arg b) CL
      hjL tB
      (conv_Refl typing Σ Γ  (aa_dom a) (tSort (aa_sdom a)) (unlift_TypUniv hjL))
      (conv_Refl typing Σ _  (aa_cod a) (tSort (aa_scod a)) tB)
      cfgP cArg hnextL huL eq_refl
      (normal_sort_eqb_refl Σ (aa_sdom a)) (normal_sort_eqb_refl Σ (aa_scod a))).
    (* then the node, whose codomain is related to the right one up to lifts *)
    pose proof (c2 := normal_app_codomain_transport wfΣ Γ Δ
      (aa_name a) (aa_name b) (aa_sdom a) (aa_sdom b) (aa_scod a) (aa_scod b)
      (aa_dom a) (aa_dom b) (aa_cod a) (aa_cod b) g (aa_arg b)
      hm hmCod hjL tB (All_local_env_tip hwR).2
      (deep_type_has_type Σ _ _ _ _ hBR) hgL htgP hbA (chain_sym chB)).
    pose proof (typing_unique_path wfΣ Γ _ _ _ huL
      (conv_typing wfΣ _  _ _ _ c1).2) as hP.
    pose proof (conversion_along_conv_path Γ  _ _ _ _ hP c2) as c2T.
    assert (cStep : convSpec0 typing Σ Γ  (mkApp a f) (mkApp b g) CL).
    { unfold mkApp.
      eapply conv_Trans; [exact (typing_closed_context hnextL)|exact c1|exact c2T]. }
    (* each walk continues at the type its own step reads, at which the step's
       application is typed *)
    exact (IHnargs2 _ _ _ _ _ _ _ _ _ hm hspL hspR eTail hrest
      hnextL hnextR cStep).
Qed.

(** Raising a block: every definition is lifted to a target sort above its
    own.  Two blocks whose declared types agree up to lifts are compared
    through the blocks raised to the joins of their sorts, where the types
    agree at one sort, as [conv_Fix] asks. *)
Section Raise.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma app_context_fix_context_gen_cons' Γ k d ds :
  Γ ,,, fix_context_gen k (d :: ds) =
  (Γ ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype)))
    ,,, fix_context_gen (S k) ds.
Proof.
  unfold app_context. rewrite /fix_context_gen /= -app_assoc //.
Qed.

Definition mfix_raises (mfix LU : mfixpoint) :=
  All2 (fun d e => ∑ U, (e = up_def U d) × wf_sort Σ U × leq_sort (global_ext_constraints Σ) d.(dsort) U) mfix LU.

Lemma raises_length {mfix LU} : mfix_raises mfix LU -> #|mfix| = #|LU|.
Proof. apply All2_length. Qed.

Lemma raised_fix_context_gen Γ :
  forall mfix LU Θ Θ',
  #|Θ| = #|Θ'| ->
  normal_ctx_bridge Σ (Γ ,,, Θ') (Γ ,,, Θ) ->
  wf_local Σ (Γ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  mfix_raises mfix LU ->
  wf_local Σ (Γ ,,, Θ' ,,, fix_context_gen #|Θ| LU) ×
  normal_ctx_bridge Σ (Γ ,,, Θ' ,,, fix_context_gen #|Θ| LU) (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix).
Proof.
  induction mfix as [|d ds ih]; intros LU Θ Θ' hlen hm hwR hwL hall.
  - depelim hall. split; assumption.
  - depelim hall. destruct s as [U [-> [wU lU]]].
    rewrite app_context_fix_context_gen_cons' in hwL.
    rewrite !app_context_fix_context_gen_cons'.
    pose proof (hwd := wf_local_app_l _ _ _ hwL).
    pose proof (hj := (All_local_env_tip hwd).2).
    assert (hj' : lift_typing typing Σ (Γ ,,, Θ') (j_vass_s d.(dname) (lift0 #|Θ| d.(dtype)) d.(dsort))).
    { destruct hj as (_ & s0 & hA & b). split; [exact tt|]. exists s0.
      split; [exact (normal_ctx_bridge_typing wfΣ hm hA)|exact b]. }
    pose proof (hjU := lift_typing_vass_up hj' wU lU).
    assert (hwd' : wf_local Σ (Γ ,,, Θ' ,, vass (up_def U d).(dname) (up_def U d).(dsort) (lift0 #|Θ| (up_def U d).(dtype)))).
    { apply localenv_cons_abs; [exact hwR|exact hjU]. }
    assert (ch : Chain Σ (Γ ,,, Θ') (lift0 #|Θ| (up_def U d).(dtype)) (lift0 #|Θ| d.(dtype))).
    { cbn. apply (chain_lower (unlift_TypUniv hj') wU lU). apply chain_nil. }
    pose proof (hmStep := normal_ctx_bridge_vass_chain wfΣ hm hwd' hwd ch).
    specialize (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass (up_def U d).(dname) (up_def U d).(dsort) (lift0 #|Θ| (up_def U d).(dtype)))).
    cbn [length] in ih.
    exact (ih ltac:(cbn; congruence) hmStep hwd' hwL hall).
Qed.

Lemma raises_raised_mfix {mfix LU} : mfix_raises mfix LU -> raised_mfix mfix LU.
Proof.
  intro h. induction h as [|d e ds es [U [-> _]] _ ih]; constructor; [|exact ih].
  right. now exists U.
Qed.

Lemma raises_fix_context_length {mfix LU} : mfix_raises mfix LU -> #|fix_context LU| = #|fix_context mfix|.
Proof. intro h. rewrite !fix_context_length. symmetry. exact (raises_length h). Qed.

Lemma raised_bodies Γ fl fm :
  normal_ctx_bridge Σ (Γ ,,, fl) (Γ ,,, fm) -> #|fl| = #|fm| -> wf_local Σ (Γ ,,, fl) ->
  forall mfix LU, mfix_raises mfix LU ->
  All (on_def_body (lift_typing1 (typing Σ)) fm Γ) mfix ->
  All (fun d => typing Σ Γ d.(dtype) (tSort d.(dsort)) × isSortRel d.(dsort) d.(dname).(binder_relevance)) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) fl Γ) LU.
Proof.
  intros hm hlen hwU mfix LU hr.
  induction hr as [|d e ds es [U [-> [wU lU]]] _ ih]; intros hbod hpt; [constructor|].
  depelim hbod. depelim hpt. constructor; [|exact (ih hbod hpt)].
  destruct p as [t rel].
  destruct o as (hb & s0 & hT & b).
  cbn in hb |- *.
  pose proof (hA := weakening Σ Γ fl _ _ wfΣ hwU t).
  cbn in hA.
  split.
  + cbn. eapply type_Raise; [|exact hA|exact wU|exact lU].
    rewrite hlen. exact (normal_ctx_bridge_typing wfΣ hm hb).
  + exists U. split; [eapply type_Up; eassumption|].
    destruct b as [[e r]]. constructor. split; [reflexivity|]. cbn in r |- *.
    rewrite -(leq_relevance_eq lU).
    exact rel.
Qed.

Lemma raised_block Γ mfix LU :
  wf_local Σ Γ ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  mfix_raises mfix LU ->
  wf_local Σ (Γ ,,, fix_context LU) ×
  normal_ctx_bridge Σ (Γ ,,, fix_context LU) (Γ ,,, fix_context mfix) ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) LU ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context LU) Γ) LU.
Proof.
  intros hwΓ hty hbod hr.
  assert (hwfc : wf_local Σ (Γ ,,, fix_context mfix)).
  { destruct mfix as [|d ds]; [exact hwΓ|]. depelim hbod. now eapply lift_typing_wf_local. }
  destruct (raised_fix_context_gen Γ mfix LU [] [] eq_refl
    (normal_ctx_bridge_refl hwΓ) hwΓ hwfc hr) as [hwU hm].
  change (fix_context_gen 0 LU) with (fix_context LU) in hwU, hm.
  change (fix_context_gen 0 mfix) with (fix_context mfix) in hm.
  pose proof (hlen := raises_fix_context_length hr).
  refine (hwU, (hm, (_, _))).
  - clear hbod hwfc hm hlen hwU. induction hr as [|d e ds es [U [-> [wU lU]]] _ ih];
      depelim hty; constructor; [|exact (ih hty)].
    exact (lift_typing_vass_up o wU lU).
  - assert (hpt : All (fun d => typing Σ Γ d.(dtype) (tSort d.(dsort)) × isSortRel d.(dsort) d.(dname).(binder_relevance)) mfix).
    { clear -hty. induction hty; constructor; [|exact IHhty].
      destruct p as (_ & s & hA & [[e r]]). cbn in e, r. subst s. exact (hA, r). }
    exact (raised_bodies Γ _ _ hm hlen hwU mfix LU hr hbod hpt).
Qed.

Definition mfix_types_up Γ (d d' : def sort term) :=
  wf_sort Σ (Sort.sup d.(dsort) d'.(dsort)) ×
  leq_sort (global_ext_constraints Σ) d.(dsort) (Sort.sup d.(dsort) d'.(dsort)) ×
  leq_sort (global_ext_constraints Σ) d'.(dsort) (Sort.sup d.(dsort) d'.(dsort)) ×
  convSpec0 typing Σ Γ
    (tUp d.(dsort) (Sort.sup d.(dsort) d'.(dsort)) d.(dtype))
    (tUp d'.(dsort) (Sort.sup d.(dsort) d'.(dsort)) d'.(dtype))
    (tSort (Sort.sup d.(dsort) d'.(dsort))) ×
  eq_binder_annot d.(dname) d'.(dname) × (d.(rarg) = d'.(rarg)).

Fixpoint raise_left (l l' : mfixpoint) : mfixpoint :=
  match l, l' with
  | d :: ds, d' :: ds' => up_def (Sort.sup d.(dsort) d'.(dsort)) d :: raise_left ds ds'
  | _, _ => []
  end.

Fixpoint raise_right (l l' : mfixpoint) : mfixpoint :=
  match l, l' with
  | d :: ds, d' :: ds' => up_def (Sort.sup d.(dsort) d'.(dsort)) d' :: raise_right ds ds'
  | _, _ => []
  end.

Lemma raises_left {Γ mfix mfix'} : All2 (mfix_types_up Γ) mfix mfix' -> mfix_raises mfix (raise_left mfix mfix').
Proof.
  intro h. induction h as [|d d' ds ds' [w [l _]] _ ih]; constructor; [|exact ih].
  exists (Sort.sup d.(dsort) d'.(dsort)). exact (eq_refl, (w, l)).
Qed.

Lemma raises_right {Γ mfix mfix'} : All2 (mfix_types_up Γ) mfix mfix' -> mfix_raises mfix' (raise_right mfix mfix').
Proof.
  intro h. induction h as [|d d' ds ds' [w [_ [l _]]] _ ih]; constructor; [|exact ih].
  exists (Sort.sup d.(dsort) d'.(dsort)). exact (eq_refl, (w, l)).
Qed.

Lemma All2_raise {P : def sort term -> def sort term -> Type} {R : def sort term -> def sort term -> Type} {mfix mfix'} :
  (forall d d', P d d' -> R (up_def (Sort.sup d.(dsort) d'.(dsort)) d) (up_def (Sort.sup d.(dsort) d'.(dsort)) d')) ->
  All2 P mfix mfix' -> All2 R (raise_left mfix mfix') (raise_right mfix mfix').
Proof.
  intros f h. induction h; constructor; [exact (f _ _ r)|exact IHh].
Qed.

Lemma nth_error_raise_left {mfix mfix' idx d d'} :
  nth_error mfix idx = Some d -> nth_error mfix' idx = Some d' ->
  nth_error (raise_left mfix mfix') idx = Some (up_def (Sort.sup d.(dsort) d'.(dsort)) d).
Proof.
  revert mfix' idx. induction mfix as [|e es ih]; intros [|e' es'] [|idx] h h'; cbn in *; try discriminate.
  - inversion h; inversion h'; subst; reflexivity.
  - exact (ih es' idx h h').
Qed.

Lemma nth_error_raise_right {mfix mfix' idx d d'} :
  nth_error mfix idx = Some d -> nth_error mfix' idx = Some d' ->
  nth_error (raise_right mfix mfix') idx = Some (up_def (Sort.sup d.(dsort) d'.(dsort)) d').
Proof.
  revert mfix' idx. induction mfix as [|e es ih]; intros [|e' es'] [|idx] h h'; cbn in *; try discriminate.
  - inversion h; inversion h'; subst; reflexivity.
  - exact (ih es' idx h h').
Qed.

Lemma raises_up_premise Γ mfix LU :
  All (fun d => typing Σ Γ d.(dtype) (tSort d.(dsort))) mfix ->
  mfix_raises mfix LU ->
  conv_mfixpoint_up (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
    (leq_sort (global_ext_constraints Σ)) Γ mfix LU.
Proof.
  intros ht hr. induction hr as [|d e ds es [U [-> [wU lU]]] _ ih]; depelim ht; constructor; [|exact (ih ht)].
  cbn. refine (_, (_, (_, (_, _)))); try (constructor; reflexivity).
  - apply conv_Refl. eapply type_Up; eassumption.
  - constructor. exact lU.
Qed.

Lemma on_def_type_typing {Γ mfix} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (fun d => typing Σ Γ d.(dtype) (tSort d.(dsort))) mfix.
Proof.
  intro h. induction h; constructor; [|exact IHh]. exact (unlift_TypUniv p).
Qed.

Lemma fix_up_assembly Γ mfix mfix' idx decl :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix') ->
  All2 (mfix_types_up Γ) mfix mfix' ->
  All2 (fun d d' => convSpec0 typing Σ (Γ ,,, fix_context mfix)  d.(dbody) d'.(dbody)
    (lift0 #|fix_context mfix| d.(dtype))) mfix mfix' ->
  convSpec0 typing Σ Γ  (tFix mfix idx) (tFix mfix' idx) decl.(dtype).
Proof.
  intros hnth hwΓ hgL hgR htyL hbodL htyR hbodR hwfL hwfR hobL hobR htypes hbodies.
  destruct (All2_nth_error_Some _ _ htypes hnth) as [decl' [hnth' hdu]].
  pose proof (rL := raises_left htypes). pose proof (rR := raises_right htypes).
  set (LU := raise_left mfix mfix') in *. set (RU := raise_right mfix mfix') in *.
  destruct (raised_block Γ mfix LU hwΓ htyL hbodL rL) as [hwLU [hmL [htyLU hbodLU]]].
  destruct (raised_block Γ mfix' RU hwΓ htyR hbodR rR) as [hwRU [hmR [htyRU hbodRU]]].
  destruct (fix_guard_raise (P := on_obligation (typing Σ) Γ) Σ Γ mfix LU (raises_raised_mfix rL) hgL hobL) as [hgLU hobLU].
  destruct (fix_guard_raise (P := on_obligation (typing Σ) Γ) Σ Γ mfix' RU (raises_raised_mfix rR) hgR hobR) as [hgRU hobRU].
  pose proof (hwfLU := wf_fixpoint_raised Σ mfix LU hwfL (raises_raised_mfix rL)).
  pose proof (hwfRU := wf_fixpoint_raised Σ mfix' RU hwfR (raises_raised_mfix rR)).
  pose proof (hlenL := raises_fix_context_length rL).
  set (U0 := Sort.sup decl.(dsort) decl'.(dsort)) in *.
  pose proof (hnthL := nth_error_raise_left hnth hnth').
  pose proof (hnthR := nth_error_raise_right hnth hnth').
  fold LU in hnthL. fold RU in hnthR.
  (* the middle step between the raised blocks *)
  assert (hpair0 : All2 (fun e e' => convSpec0 typing Σ Γ  e.(dtype) e'.(dtype) (tSort e.(dsort)) ×
        (∑ T, convSpec0 typing Σ (Γ ,,, fix_context LU)  e.(dbody) e'.(dbody) T) ×
        Box (e.(rarg) = e'.(rarg)) × Box (eq_binder_annot e.(dname) e'.(dname)) ×
        Box (eq_sort Σ  e.(dsort) e'.(dsort))) LU RU).
  { unfold LU, RU. eapply All2_raise; [|exact (All2_prod _ _ _ _ htypes hbodies)].
    intros d d' [[w [l [l' [c [en er]]]]] cb]. cbn.
    refine (c, (_, (_, (_, _)))); try (constructor; first [exact er|exact en|apply eq_sort_refl]).
    { exists (lift0 #|fix_context mfix| d.(dtype)). exact (normal_ctx_bridge_conv wfΣ hmL cb). } }
  assert (hblock : conv_mfixpoint (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
      (eq_sort Σ ) Γ LU RU).
  { eapply All2_impl; [exact (All2_All_mix_left hbodLU hpair0)|].
    intros e e' [hb [c [[T cb] rest]]]. refine (c, (_, rest)).
    exact (conversion_retype wfΣ cb hb.1). }
  destruct hdu as [w0 [l0 [l0' _]]].
  pose proof (hdT := unlift_TypUniv (All_nth_error _ _ _ _ _ htyL hnth)).
  pose proof (hdT' := unlift_TypUniv (All_nth_error _ _ _ _ _ htyR hnth')).
  pose proof (hTL := type_Fix Σ Γ mfix idx decl hwΓ hgL hnth htyL hbodL hwfL hobL).
  pose proof (hTR := type_Fix Σ Γ mfix' idx decl' hwΓ hgR hnth' htyR hbodR hwfR hobR).
  pose proof (hTLU := type_Fix Σ Γ LU idx _ hwΓ hgLU hnthL htyLU hbodLU hwfLU hobLU).
  pose proof (hTRU := type_Fix Σ Γ RU idx _ hwΓ hgRU hnthR htyRU hbodRU hwfRU hobRU).
  cbn in hTLU, hTRU.
  pose proof (cFix := conv_Fix typing Σ Γ  LU RU idx _ hnthL hwΓ hgLU hgRU htyLU hbodLU
    htyRU hbodRU hwfLU hwfRU hblock hobLU hobRU).
  cbn in cFix.
  pose proof (c1 := conv_fix_up typing Σ Γ  mfix LU idx _ hTLU
    (type_Raise _ _ _ _ _ _ hTL hdT w0 l0)
    (raises_up_premise Γ mfix LU (on_def_type_typing htyL) rL)).
  pose proof (c3 := conv_fix_up typing Σ Γ  mfix' RU idx _ hTRU
    (type_Raise _ _ _ _ _ _ hTR hdT' w0 l0')
    (raises_up_premise Γ mfix' RU (on_def_type_typing htyR) rR)).
  pose proof (c3' := conversion_retype wfΣ c3 (conv_typing wfΣ _  _ _ _ cFix).2).
  apply (conversion_retype wfΣ (A := tUp decl.(dsort) U0 decl.(dtype))); [|exact hTL].
  eapply conv_Trans; [exact (typing_closed_context hTL)|apply conv_Sym; exact c1|].
  eapply conv_Trans; [exact (typing_closed_context hTL)|exact cFix|exact c3'].
Qed.

Lemma cofix_up_assembly Γ mfix mfix' idx decl :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  All2 (mfix_types_up Γ) mfix mfix' ->
  All2 (fun d d' => convSpec0 typing Σ (Γ ,,, fix_context mfix)  d.(dbody) d'.(dbody)
    (lift0 #|fix_context mfix| d.(dtype))) mfix mfix' ->
  convSpec0 typing Σ Γ  (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype).
Proof.
  intros hnth hwΓ hgL hgR htyL hbodL htyR hbodR hwfL hwfR htypes hbodies.
  destruct (All2_nth_error_Some _ _ htypes hnth) as [decl' [hnth' hdu]].
  pose proof (rL := raises_left htypes). pose proof (rR := raises_right htypes).
  set (LU := raise_left mfix mfix') in *. set (RU := raise_right mfix mfix') in *.
  destruct (raised_block Γ mfix LU hwΓ htyL hbodL rL) as [hwLU [hmL [htyLU hbodLU]]].
  destruct (raised_block Γ mfix' RU hwΓ htyR hbodR rR) as [hwRU [hmR [htyRU hbodRU]]].
  pose proof (hgLU := guard_raise CoFix Σ Γ mfix LU (raises_raised_mfix rL) hgL).
  pose proof (hgRU := guard_raise CoFix Σ Γ mfix' RU (raises_raised_mfix rR) hgR).
  pose proof (hwfLU := wf_cofixpoint_raised Σ mfix LU hwfL (raises_raised_mfix rL)).
  pose proof (hwfRU := wf_cofixpoint_raised Σ mfix' RU hwfR (raises_raised_mfix rR)).
  pose proof (hlenL := raises_fix_context_length rL).
  set (U0 := Sort.sup decl.(dsort) decl'.(dsort)) in *.
  pose proof (hnthL := nth_error_raise_left hnth hnth').
  pose proof (hnthR := nth_error_raise_right hnth hnth').
  fold LU in hnthL. fold RU in hnthR.
  (* the middle step between the raised blocks *)
  assert (hpair0 : All2 (fun e e' => convSpec0 typing Σ Γ  e.(dtype) e'.(dtype) (tSort e.(dsort)) ×
        (∑ T, convSpec0 typing Σ (Γ ,,, fix_context LU)  e.(dbody) e'.(dbody) T) ×
        Box (e.(rarg) = e'.(rarg)) × Box (eq_binder_annot e.(dname) e'.(dname)) ×
        Box (eq_sort Σ  e.(dsort) e'.(dsort))) LU RU).
  { unfold LU, RU. eapply All2_raise; [|exact (All2_prod _ _ _ _ htypes hbodies)].
    intros d d' [[w [l [l' [c [en er]]]]] cb]. cbn.
    refine (c, (_, (_, (_, _)))); try (constructor; first [exact er|exact en|apply eq_sort_refl]).
    { exists (lift0 #|fix_context mfix| d.(dtype)). exact (normal_ctx_bridge_conv wfΣ hmL cb). } }
  assert (hblock : conv_mfixpoint (fun Γ t u A => convSpec0 typing Σ Γ  t u A)
      (eq_sort Σ ) Γ LU RU).
  { eapply All2_impl; [exact (All2_All_mix_left hbodLU hpair0)|].
    intros e e' [hb [c [[T cb] rest]]]. refine (c, (_, rest)).
    exact (conversion_retype wfΣ cb hb.1). }
  destruct hdu as [w0 [l0 [l0' _]]].
  pose proof (hdT := unlift_TypUniv (All_nth_error _ _ _ _ _ htyL hnth)).
  pose proof (hdT' := unlift_TypUniv (All_nth_error _ _ _ _ _ htyR hnth')).
  pose proof (hTL := type_CoFix Σ Γ mfix idx decl hwΓ hgL hnth htyL hbodL hwfL).
  pose proof (hTR := type_CoFix Σ Γ mfix' idx decl' hwΓ hgR hnth' htyR hbodR hwfR).
  pose proof (hTLU := type_CoFix Σ Γ LU idx _ hwΓ hgLU hnthL htyLU hbodLU hwfLU).
  pose proof (hTRU := type_CoFix Σ Γ RU idx _ hwΓ hgRU hnthR htyRU hbodRU hwfRU).
  cbn in hTLU, hTRU.
  pose proof (cFix := conv_CoFix typing Σ Γ  LU RU idx _ hnthL hwΓ hgLU hgRU htyLU hbodLU
    htyRU hbodRU hwfLU hwfRU hblock).
  cbn in cFix.
  pose proof (c1 := conv_cofix_up typing Σ Γ  mfix LU idx _ hTLU
    (type_Raise _ _ _ _ _ _ hTL hdT w0 l0)
    (raises_up_premise Γ mfix LU (on_def_type_typing htyL) rL)).
  pose proof (c3 := conv_cofix_up typing Σ Γ  mfix' RU idx _ hTRU
    (type_Raise _ _ _ _ _ _ hTR hdT' w0 l0')
    (raises_up_premise Γ mfix' RU (on_def_type_typing htyR) rR)).
  pose proof (c3' := conversion_retype wfΣ c3 (conv_typing wfΣ _  _ _ _ cFix).2).
  apply (conversion_retype wfΣ (A := tUp decl.(dsort) U0 decl.(dtype))); [|exact hTL].
  eapply conv_Trans; [exact (typing_closed_context hTL)|apply conv_Sym; exact c1|].
  eapply conv_Trans; [exact (typing_closed_context hTL)|exact cFix|exact c3'].
Qed.

End Raise.

(** The half of a block comparison that needs only the ambient bridge: the
    declared types, the binder annotations and the recorded sorts.  It comes
    first because it is what BUILDS the bridge for the block's own context,
    which the comparison of the bodies then needs. *)
Lemma deep_mfix_types_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  mfix_comparison_sound Σ nds ->
  All2 (fun d d' => mfix_types_up Σ Γ d d' × Chain Σ Γ d.(dtype) d'.(dtype)) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hL hR e hsound.
  - pose proof ((normal_derivation_mfix_inv Σ _ hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_mfix_inv Σ _ hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_mfix_inv Σ _ hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel. apply eqb_eq in eRarg.
      cbn [mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [_ hrestSound]].
      constructor; [|exact (ih ds' nds0 nds0' hm hrest hrest' eTail
        hrestSound)].
      destruct (hTy.2 Γ Δ _ _ nty' _ _ hm hty hty' eType) as [[c [lc lc']] hU].
      pose proof (hA := deep_type_has_type Σ _ _ _ _ hty).
      pose proof (hB := normal_ctx_bridge_typing wfΣ hm (deep_type_has_type Σ _ _ _ _ hty')).
      pose proof (w := wf_sort_sup (typing_wf_sort wfΣ hA) (typing_wf_sort wfΣ hB)).
      destruct (leq_sort_sup_of_common _ c _ _ lc lc') as [l l'].
      pose proof (cU := hU _ w l l').
      exact ((w, (l, (l', (cU, (eRel, eRarg))))), chain_of_upper Γ _ _ _ _ _ hA hB w l l' cU).
Qed.

(** [fix_context] lifts each declared type past the definitions before it, so
    its bridge is built one definition at a time; [Θ] is what has been built,
    and the lifting index is its length. *)
Lemma fix_context_gen_cons (k : nat) (d : def sort term) (ds : mfixpoint) :
  fix_context_gen k (d :: ds) =
  fix_context_gen (S k) ds ++ [vass d.(dname) d.(dsort) (lift0 k d.(dtype))].
Proof. reflexivity. Qed.

Lemma app_context_fix_context_gen_cons Γ k d ds :
  Γ ,,, fix_context_gen k (d :: ds) =
  (Γ ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype)))
    ,,, fix_context_gen (S k) ds.
Proof.
  unfold app_context. rw fix_context_gen_cons. now rw -app_assoc.
Qed.

Lemma normal_ctx_bridge_fix_context_gen {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  forall mfix mfix' Θ Θ',
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  wf_local Σ (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix') ->
  All2 (fun d d' =>
    convSpec0 typing Σ Γ  d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix)
    (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  induction mfix as [|d ds ih];
    intros mfix' Θ Θ' hm hwL hwR hall.
  - depelim hall. exact hm.
  - depelim hall. destruct p as [cty [ename esort]].
    rw app_context_fix_context_gen_cons in hwL.
    rw app_context_fix_context_gen_cons in hwR.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwdR := wf_local_app_l _ _ _ hwR).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hwΓ := wf_local_app_l _ _ _ hwΓΘ).
    (* the comparison of the two declared types stands in the ambient
       context, so it has to be lifted past the definitions already added *)
    assert (cty' : convSpec0 typing Σ (Γ ,,, Θ)
      (lift0 #|Θ| d.(dtype)) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (weakening_convSpec0_0 (Γ' := Θ) hwΓΘ
        (wf_local_closed_context hwΓ) cty).
    pose proof (hmStep := normal_ctx_bridge_vass wfΣ hm hwdL hwdR
      ename cty' esort).
    rw !app_context_fix_context_gen_cons.
    exact (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype)))
      hmStep hwL hwR hall).
Qed.

(** The bridge for the two blocks' own contexts, which is what the comparison
    of their bodies is read in. *)
Theorem normal_ctx_bridge_fix_context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ mfix mfix' :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  wf_local Σ (Δ ,,, fix_context mfix') ->
  All2 (fun d d' =>
    convSpec0 typing Σ Γ  d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix').
Proof.
  intros hm hwL hwR hall.
  exact (normal_ctx_bridge_fix_context_gen wfΣ Γ Δ mfix mfix' [] []
    hm hwL hwR hall).
Qed.

(** The same bridges when the two declared types are only chain related, as
    block types compared up to lifts are ([conv_fix_up], note 37). *)
Lemma normal_ctx_bridge_fix_context_gen_chain {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  forall mfix mfix' Θ Θ',
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  wf_local Σ (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix') ->
  All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix)
    (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  induction mfix as [|d ds ih];
    intros mfix' Θ Θ' hm hwL hwR hall.
  - depelim hall. exact hm.
  - depelim hall.
    rw app_context_fix_context_gen_cons in hwL.
    rw app_context_fix_context_gen_cons in hwR.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwdR := wf_local_app_l _ _ _ hwR).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (cty' := chain_weakening_0 wfΣ (Γ' := Θ) hwΓΘ c).
    pose proof (hmStep := normal_ctx_bridge_vass_chain wfΣ hm hwdL hwdR cty').
    rw !app_context_fix_context_gen_cons.
    exact (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype)))
      hmStep hwL hwR hall).
Qed.

Theorem normal_ctx_bridge_fix_context_chain {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ mfix mfix' :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  wf_local Σ (Δ ,,, fix_context mfix') ->
  All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix').
Proof.
  intros hm hwL hwR hall.
  exact (normal_ctx_bridge_fix_context_gen_chain wfΣ Γ Δ mfix mfix' [] []
    hm hwL hwR hall).
Qed.

(** Two block walks whose forms agree compare definition by definition, which
    is what [conv_mfixpoint] asks.  The bridge for the block's own context is
    a parameter, since [fix_context] is computed from the list compared. *)
Theorem deep_mfix_comparison {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  mfix_comparison_sound Σ nds ->
  All2 (fun d d' =>
    convSpec0 typing Σ (Γ ,,, Ξ)  d.(dbody) d'.(dbody)
      (lift0 #|Ξ| d.(dtype))) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hmΞ hL hR e hsound.
  - pose proof ((normal_derivation_mfix_inv Σ _ hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_mfix_inv Σ _ hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_mfix_inv Σ _ hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      cbn [mfix_comparison_sound] in hsound.
      destruct hsound as [_ [hBody hrestSound]].
      constructor; [|exact (ih ds' nds0 nds0' hm hmΞ hrest hrest' eTail
        hrestSound)].
      exact (hBody (Γ ,,, Ξ) (Δ ,,, Ξ') _ _ _ _ nb' ntyl ntyl' _ _ _
        hmΞ hbody hbody' eBody (normal_derivation_typing Σ _ hbody)).
Qed.

(** Inversion for the empty rule.  It is the mirror of the one above: the
    relevance of the declared inductive is what tells the two rules apart,
    and here it rules out the relevant one. *)
Lemma normal_derivation_neutral_case_empty_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t ind npar r pso ni nparams nctx nret nc T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nfNil nc nfNil) T s ->
  ∑ ci p c md' id' nI s0,
    t = tCase ci p c [] ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    id'.(ind_ctors) = [] ×
    typing Σ Γ (tCase ci p c [])
      (case_result_type ci md' id' p p.(pindices) c) ×
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      md' id' p.(pindices)
      (case_predicate_context ci.(ci_ind) md' id' p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      md' id' (case_predicate_term ci md' id' p) [] ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s0 ×
    deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp.
Proof.
  intros hd hrel h. dependent induction h; eauto; try congruence.
  - (* the relevant rule builds its case at a relevant inductive *)
    exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
  - injection H; intros; subst.
    exists ci, p, c, mdecl, idecl, nI, ps.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_, (_, (_, (_, (_, (_, (_, _))))))))))))))); eassumption.
Qed.

(** Inversion for a neutral case.  Two rules build a case node whose tests are
    empty, and they fix opposite relevances for the declared inductive, so the
    relevant one is pinned by that equation. *)
Lemma normal_derivation_neutral_case_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t ind npar r pso ni nparams nctx nret nbs nc
     T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc nfNil) T s ->
  ∑ ci p c brs md' id' si sI nI Tc nTc s0,
    t = tCase ci p c brs ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    typing Σ Γ (tCase ci p c brs)
      (case_result_type ci md' id' p p.(pindices) c) ×
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      md' id' p.(pindices)
      (case_predicate_context ci.(ci_ind) md' id' p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      md' id' (case_predicate_term ci md' id' p) brs ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s0 ×
    deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs ×
    deep_neutral Σ Γ c nc Tc si ×
    deep_type_whnf Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI ×
    deep_type Σ Γ Tc nTc si ×
    normal_form_eqb Σ nI nTc = true × normal_sort_eqb Σ si sI = true.
Proof.
  intros hd hrel h. dependent induction h; eauto; try congruence.
  - injection H; intros; subst.
    exists ci, p, c, brs, mdecl, idecl, si, sI, nI, Tc, nTc, ps.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, (t, (t0, (c0, (c1, (h2, (h3, (h4, (h5, (h7, (h6, (h8, (e0, e1))))))))))))))))))).
  - (* The empty-branch rule builds a case at an irrelevant inductive, which
       the relevance hypothesis rules out. *)
    exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
Qed.

(** Inversion for a neutral case carrying two test forms.  Only the
    irrelevant singleton rule leaves the tests non-empty, so the form alone
    pins it down and hands back its [irrelevant_case_data]. *)
Lemma normal_derivation_neutral_case_irrel_inv {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext}
    {Γ t ind npar r pso ni nparams nctx nret nbs nc nl nr T s} :
  deep_neutral Σ Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil))) T s ->
  ∑ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nI s0,
    t = tCase ci p c brs ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ×
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      d.(ic_mdecl) d.(ic_idecl) p.(pindices)
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s0
      d.(ic_mdecl) d.(ic_idecl)
      (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) brs ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams ×
    deep_context Σ Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx ×
    deep_type Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret s0 ×
    deep_branches Σ Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs ×
    deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists ci, p, c, brs, d, nI, ps.
  refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
    (_, (_, (_, (_, (_, (_, (_, (_, _))))))))))))));
    eassumption.
Qed.

Section RaisedCase.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma is_allowed_elimination_sup al S S' :
  is_allowed_elimination al S -> is_allowed_elimination al S' ->
  is_allowed_elimination al (Sort.sup S S').
Proof. destruct al, S, S'; cbn; auto. Qed.

Lemma is_allowed_ind_elimination_sup al S S' :
  is_allowed_ind_elimination al S -> is_allowed_ind_elimination al S' ->
  is_allowed_ind_elimination al (Sort.sup S S').
Proof. destruct al; cbn; [apply is_allowed_elimination_sup|discriminate]. Qed.

(** A spine applying a return type abstracted over a telescope, raised to
    [U], is the raise of the spine applying the return type itself. *)
Lemma raised_spine {Γ Δ args t ps U} :
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  Σ ;;; Γ ,,, Δ |- t : tSort ps ->
  wf_sort Σ U -> leq_sort Σ ps U ->
  convSpec0 typing Σ Γ
    (mkApps (it_mkLambda_or_LetIn Δ (tSort U) (Sort.super U) (tUp ps U t))
      (app_spine Δ (Sort.super U) (tSort U) args))
    (tUp ps U (mkApps (it_mkLambda_or_LetIn Δ (tSort ps) (Sort.super ps) t)
      (app_spine Δ (Sort.super ps) (tSort ps) args)))
    (tSort U).
Proof.
  intros hi ht hU hle.
  pose proof (hwΔ := typing_wf_local ht).
  pose proof (hps := typing_wf_sort wfΣ ht).
  assert (hsps : Σ ;;; Γ ,,, Δ |- tSort ps : tSort (Sort.super ps))
    by (apply type_Sort; assumption).
  assert (hsU : Σ ;;; Γ ,,, Δ |- tSort U : tSort (Sort.super U))
    by (apply type_Sort; assumption).
  pose proof (htU := type_Up Σ _ t ps U ht hU hle).
  destruct (annotated_beta_telescope (wfΣ := wfΣ) hi ht hsps) as [τ [hτ e1]].
  destruct (annotated_beta_telescope (wfΣ := wfΣ) hi htU hsU) as [τ' [hτ' e2]].
  rw hτ in hτ'. injection hτ' as <-.
  cbn in e1, e2.
  pose proof (hcl := typing_closed_context (fst (conv_typing wfΣ _  _ _ _ e1))).
  eapply conv_Trans; [exact hcl|exact e2|].
  apply conv_Sym.
  eapply conv_Up; [exact hps|exact hU|exact hps|exact hU| | |exact hle|exact hle|exact e1].
  all: cbn; reflexivity.
Qed.

Lemma raised_branch_type {Γ ci p ps md id cd br k indices U} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  let oldtype := case_branch_type ci.(ci_ind) md id p br (case_motive predctx p) k cd in
  let newtype := case_branch_type ci.(ci_ind) md id (lift_predicate p U) br
    (case_motive predctx (lift_predicate p U)) k cd in
  declared_inductive Σ ci.(ci_ind) md id ->
  nth_error id.(ind_ctors) k = Some cd ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  wf_local Σ (Γ ,,, oldtype.1) ->
  typing Σ (Γ ,,, oldtype.1) oldtype.2 (tSort ps) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  wf_sort Σ U -> leq_sort Σ ps U ->
  (newtype.1 = oldtype.1) ×
  convSpec0 typing Σ (Γ ,,, oldtype.1)  newtype.2 (tUp ps U oldtype.2) (tSort U).
Proof.
  intros predctx oldtype newtype declared selected side alpha wfBranch sorted hret hU hle.
  split; [reflexivity|].
  assert (eps : p.(psort) = ps) by (destruct side; assumption).
  set (n := #|cd.(cstr_args)|).
  set (args := map (subst (List.rev p.(pparams)) n)
    (map (expand_lets_k (subst_instance p.(puinst) md.(ind_params)) n)
      (map (subst_instance p.(puinst)) cd.(cstr_indices))) ++
    [tConstruct ci.(ci_ind) k p.(puinst)
      (map (lift0 n) p.(pparams) ++ to_extended_list cd.(cstr_args))]).
  assert (lengthBranch : #|oldtype.1| = n).
  { unfold oldtype. rw case_branch_type_fst (case_branch_context_eq alpha).
    unfold inst_case_branch_context. rw inst_case_context_length.
    pose proof (All2_length alpha) as lengths. rw cstr_branch_context_length in lengths.
    exact lengths. }
  assert (arity : #|args| = context_assumptions (lift_context n 0 predctx)).
  { unfold args. rw length_app !length_map /=
      (declared_constructor_indices_length (conj declared selected))
      context_assumptions_lift_context.
    destruct side as [_ _ _ _ cache _ _ _ _ _ _ _].
    unfold predctx. rw (case_predicate_context_eq cache).
    rw /inst_case_predicate_context inst_case_context_assumptions
      (eq_context_upto_names_context_assumptions _ _ cache).
    rw /ind_predicate_context /= /expand_lets_ctx /expand_lets_k_ctx
      !context_assumptions_subst_context context_assumptions_lift_context. lia. }
  assert (walk : ctx_inst (typing Σ) (Γ ,,, oldtype.1) args
      (List.rev (lift_context n 0 predctx))).
  { eapply ctx_inst_of_app_spine; [exact arity|].
    unfold oldtype, case_branch_type, case_branch_type_gen in sorted.
    exact sorted. }
  pose proof (hretW := weakening_typing (wfΣ := wfΣ) (Γ' := predctx) wfBranch hret).
  cbn in hretW. rw lengthBranch in hretW.
  pose proof (result := raised_spine walk hretW hU hle).
  unfold newtype, oldtype, case_branch_type, case_branch_type_gen, case_motive, lift_predicate.
  cbn -[predctx lift_context app_spine].
  rw !lift_it_mkLambda_or_LetIn. cbn -[predctx lift_context app_spine].
  rw eps. rw Nat.add_0_r.
  exact result.
Qed.

Lemma raised_case_parts {Γ ci p c ps md id U indices brs} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_motive predctx p) brs ->
  wf_sort Σ U -> leq_sort Σ ps U ->
  is_allowed_ind_elimination id.(ind_kelim) U ->
  (Σ ;;; Γ ,,, predctx |- (lift_predicate p U).(preturn) : tSort U) ×
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci
    (lift_predicate p U) U md id indices predctx ×
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci
    (lift_predicate p U) U md id (case_motive predctx (lift_predicate p U)) brs.
Proof.
  intros predctx hd hret hc side hbr hU hle hallowed.
  assert (eps : p.(psort) = ps) by (destruct side; assumption).
  refine (_, (_, _)).
  - cbn; rw eps; exact (type_Up Σ _ _ ps U hret hU hle).
  - destruct side as [a b c0 d e f g h i j k l]. constructor; try assumption.
    all: first [reflexivity | (rw -(leq_relevance_eq hle); exact g)].
  - destruct hbr as [wellformed paired]. constructor; [exact wellformed|].
    eapply All2i_impl; [exact (All2i_nth_hyp _ _ _ paired)|].
    intros i cd br [selected [alpha [wfBranch [bodyOld sortedOld]]]].
    split; [exact alpha|].
    destruct (raised_branch_type hd selected side alpha wfBranch sortedOld hret hU hle)
      as [efst conv].
    pose proof (sortedNew := fst (conv_typing wfΣ _  _ _ _ conv)).
    split; [exact wfBranch|].
    split; [|exact sortedNew].
    eapply type_Conv; [|exact sortedNew|apply conv_Sym; exact conv].
    exact (type_Raise Σ _ _ _ ps U bodyOld sortedOld hU hle).
Qed.

Lemma raised_case_typing {Γ ci p c brs indices ps md id U} :
  let predctx := case_predicate_context ci.(ci_ind) md id p in
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_motive predctx p) brs ->
  wf_sort Σ U -> leq_sort Σ ps U ->
  is_allowed_ind_elimination id.(ind_kelim) U ->
  Σ ;;; Γ |- tCase ci (lift_predicate p U) c brs : case_type predctx p indices c.
Proof.
  intros predctx hd hret hc side hbr hU hle hallowed.
  assert (eps : p.(psort) = ps) by (destruct side; assumption).
  pose proof (hwΓ := typing_wf_local hc).
  destruct (raised_case_parts hd hret hc side hbr hU hle hallowed) as [hretU [sideU hbrU]].
  pose proof (walk := case_predicate_ctx_inst hwΓ hd side hc).
  pose proof (conv := raised_spine walk hret hU hle).
  pose proof (hTp := case_type_sorting (wfΣ := wfΣ) hd hret side hc).
  assert (conv' : convSpec0 typing Σ Γ
      (case_type predctx (lift_predicate p U) indices c)
      (tUp ps U (case_type predctx p indices c)) (tSort U)).
  { unfold case_type, case_motive, lift_predicate. cbn. rw eps. exact conv. }
  pose proof (sortedU := fst (conv_typing wfΣ _  _ _ _ conv')).
  pose proof (htc := type_Case Σ Γ ci (lift_predicate p U) c brs indices U md id
    hd hretU hc sideU hbrU sortedU).
  eapply type_Lower; [|exact hTp|exact hU|exact hle].
  eapply type_Conv; [exact htc|exact (type_Up Σ _ _ ps U hTp hU hle)|exact conv'].
Qed.

Lemma case_branch_typing_types_gen {Γ ci q ps md id} :
  forall k ctors brs,
  All2i (fun i cdecl br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cdecl) ×
    let brctxty := case_branch_type ci.(ci_ind) md id q br
      (case_predicate_term ci md id q) i cdecl in
    (wf_local Σ (Γ ,,, brctxty.1) ×
    ((typing Σ (Γ ,,, brctxty.1) br.(bbody) (brctxty.2)) ×
    (typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps))))) k ctors brs ->
  All2 (fun br ty => typing Σ (Γ ,,, inst_case_branch_context q br) br.(bbody) ty)
    brs (case_branch_types ci md id q (case_predicate_term ci md id q) k ctors brs).
Proof.
  intros k ctors brs h.
  induction h as [|i x y l l' hxy h IHh]; cbn [case_branch_types]; constructor; [|exact IHh].
  destruct hxy as [alpha [_ [hb _]]].
  rw case_branch_type_fst (case_branch_context_eq alpha) in hb. exact hb.
Qed.

Lemma conv_branches_retype {Γ p q brs brs' typs typs'} :
  (forall br, inst_case_branch_context q br = inst_case_branch_context p br) ->
  conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A) Γ p brs brs' typs ->
  All2 (fun br ty => typing Σ (Γ ,,, inst_case_branch_context q br) br.(bbody) ty) brs typs' ->
  conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A) Γ q brs brs' typs'.
Proof.
  intros eq h. induction h as [|br br' ty brs0 brs0' tys0 hb h IHh] in typs' |- *;
    intros ht; depelim ht; constructor.
  - destruct hb as [ec cb]. split; [exact ec|]. rename t into tb. rw eq. rw eq in tb.
    exact (conversion_retype wfΣ cb tb).
  - exact (IHh _ ht).
Qed.


End RaisedCase.

(** A neutral case.  The comparison of the two nodes splits into the
    comparison of each component, each component's soundness turns it into a
    conversion, and the congruence assembles them; what the right side
    contributes besides its comparisons is its own typing, which the bridge
    carries over to the left context. *)
Theorem deep_neutral_case_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nbs nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeBothAt Σ nret ->
  branches_comparison_sound Σ nbs ->
  DeepNeutralContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  cbn [list_el_gen] in eTests.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel ht) as
    [ci [p [c [brs [mdL [idL [siL [sIL [nIL [TcL [nTcL [sCL hLL]]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL [hcL [hIL [hTcL [eNIL _]]]]]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [sIR [nIR [TcR [nTcR [sCR hRR]]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR [hcR [hIR [hTcR [eNIR _]]]]]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ esR].
  subst sCL sCR.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exact (deep_context_bridge wfΣ Γ Δ _ _ _ _
      hm hwLp hwRp hctxL hctxR eCtx hctxS). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _ hmPred hretL hretR eRet)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL) (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR) as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (deep_context_conv wfΣ Γ Δ _ _ _ _
    hm hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [cconv [heΞ hwΓΞ]]].
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cbrs := deep_branches_comparison wfΣ Γ Δ _ md id p p2
    id.(ind_ctors) 0 brs brs2 nbs nbs2 _ _ hm hbrsL hbrsR eBrs hbrsS hbcL hbcR).
  pose proof (cscrut0 := hscrutS Γ Δ c c2 TcL TcR siL siR nc2
    hm hcL hcR eScrut).
  pose proof (cscrut := conversion_retype wfΣ cscrut0 htcL).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : eq_sort Σ  U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut cbrs cret heΞ hwΓΞ
    ((conv_ctx_sym hwLp hwΓΞ cconv))
    (cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ md id hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 brs2 _ _ md id hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := conv_case_up typing Σ Γ  _ p c brs U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (conv_typing wfΣ _  _ _ _ c2')).
  pose proof (c3 := conv_case_up typing Σ Γ  _ p2 c2 brs2 U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := conv_Trans typing Σ Γ  _ _ _ _ hcl
    (conv_Sym typing Σ Γ  _ _ _ c1)
    (conv_Trans typing Σ Γ  _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll (normal_derivation_typing Σ _ ht)).
Qed.

(** A neutral case on an inductive without constructors.  The argument is the
    one above with two substitutions: there are no branches to compare, and
    the scrutinee is a proof, so its comparison comes from the normal
    predicate and already stands at the inductive it is eliminated at. *)
Theorem deep_neutral_case_empty_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeBothAt Σ nret ->
  DeepNormalContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  cbn [list_el_gen] in eTests.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  cbn [branches_el_gen] in eBrs.
  pose proof (nfNil_eqb_shape (Σ := Σ) eBrs) as ->.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel ht) as
    [ci [p [c [mdL [idL [nIL [sL hLL]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [ectL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL hcL]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [mdR [idR [nIR [sR hRR]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [ectR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR hcR]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ esR].
  subst sL sR.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exact (deep_context_bridge wfΣ Γ Δ _ _ _ _
      hm hwLp hwRp hctxL hctxR eCtx hctxS). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _ hmPred hretL hretR eRet)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL) (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR) as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (deep_context_conv wfΣ Γ Δ _ _ _ _
    hm hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [cconv [heΞ hwΓΞ]]].
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sSProp sSProp _
    hm hcL hcR eScrut htcL).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : eq_sort Σ  U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut All3_nil cret heΞ hwΓΞ
    ((conv_ctx_sym hwLp hwΓΞ cconv))
    (cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c [] _ _ md id hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 [] _ _ md id hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := conv_case_up typing Σ Γ  _ p c [] U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (conv_typing wfΣ _  _ _ _ c2')).
  pose proof (c3 := conv_case_up typing Σ Γ  _ p2 c2 [] U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := conv_Trans typing Σ Γ  _ _ _ _ hcl
    (conv_Sym typing Σ Γ  _ _ _ c1)
    (conv_Trans typing Σ Γ  _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll (normal_derivation_typing Σ _ ht)).
Qed.

(** A neutral case carrying its two test forms.  The relevant case with two
    substitutions: the declarations come from each side's data, and the
    scrutinee is at an irrelevant type, so its comparison is the normal one.
    The tests are asked nothing; the congruence does not read them. *)
Theorem deep_neutral_case_irrel_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nbs nc nl nr :
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeBothAt Σ nret ->
  branches_comparison_sound Σ nbs ->
  DeepNormalContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hparS hctxS hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  destruct nts2; cbn [list_el_gen] in eTests; try discriminate.
  apply andb_true_iff in eTests as [eL eTests2].
  destruct nts2_2; cbn [list_el_gen] in eTests2; try discriminate.
  apply andb_true_iff in eTests2 as [eR eNil].
  destruct nts2_2_2; try discriminate eNil. clear eNil.
  destruct (normal_derivation_neutral_case_irrel_inv ht) as
    [ci [p [c [brs [dL [nIL [sIL hLL]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hlL [hrL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL hcL]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_irrel_inv hw) as
    [ci2 [p2 [c2 [brs2 [dR [nIR [sIR hRR]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hlR [hrR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR hcR]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  rw eId in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ alL _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ alR _ _ _ _ _ esR].
  subst sIL sIR.
  (* The two sides declare the same inductive, and each carries the equation
     that names its single constructor and its single branch, so the branch
     walks of the two sides run along the same list. *)
  pose proof dL.(ic_one_constructor) as eCtorsL.
  pose proof dR.(ic_one_constructor) as eCtorsR.
  rw eId eCtorsL in eCtorsR. injection eCtorsR as eCd.
  rw -eCd in hbrsR.
  pose proof dL.(ic_one_branch) as eBrL.
  pose proof dR.(ic_one_branch) as eBrR.
  rw -eBrL in hbrsL. rw -eBrR in hbrsR.
  pose proof dL.(ic_scrutinee) as htcL.
  pose proof dR.(ic_scrutinee) as htcR.
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind (ic_mdecl dL) (ic_idecl dL) p)
    (Δ ,,, case_predicate_context ind (ic_mdecl dL) (ic_idecl dL) p2)).
  { exact (deep_context_bridge wfΣ Γ Δ _ _ _ _
      hm hwLp hwRp hctxL hctxR eCtx hctxS). }
  (* Both predicates are raised to the supremum of their sorts. *)
  destruct (hretS.2 _ _ (preturn p) (preturn p2) nret2 _ _ hmPred hretL hretR eRet)
    as [[cmin [lcL lcR]] hupper].
  set (U := Sort.sup (psort p) (psort p2)).
  pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hretTL) (typing_wf_sort wfΣ hretTR')).
  destruct (leq_sort_sup_of_common _ cmin (psort p) (psort p2) lcL lcR) as [hleL hleR].
  pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ alL alR).
  pose proof (cret := hupper U hU hleL hleR).
  destruct (deep_context_conv wfΣ Γ Δ _ _ _ _
    hm hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [cconv [heΞ hwΓΞ]]].
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind (ic_mdecl dL) cdecl)) [ic_cdecl dL] brs).
  { rw -eCtorsL. destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind (ic_mdecl dL) cdecl)) [ic_cdecl dL] brs2).
  { rw -eCtorsL. destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cbrs := deep_branches_comparison wfΣ Γ Δ _ (ic_mdecl dL)
    (ic_idecl dL) p p2 [ic_cdecl dL] 0 brs brs2 nbs nbs2 _ _
    hm hbrsL hbrsR eBrs hbrsS hbcL hbcR).
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sSProp sSProp _
    hm hcL hcR eScrut htcL).
  destruct (raised_case_parts Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed)
    as [hretUL [hsideUL hbrtUL]].
  destruct (raised_case_parts Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed)
    as [hretUR [hsideUR hbrtUR]].
  assert (eU : eq_sort Σ  U U) by (cbn; reflexivity).
  pose proof (cstep := case_comparison_assembled wfΣ
    (p := lift_predicate p U) (p' := lift_predicate p2 U)
    hwΓ hdL hretUL hsideUL hbrtUL htcL hretUR hsideUR hbrtUR htcR' eU eU hu hargs
    cscrut cbrs cret heΞ hwΓΞ
    ((conv_ctx_sym hwLp hwΓΞ cconv))
    (cconv)).
  pose proof (hTL := raised_case_typing Σ wfΣ hdL hretTL htcL hsideL hbrtL hU hleL hallowed).
  pose proof (hTR := raised_case_typing Σ wfΣ hdL hretTR' htcR' hsideR' hbrtR' hU hleR hallowed).
  pose proof (hcaseL := type_Case Σ Γ _ p c brs _ _ (ic_mdecl dL) (ic_idecl dL) hdL hretTL htcL hsideL hbrtL
    (case_type_sorting (wfΣ := wfΣ) hdL hretTL hsideL htcL)).
  pose proof (hcaseR := type_Case Σ Γ _ p2 c2 brs2 _ _ (ic_mdecl dL) (ic_idecl dL) hdL hretTR' htcR' hsideR' hbrtR'
    (case_type_sorting (wfΣ := wfΣ) hdL hretTR' hsideR' htcR')).
  pose proof (c1 := conv_case_up typing Σ Γ  _ p c brs U _ hU
    hleL hTL hcaseL).
  pose proof (c2' := conversion_retype wfΣ cstep hTL).
  pose proof (hTR2 := snd (conv_typing wfΣ _  _ _ _ c2')).
  pose proof (c3 := conv_case_up typing Σ Γ  _ p2 c2 brs2 U _ hU
    hleR hTR hcaseR).
  pose proof (c3' := conversion_retype wfΣ c3 hTR2).
  pose proof (hcl := typing_closed_context hcaseL).
  pose proof (cAll := conv_Trans typing Σ Γ  _ _ _ _ hcl
    (conv_Sym typing Σ Γ  _ _ _ c1)
    (conv_Trans typing Σ Γ  _ _ _ _ hcl c2' c3')).
  exact (conversion_retype wfΣ cAll (normal_derivation_typing Σ _ ht)).
Qed.

(** A block's own context is well formed as soon as one of its definitions
    has a body, and it is the ambient context when the block is empty. *)
Lemma wf_local_fix_context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ} {mfix : mfixpoint} :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof.
  intros hwΓ h. destruct mfix as [|d ds]; [exact hwΓ|].
  depelim h. now eapply lift_typing_wf_local.
Qed.

(** A fixed point's typing supplies the block's own premises, through any
    trailing change of type.  It is how the right side's premises reach the
    left context, the guard condition travelling along nothing else. *)
Lemma typing_fix_block {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ mfix idx T} :
  typing Σ Γ (tFix mfix idx) T ->
  fix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_fixpoint Σ mfix ×
  All (fun ob => typing Σ Γ (ob_lambda ob) (ob_pi ob) × typing Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob))) (guard_obligations Σ mfix).
Proof.
  intro h. depind h.
  all: try solve [match goal with IH : _ |- _ => exact IH end].
  refine (_, (_, (_, (_, _)))); eassumption.
Qed.

(** A neutral fixed point: the two blocks compare definition by definition,
    and [conv_Fix] is then carried along the two spines.  The right block's
    premises come from its typing, which the bridge does carry over. *)
Theorem deep_neutral_fix_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) idx nds nargs :
  mfix_comparison_sound Σ nds ->
  spine_comparison_sound Σ nargs ->
  DeepNeutralContextComparisonAt Σ (nfFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B s s' m hm ht hw e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (normal_derivation_neutral_fix_inv ht) as
    [mfix [decl [args [AL [-> [hnth [htL
      [hgL [htyL [hbodL [hwfL [hobL [hmfL hspL]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_fix_inv hw) as
    [mfix' [decl' [args' [AR [-> [hnth' [htR
      [hgR [htyR [hbodR [hwfR [hobR [hmfR hspR]]]]]]]]]]]]].
  pose proof (hwΓ := typing_wf_local htL).
  pose proof (hwΔ := typing_wf_local htR).
  (* the right block's premises, read in the left context *)
  pose proof (hFixR := type_Fix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR hobR).
  pose proof (hFixRΓ := normal_ctx_bridge_typing wfΣ hm hFixR).
  destruct (typing_fix_block hFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ [hwfRΓ hobRΓ]]]].
  (* the two blocks, definition by definition *)
  pose proof (htypes := deep_mfix_types_comparison wfΣ Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS).
  pose proof (hbridge := normal_ctx_bridge_fix_context_chain wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    (All2_impl htypes (fun _ _ p => p.2))).
  pose proof (hblock := deep_mfix_comparison wfΣ Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS).
  (* the blocks are compared through their raised copies *)
  pose proof (cFix := fix_up_assembly Σ wfΣ Γ mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hobL hobRΓ
    (All2_impl htypes (fun _ _ p => p.1)) hblock).
  (* and the congruence is carried along the two spines *)
  pose proof (hHeadL := type_Fix Σ Γ mfix idx decl
    hwΓ hgL hnth htyL hbodL hwfL hobL).
  pose proof (hHeadR := type_Fix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR hobR).
  pose proof (cSpine := deep_spine_comparison wfΣ Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) AL AR args args'
    (tFix mfix idx) (tFix mfix' idx)
    hm hspL hspR eArgs hargsS hHeadL hHeadR cFix).
  exact (conversion_retype wfΣ cSpine (normal_derivation_typing Σ _ ht)).
Qed.

(** A cofixpoint applied to a spine is a VALUE at its inductive type, so its
    node is a normal form.  Only one rule builds it: no neutral rule produces
    a cofixpoint form. *)
Lemma deep_normal_whnf_cofix_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s idx nds nargs} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ mfix decl args T,
    t = mkApps (tCoFix mfix idx) args ×
    nth_error mfix idx = Some decl ×
    cofix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_cofixpoint Σ mfix ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tCoFix mfix idx) decl.(dtype) args nargs T.
Proof.
  intro h. unfold deep_normal_whnf in h. depind h; try discriminate; try nf_up_absurd.
  - injection H; intros; subst.
    exists mfix, decl, args, T.
    refine (eq_refl, (_, (_, (_, (_, (_, (_, _))))))); eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
  - (* the shape is read below the lift *)
    eauto.
Qed.

Lemma deep_normal_cofix_certificate {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s idx nds nargs} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ mfix decl args T TL,
    deep_red_term Σ Γ t (mkApps (tCoFix mfix idx) args) TL s ×
    nth_error mfix idx = Some decl ×
    typing Σ Γ (mkApps (tCoFix mfix idx) args) TL ×
    cofix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_cofixpoint Σ mfix ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ (tCoFix mfix idx) decl.(dtype) args nargs T.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_cofix_shape h3)
    as [mfix [decl [args [T [-> [hnth [hg [hty [hbod [hwf [hmf hsp]]]]]]]]]]].
  exists mfix, decl, args, T, A'.
  refine (h2, (hnth, (normal_derivation_typing Σ _ h3,
    (hg, (hty, (hbod, (hwf, (hmf, hsp)))))))).
Qed.

Lemma typing_cofix_block {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T ->
  cofix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_cofixpoint Σ mfix.
Proof.
  intro h. depind h.
  all: try solve [match goal with IH : _ |- _ => exact IH end].
  refine (_, (_, (_, _))); eassumption.
Qed.

(** * Primitive values *)

Lemma deep_normal_whnf_prim_int_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s i} :
  deep_normal_whnf Σ Γ t (nfPrimInt i) A nA s -> t = tPrim (primInt; primIntModel i).
Proof.
  intro h. unfold deep_normal_whnf in h. depind h; try discriminate; try nf_up_absurd.
  - now injection H as <-.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf. discriminate hf.
  - eauto.
Qed.

Lemma deep_normal_whnf_prim_float_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s f} :
  deep_normal_whnf Σ Γ t (nfPrimFloat f) A nA s -> t = tPrim (primFloat; primFloatModel f).
Proof.
  intro h. unfold deep_normal_whnf in h. depind h; try discriminate; try nf_up_absurd.
  - now injection H as <-.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf. discriminate hf.
  - eauto.
Qed.

Lemma deep_normal_whnf_prim_string_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s st} :
  deep_normal_whnf Σ Γ t (nfPrimString st) A nA s -> t = tPrim (primString; primStringModel st).
Proof.
  intro h. unfold deep_normal_whnf in h. depind h; try discriminate; try nf_up_absurd.
  - now injection H as <-.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf. discriminate hf.
  - eauto.
Qed.

Lemma deep_normal_whnf_prim_array_shape {cf : checker_flags} {gc : GuardChecker}
    {Σ : global_env_ext} {Γ t A nA s nU nTy nDef nVals} :
  deep_normal_whnf Σ Γ t (nfPrimArray nU nTy nDef nVals) A nA s ->
  ∑ a, t = tPrim (primArray; primArrayModel a) × nU = nfUniverse a.(array_universe) ×
    deep_type Σ Γ a.(array_type) nTy (sType a.(array_universe)) ×
    deep_normal Σ Γ a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe)) ×
    deep_prims Σ Γ a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals.
Proof.
  intro h. unfold deep_normal_whnf in h. depind h; try discriminate; try nf_up_absurd.
  - injection H; intros; subst. exists a. refine (eq_refl, (eq_refl, (_, (_, _)))); eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf. discriminate hf.
  - eauto.
Qed.

(** Two primitive values whose forms agree are convertible once both are
    typed: scalars by [conv_Prim] with literal equality, arrays componentwise. *)
Lemma prim_typing_hyps_of {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ p T} : typing Σ Γ (tPrim p) T ->
  ∑ prim_ty cdecl, primitive_constant Σ (prim_val_tag p) = Some prim_ty ×
    declared_constant Σ prim_ty cdecl × primitive_invariants (prim_val_tag p) cdecl ×
    primitive_typing_hyps typing Σ Γ p.
Proof. intro h. depind h; [|eauto..]. do 2 eexists. repeat split; eassumption. Qed.

Lemma deep_normal_prim_scalar_context_comparison {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) n
    (scalar : match n with nfPrimInt _ | nfPrimFloat _ | nfPrimString _ => True | _ => False end) :
  DeepNormalContextComparisonAt Σ n.
Proof.
  intros Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  unfold deep_normal in ht, hw.
  destruct n; try contradiction; destruct m; cbn [normal_form_eqb] in e; try discriminate;
    depelim ht; try discriminate; depelim hw; try discriminate; try nf_up_absurd.
  all: pose proof (hL := normal_derivation_typing Σ _ ht3); cbn [normalization_typing] in hL.
  all: match goal with
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimInt _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_int_shape (Σ := Σ)) in h
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimFloat _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_float_shape (Σ := Σ)) in h
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimString _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_string_shape (Σ := Σ)) in h
    end.
  all: match goal with
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimInt _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_int_shape (Σ := Σ)) in h
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimFloat _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_float_shape (Σ := Σ)) in h
    | h : certified_derivation _ (nj_normal_whnf _ _ (nfPrimString _) _ _ _) |- _ =>
        apply (deep_normal_whnf_prim_string_shape (Σ := Σ)) in h
    end.
  all: subst.
  all: match goal with
    | h : (_ == _) = true |- _ => apply eqb_eq in h; subst
    | h : prim_string_eqb _ _ = true |- _ => apply prim_string_eqb_spec in h; subst
    end.
  all: refine (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ _ _ T _ _ hm ht2 hw2 _ hT).
  all: destruct (prim_typing_hyps_of hL) as (c & cd & hc & hd & hinv & hyps).
  all: refine (conversion_retype wfΣ (conv_Prim typing Σ Γ  _ _ c cd (typing_wf_local hL) hc hd hinv hyps hyps _) hL).
  all: constructor.
Qed.

(** The value lists of two arrays whose forms agree are pairwise convertible. *)
Lemma deep_prims_comparison {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ A B nA mA s s' :
  forall vs ws n m, normal_ctx_bridge Σ Γ Δ ->
  deep_prims Σ Γ A nA s vs n -> deep_prims Σ Δ B mA s' ws m ->
  normal_form_eqb Σ n m = true -> args_comparison_sound Σ n ->
  All2 (fun v w => convSpec0 typing Σ Γ  v w A) vs ws.
Proof.
  intros vs. induction vs as [|v vs IH]; intros ws n m hm hv hw e sound;
    unfold deep_prims in hv, hw; depelim hv; depelim hw; try discriminate; try nf_up_absurd.
  - constructor.
  - cbn [normal_form_eqb] in e. apply andb_true_iff in e as [e1 e2].
    cbn [args_comparison_sound] in sound. destruct sound as [sv svs].
    constructor.
    + exact (sv Γ Δ _ _ _ _ _ _ _ _ _ _ hm hv1 hw1 e1 (normal_derivation_typing Σ _ hv1)).
    + exact (IH _ _ _ hm hv2 hw2 e2 svs).
Qed.

Theorem deep_normal_prim_array_context_comparison {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) nU nTy nDef nVals :
  DeepTypeContextComparisonAt Σ nTy ->
  DeepNormalContextComparisonAt Σ nDef ->
  args_comparison_sound Σ nVals ->
  DeepNormalContextComparisonAt Σ (nfPrimArray nU nTy nDef nVals).
Proof.
  intros cTy cDef cVals Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  unfold deep_normal in ht, hw.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  depelim ht; try discriminate. depelim hw; try discriminate; try nf_up_absurd.
  pose proof (hL := normal_derivation_typing Σ _ ht3); cbn [normalization_typing] in hL.
  destruct (deep_normal_whnf_prim_array_shape ht3) as (a & -> & -> & tyL & defL & valsL).
  destruct (deep_normal_whnf_prim_array_shape hw3) as (a' & -> & -> & tyR & defR & valsR).
  match goal with h : _ && _ && _ && _ = true |- _ =>
    apply andb_true_iff in h as [h eVals]; apply andb_true_iff in h as [h eDef];
    apply andb_true_iff in h as [eU eTy] end.
  cbn [normal_form_eqb] in eU. apply normal_universe_eqb_spec in eU.
  refine (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ _ _ T _ _ hm ht2 hw2 _ hT).
  destruct (prim_typing_hyps_of hL) as (c & cd & hc & hd & hinv & hyps).
  pose proof (hR := normal_derivation_typing Σ _ hw3); cbn [normalization_typing] in hR.
  destruct (prim_typing_hyps_of (normal_ctx_bridge_typing wfΣ hm hR)) as (c' & cd' & hc' & hd' & hinv' & hyps').
  refine (conversion_retype wfΣ (conv_Prim typing Σ Γ  (primArray; primArrayModel a) (primArray; primArrayModel a') c cd (typing_wf_local hL) hc hd hinv hyps hyps' _) hL).
  constructor.
  - assumption.
  - exact (cTy Γ Δ _ _ _ _ _ hm tyL tyR eTy).
  - exact (cDef Γ Δ _ _ _ _ _ _ _ _ _ _ hm defL defR eDef (normal_derivation_typing Σ _ defL)).
  - exact (deep_prims_comparison wfΣ Γ Δ _ _ _ _ _ _ _ _ _ _ hm valsL valsR eVals cVals).
Qed.

(** A cofixpoint node.  The fixed point's argument after reducing both sides
    to their value, and transported back along those reductions. *)
Theorem deep_normal_cofix_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) idx nds nargs :
  mfix_comparison_sound Σ nds ->
  spine_comparison_sound Σ nargs ->
  DeepNormalContextComparisonAt Σ (nfCoFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (deep_normal_cofix_certificate ht) as
    [mfix [decl [args [TS [TL [hrL [hnth [htL
      [hgL [htyL [hbodL [hwfL [hmfL hspL]]]]]]]]]]]]].
  destruct (deep_normal_cofix_certificate hw) as
    [mfix' [decl' [args' [TS' [TR [hrR [hnth' [htR
      [hgR [htyR [hbodR [hwfR [hmfR hspR]]]]]]]]]]]]].
  pose proof (hwΓ := typing_wf_local htL).
  pose proof (hwΔ := typing_wf_local htR).
  pose proof (hCoFixR := type_CoFix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (hCoFixRΓ := normal_ctx_bridge_typing wfΣ hm hCoFixR).
  destruct (typing_cofix_block hCoFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  pose proof (htypes := deep_mfix_types_comparison wfΣ Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS).
  pose proof (hbridge := normal_ctx_bridge_fix_context_chain wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    (All2_impl htypes (fun _ _ p => p.2))).
  pose proof (hblock := deep_mfix_comparison wfΣ Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS).
  pose proof (cCoFix := cofix_up_assembly Σ wfΣ Γ mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ
    (All2_impl htypes (fun _ _ p => p.1)) hblock).
  pose proof (hHeadL := type_CoFix Σ Γ mfix idx decl
    hwΓ hgL hnth htyL hbodL hwfL).
  pose proof (hHeadR := type_CoFix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (cSpine := deep_spine_comparison wfΣ Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) TS TS' args args'
    (tCoFix mfix idx) (tCoFix mfix' idx)
    hm hspL hspR eArgs hargsS hHeadL hHeadR cCoFix).
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (mkApps (tCoFix mfix idx) args) (mkApps (tCoFix mfix' idx) args')
    TL TR T s s' hm hrL hrR (conversion_retype wfΣ cSpine htL) hT).
Qed.

(** The forms that may stand where a type is compared: the neutral ones, and
    the sorts, products and inductives. *)
Definition type_form_nf (n : normal_form) : bool :=
  match n with
  | nfSort _ | nfProd _ _ _ _ _ | nfInd _ _ _ => true
  | _ => neutral_nf n
  end.

(** The forms whose comparison is sound in bridged contexts and at unrelated
    types.  A component is only required to be compared soundly in its own
    right, so nested applications, abstractions, products, inductives,
    constructors, proofs and atoms are all covered; the head of an application
    is kept neutral by its own side condition. *)
Inductive sound_form {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    : normal_form -> Type :=
| sf_atom n atom : normal_atom n = Some atom -> sound_form Σ n
| sf_proof p : DeepTypeContextComparisonAt Σ p -> sound_form Σ (nfProof p)
| sf_app r sa sb head dom cod arg :
    neutral_nf head = true -> sound_form Σ head ->
    DeepTypeElUpperAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    DeepTypeElUpperAt Σ cod ->
    sound_form Σ arg ->
    sound_form Σ (nfApp r sa sb head dom cod arg)
| sf_lambda r sa sb dom cod body :
    DeepTypeElUpperAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    DeepTypeElUpperAt Σ cod ->
    sound_form Σ body ->
    sound_form Σ (nfLambda r sa sb dom cod body)
| sf_prod r sa sb dom cod :
    DeepTypeElUpperAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    DeepTypeElUpperAt Σ cod ->
    sound_form Σ (nfProd r sa sb dom cod)
| sf_ind i u args : args_comparison_sound Σ args ->
    sound_form Σ (nfInd i (normal_instance u) args)
| sf_construct i k u args : k <> 0 -> args_comparison_sound Σ args ->
    sound_form Σ (nfConstruct i k (normal_instance u) args)
(* The constructor of an inductive that is NOT a record, at any index.  What
   rules out the record rule here is the declaration and not [k <> 0], so
   this covers the first constructor as well, which the clause above cannot
   reach. *)
| sf_construct_nonrecord i k u args md id cd :
    declared_constructor Σ (i, k) md id cd ->
    eta_record id = false ->
    args_comparison_sound Σ args ->
    sound_form Σ (nfConstruct i k (normal_instance u) args)
(* A record with NO fields, which is eta for unit.  Its expansion is the
   constructor applied to the parameters alone, so the eta rule's premise is
   reflexivity and the two sides have only their record TYPE to agree on. *)
| sf_record_unit ind u args md id cd :
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    id.(ind_projs) = [] ->
    args_comparison_sound Σ args ->
    sound_form Σ (nfConstruct ind 0 (normal_instance u) args)
(* General records use the normalization rule's complete constructor spine.
   Their projections are compared after realigning the two record type
   presentations, then the record eta rule folds the expansions. *)
| sf_record ind u args md id cd :
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    args_comparison_sound Σ args ->
    sound_form Σ (nfConstruct ind 0 (normal_instance u) args)
| sf_proj p u params sp scrutinee :
    args_comparison_sound Σ params ->
    neutral_nf scrutinee = true -> sound_form Σ scrutinee ->
    sound_form Σ (nfProj p (normal_instance u) params sp scrutinee)
(* A case carries the declaration it eliminates and its relevance, because
   the walk that reaches a neutral case is the one the relevant rule builds:
   the rule for an inductive without constructors normalizes its scrutinee as
   a normal form at an irrelevant type, not as a neutral one, and so is
   sound for a different reason. *)
| sf_case ind npar r pso u nparams nctx nret nbs nc md id :
    declared_inductive Σ ind md id ->
    id.(ind_relevance) = Relevant ->
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeBothAt Σ nret ->
    branches_comparison_sound Σ nbs ->
    neutral_nf nc = true -> sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nbs nc nfNil)
(* The rule for an inductive without constructors.  Its scrutinee is a proof,
   so what its comparison needs of it is the normal soundness and not the
   neutral one, and there are no branches to compare. *)
| sf_case_empty ind npar r pso u nparams nctx nret nc md id :
    declared_inductive Σ ind md id ->
    id.(ind_relevance) = Irrelevant ->
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeBothAt Σ nret ->
    sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nfNil nc nfNil)
(* The irrelevant singleton rule, whose node keeps the two type forms its
   guard compared.  Those are asked nothing; the scrutinee is at an
   irrelevant type, as above, so its comparison is the normal one. *)
| sf_case_irrel ind npar r pso u nparams nctx nret nbs nc nl nr :
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeBothAt Σ nret ->
    branches_comparison_sound Σ nbs ->
    sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil)))
(* A fixed point stuck on its recursive argument.  Its block and its spine
   carry the comparisons of their own components, as a case's parameters and
   branches do; the head of the spine is the block itself, so unlike an
   application there is no neutral side condition to impose. *)
| sf_fix idx nds nargs :
    mfix_comparison_sound Σ nds ->
    spine_comparison_sound Σ nargs ->
    sound_form Σ (nfFix idx nds nargs)
(* A cofixpoint applied to a spine.  It asks for the same two things as a
   fixed point; it is a value at its inductive type rather than a neutral
   form, which is why its comparison reduces both sides first. *)
| sf_cofix idx nds nargs :
    mfix_comparison_sound Σ nds ->
    spine_comparison_sound Σ nargs ->
    sound_form Σ (nfCoFix idx nds nargs).

(** The three conclusions are proved together because the application step
    needs the neutral comparison of the head and the normal comparison of the
    argument at the same time, and a component in type position needs the type
    comparison of a form the same induction establishes. *)
Theorem sound_form_context_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) n (h : sound_form Σ n) :
  (neutral_nf n = true -> DeepNeutralContextComparisonAt Σ n) ×
  DeepNormalContextComparisonAt Σ n ×
  (type_form_nf n = true -> DeepTypeBothAt Σ n).
Proof.
  induction h as [n atom eAtom|p hp|r sa sb head dom cod arg hneu hHead IHhead
    hDom hCod hCodUp hArg IHarg|r sa sb dom cod body hDom hCod hCodUp hBody IHbody
    |r sa sb dom cod hDom hCod hCodUp|i u args hargs|i k u args hk hargs
    |ni nk nu nargs nmd nid ncd hdn hpn hargsn
    |ri ru rargs rmd rid rcd hdr hetar hprojsr hargsr
    |ri ru rargs rmd rid rcd hdr hetar hargsr
    |p u params spj scrut hparams hneu hScrut IHscrut
    |cind cnpar cr cpso cu cnparams cnctx cnret cnbs cnc cmd cid
     hdc hrelc hparamsc hctxc hretc hbrsc hneuc hScrutc IHscrutc
    |eind enpar er epso eu enparams enctx enret enc emd eid
     hde hrele hparamse hctxe hrete hScrute IHscrute
    |iind inpar ir ipso iu inparams inctx inret inbs inc inl inr
     hparamsi hctxi hreti hbrsi hScruti IHscruti
    |fidx fnds fnargs hdefsf hargsf
    |cfidx cfnds cfnargs hdefscf hargscf].
  - split; [|split].
    + intro hneu.
      destruct n; cbn [normal_atom neutral_nf] in eAtom, hneu; try discriminate.
      * exact (deep_neutral_rel_context_comparison wfΣ index).
      * destruct (read_normal_instance n) as [u|] eqn:eu;
          cbn in eAtom; try discriminate.
        apply read_normal_instance_decode in eu. subst n.
        exact (deep_neutral_const_context_comparison wfΣ name u).
    + intros Γ Δ t w A B m nA mA sa sb T hm ht hw eq hT.
      exact (deep_normal_atomic_context_retype wfΣ Γ Δ t w A B n m nA mA
        sa sb T hm ht hw eq (existT _ atom eAtom) hT).
    + intros _. apply (deep_type_core_both wfΣ).
      * destruct n; cbn in eAtom |- *; first [discriminate eAtom|reflexivity].
      * intros Γ Δ A B m S S' hm hA hB eq.
        exact (deep_type_atomic_context_comparison_sound wfΣ Γ Δ A B n m S S'
          hm hA hB eq (existT _ atom eAtom)).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_proof_context_comparison wfΣ p hp).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfApp r sa sb head dom cod arg)).
    { exact (deep_neutral_app_context_comparison_step wfΣ
        r sa sb head dom cod arg hDom hCodUp (IHhead.1 hneu) IHarg.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfApp r sa sb head dom cod arg) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfApp r sa sb head dom cod arg) eq_refl hNeutral).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_lambda_context_comparison_step wfΣ
        r sa sb dom cod body hDom hCod hCodUp IHbody.2.1).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_product_context_comparison wfΣ
        r sa sb dom cod hDom hCodUp).
    + intros _.
      exact (deep_type_product_both wfΣ r sa sb dom cod hDom hCodUp).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_ind_args_context_comparison wfΣ i u args hargs).
    + intros _.
      exact (deep_type_ind_args_both wfΣ i u args hargs).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_construct_positive_context_comparison wfΣ
        i k u args hk hargs).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_construct_nonrecord_context_comparison wfΣ
        ni nk nu nargs nmd nid ncd hdn hpn hargsn).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_record_unit_context_comparison wfΣ
        ri ru rargs rmd rid rcd hdr hetar hprojsr hargsr).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_record_context_comparison wfΣ
        ri ru rargs rmd rid rcd hdr hetar hargsr).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfProj p (normal_instance u) params spj scrut)).
    { exact (deep_neutral_proj_context_comparison wfΣ p u params spj scrut
        hparams (IHscrut.1 hneu)). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfProj p (normal_instance u) params spj scrut) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfProj p (normal_instance u) params spj scrut) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase cind cnpar cr cpso (normal_instance cu)
         cnparams cnctx cnret cnbs cnc nfNil)).
    { exact (deep_neutral_case_context_comparison wfΣ cind cnpar cr cpso cu
        cnparams cnctx cnret cnbs cnc cmd cid hdc hrelc hparamsc hctxc hretc
        hbrsc (IHscrutc.1 hneuc)). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase cind cnpar cr cpso (normal_instance cu)
           cnparams cnctx cnret cnbs cnc nfNil) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfCase cind cnpar cr cpso (normal_instance cu)
           cnparams cnctx cnret cnbs cnc nfNil) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase eind enpar er epso (normal_instance eu)
         enparams enctx enret nfNil enc nfNil)).
    { exact (deep_neutral_case_empty_context_comparison wfΣ eind enpar er epso
        eu enparams enctx enret enc emd eid hde hrele hparamse hctxe hrete
        IHscrute.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase eind enpar er epso (normal_instance eu)
           enparams enctx enret nfNil enc nfNil) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfCase eind enpar er epso (normal_instance eu)
           enparams enctx enret nfNil enc nfNil) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase iind inpar ir ipso (normal_instance iu)
         inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))).
    { exact (deep_neutral_case_irrel_context_comparison wfΣ iind inpar ir ipso
        iu inparams inctx inret inbs inc inl inr
        hparamsi hctxi hreti hbrsi IHscruti.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase iind inpar ir ipso (normal_instance iu)
           inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))
        eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfCase iind inpar ir ipso (normal_instance iu)
           inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))
        eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfFix fidx fnds fnargs)).
    { exact (deep_neutral_fix_context_comparison wfΣ fidx fnds fnargs
        hdefsf hargsf). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfFix fidx fnds fnargs) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_both wfΣ
        (nfFix fidx fnds fnargs) eq_refl hNeutral).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_cofix_context_comparison wfΣ cfidx cfnds cfnargs
        hdefscf hargscf).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
Qed.

(** All normalization judgments expose the component comparisons needed by
    their enclosing rule.  In particular, a normal derivation supplies its
    own context comparison, so no separate fragment witness is required. *)

Lemma deep_normal_whnf_up_shape {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA S0 s s' nB :
  deep_normal_whnf Σ Γ t (nfUp s s' nB) A nA S0 ->
  ∑ B S U,
    t = tUp s s' B × raises Σ Γ (tSort S) A ×
    deep_normal_whnf Σ Γ t (nfUp s s' nB) (tSort S) (nfSort S) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  nf_up_inj.
  do 3 eexists. split; [reflexivity|]. split; [eassumption|]. exact hw.
Qed.

Lemma deep_normal_whnf_up_as_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ s s' B nB S U :
  deep_normal_whnf Σ Γ (tUp s s' B) (nfUp s s' nB) (tSort S) (nfSort S) U ->
  deep_type_whnf Σ Γ (tUp s s' B) (nfUp s s' nB) S.
Proof.
  intro h. unfold deep_normal_whnf in h. depelim h; try discriminate; try nf_up_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  all: try (exfalso; match goal with H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf _ _ H) as hf;
    cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
  try match goal with H : nfUp _ _ _ = nf_up _ _ _ |- _ => rewrite H; clear H end.
  repeat match goal with H : nfUp _ _ _ = nfUp _ _ _ |- _ => injection H; clear H; intros; subst
    | H : tUp _ _ _ = tUp _ _ _ |- _ => injection H; clear H; intros; subst end.
  match goal with hU : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
    destruct (inversion_tUp hU) as (_ & ws' & _) end.
  unfold deep_type_whnf. eapply dn_type_up; try eassumption.
Qed.

Lemma deep_normal_up_reduction_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t A nA S0 s s' nB :
  deep_normal Σ Γ t (nfUp s s' nB) A nA S0 ->
  ∑ t' A' B S U,
    deep_red_type Σ Γ A A' S0 ×
    deep_red_term Σ Γ t t' A' S0 ×
    t' = tUp s s' B × whnf Σ Γ t' ×
    raises Σ Γ (tSort S) A' ×
    deep_normal_whnf Σ Γ t' (nfUp s s' nB) (tSort S) (nfSort S) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  assert (hwt : whnf Σ Γ t').
  { clear -h2. unfold deep_red_term in h2. depelim h2. assumption. }
  destruct (deep_normal_whnf_up_shape Σ Γ t' A' nA S0 s s' nB h3)
    as [B [S [U [et [hr hw]]]]].
  exists t', A', B, S, U.
  repeat split; assumption.
Qed.

(** A lifted code compared as a term, through its comparison as a type. *)
Theorem deep_normal_up_context_comparison {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) s s' nB :
  DeepTypeContextComparisonAt Σ nB ->
  DeepNormalContextComparisonAt Σ (nfUp s s' nB).
Proof.
  intros hIn Γ Δ t w A B m nA mA s0 s0' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof (deep_type_up_context_comparison wfΣ s s' nB hIn) as hUp.
  cbn [normal_form_eqb] in e.
  destruct (deep_normal_up_reduction_certificate Σ Γ t A nA s0 s s' nB ht)
    as [t' [TL [X [S [U [hrA [hrT [et [hwt [hrS hW]]]]]]]]]].
  destruct (deep_normal_up_reduction_certificate Σ Δ w B mA s0' _ _ _ hw)
    as [w' [TR [Y [S' [U' [hrB [hrW [ew [hww [hrS' hW']]]]]]]]]].
  subst t' w'.
  pose proof (deep_type_whnf_to_type Σ Γ _ _ S hwt
    (deep_normal_whnf_up_as_type Σ Γ _ _ _ _ S U hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ _ _ S' hww
    (deep_normal_whnf_up_as_type Σ Δ _ _ _ _ S' U' hW')) as hB.
  pose proof (hUp Γ Δ _ _ _ S S' hm hA hB e) as cUp.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ TL TR T s0 s0'
    hm hrT hrW (raises_conv hrS cUp) hT).
Qed.

(* BEGIN-VARIANCE-BLOCK *)
(** * Terms normalized at a sort are types

    A term normalized at a sort has the form its normalization as a type
    gives.  The arguments of a node of a variance block are normalized as
    terms, and those standing at a declared sort are compared as types. *)
Section VarianceForms.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma certified_step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

Lemma certified_red_from_sort Γ s X :
  whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. depelim h; [reflexivity|].
  exfalso. pose proof (certified_step_not_value_former _ _ _ h1) as hs.
  discriminate hs.
Qed.

Definition certified_neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => certified_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma certified_neutral_whne {j} (h : certified_derivation Σ j) :
  certified_neutral_whne_property j.
Proof.
  induction h; cbn [certified_neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption; reflexivity. }
  eapply dn_whne_case_irrel; eassumption.
Qed.

Lemma sort_typed_whnf_is_type {Γ t n S nS s'} :
  deep_normal_whnf Σ Γ t n (tSort S) nS s' -> deep_type_whnf Σ Γ t n S.
Proof.
  intro h. unfold deep_normal_whnf in h.
  remember (tSort S) as A eqn:eA. depelim h; try discriminate eA.
  - noconf eA. eapply dn_type_sort; eassumption.
  - noconf eA. eapply dn_type_prod; eassumption.
  - noconf eA. eapply dn_type_ind; eassumption.
  - noconf eA. eapply dn_type_indV; eassumption.
  - noconf eA.
    match goal with hty : certified_derivation Σ (nj_type_whnf _ (tSort _) _ _) |- _ =>
      pose proof hty as hty'; depelim hty'
    end.
    2:{ exfalso. match goal with
        | hw : certified_derivation Σ (nj_whne _ (tSort _)) |- _ =>
            exact (deep_whne_not_sort Σ _ _ hw) end. }
    match goal with hn : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
      eapply dn_type_neutral;
        [eassumption|exact (certified_neutral_whne hn)
        |exact hn|eassumption|] end.
    match goal with he : normal_type_el_eqb _ _ ?x _ _ = true |- _ =>
      assert (hx : nf_el_core x = true) by reflexivity;
      rw (el_gen_generic _ _ _ _ _ _ hx) in he; rw (el_gen_generic _ _ _ _ _ _ hx);
      apply andb_true_iff in he; destruct he as [h1' h2'];
      apply andb_true_iff; split; [|exact h2'] end.
    eapply normal_sort_eqb_trans; [|eassumption].
    apply normal_sort_eqb_sym; eassumption.
  - noconf eA.
    match goal with ht : Σ ;;; Γ |- tUp _ _ _ : tSort _ |- _ =>
      destruct (inversion_tUp ht) as [_ [ws' _]] end.
    eapply dn_type_up; eassumption.
Qed.

Lemma sort_typed_normal_is_type {Γ t n S nS s'} :
  deep_normal Σ Γ t n (tSort S) nS s' -> deep_type Σ Γ t n S.
Proof.
  intro h. unfold deep_normal in h.
  remember (tSort S) as A eqn:eA. depelim h.
  - subst A.
    depelim h1.
    pose proof (certified_red_from_sort _ _ _ h1_1) as ->.
    depelim h2.
    eapply dn_type_red.
    + eapply dn_red_type; eassumption.
    + exact (sort_typed_whnf_is_type h3).
  - exfalso. subst A.
    unfold deep_type in h. depelim h.
    depelim h1.
    pose proof (certified_red_from_sort _ _ _ h1_1) as ->.
    depelim h2.
    2:{ exact (deep_whne_not_sort Σ _ _ h2_1). }
    match goal with e : normal_sort_eqb _ sSProp _ = true |- _ =>
      apply normal_sort_eqb_spec in e; destruct S; cbn in e; try contradiction end.
Qed.

(** The forms a type may have. *)
Definition type_shape (n : normal_form) : bool :=
  match n with
  | nfSort _ | nfProd _ _ _ _ _ | nfInd _ _ _ | nfIndV _ _ _ _ | nfUp _ _ _ => true
  | _ => neutral_nf n
  end.

Definition type_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => type_shape n = true
  | _ => unit
  end.

Lemma certified_type_shape j (h : certified_derivation Σ j) : type_shape_property j.
Proof.
  induction h; cbn [type_shape_property type_shape] in *; try exact tt; try assumption;
    try reflexivity.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property] in hf. destruct nA; cbn in hf |- *; congruence.
  - destruct nA; reflexivity.
Qed.

(** A form no type has is compared as a type vacuously. *)
Lemma el_upper_not_type n :
  type_shape n = false -> DeepTypeElUpperAt Σ n.
Proof.
  intros hn Γ Δ A B m S S' hm hA hB e.
  pose proof (certified_type_shape _ hA) as hs.
  cbn [type_shape_property] in hs. congruence.
Qed.


(** ** Nodes of a variance block

    Two nodes of a movable variance block with equal forms are compared at
    the join of their instances: the arguments at a declared sort are equal
    as types, hence after the lift to the entry's sort at the join; the
    other arguments are equal as terms (TO_REVIEW note 127). *)

Definition nf_is_el (n : normal_form) : bool :=
  match n with nfEl _ _ | nfElFam _ _ => true | _ => false end.

Definition nf_strip_el (n : normal_form) : normal_form :=
  match n with nfEl _ c | nfElFam _ c => c | _ => n end.

Lemma nf_strip_el_id n : nf_is_el n = false -> nf_strip_el n = n.
Proof. destruct n; cbn; intro h; try reflexivity; discriminate h. Qed.

Definition no_el_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ => nf_is_el n = false
  | _ => unit
  end.

Lemma certified_no_el j (h : certified_derivation Σ j) : no_el_property j.
Proof.
  induction h; cbn [no_el_property nf_is_el] in *; try exact tt; try assumption;
    try reflexivity.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property] in hf. destruct n; cbn in hf |- *; congruence.
  - destruct nA; reflexivity.
Qed.

Fixpoint argsV_sound (a : normal_form) : Type :=
  match a with
  | nfCons h r =>
      (DeepNormalContextComparisonAt Σ (nf_strip_el h) ×
       DeepTypeElUpperAt Σ (nf_strip_el h)) × argsV_sound r
  | _ => unit
  end.

Definition lam_body_sound (n : normal_form) : Type :=
  match n with
  | nfLambda _ _ _ _ _ b =>
      DeepNormalContextComparisonAt Σ b × DeepTypeElUpperAt Σ b
  | _ => unit
  end.

Fixpoint args_el_sound (n : normal_form) : Type :=
  match n with
  | nfCons h r => (DeepTypeElUpperAt Σ h × lam_body_sound h) × args_el_sound r
  | _ => unit
  end.

Lemma el_arg_sound u ty h :
  nf_is_el h = false ->
  DeepNormalContextComparisonAt Σ h -> DeepTypeElUpperAt Σ h -> lam_body_sound h ->
  DeepNormalContextComparisonAt Σ (nf_strip_el (el_arg u ty h)) ×
  DeepTypeElUpperAt Σ (nf_strip_el (el_arg u ty h)).
Proof.
  intros hne hN hE hL.
  assert (hid : DeepNormalContextComparisonAt Σ (nf_strip_el h) ×
                DeepTypeElUpperAt Σ (nf_strip_el h)).
  { rewrite (nf_strip_el_id _ hne). split; assumption. }
  destruct ty; cbn [el_arg]; try exact hid.
  - cbn [nf_strip_el]. split; assumption.
  - destruct ty1; try exact hid. destruct ty2; try exact hid.
    destruct h; try exact hid. cbn [nf_strip_el]. exact hL.
Qed.

Definition argsV_of_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ _ _ n =>
      forall u tel, args_comparison_sound Σ n -> args_el_sound n ->
        argsV_sound (el_args u tel n)
  | _ => unit
  end.

Lemma certified_argsV j (h : certified_derivation Σ j) : argsV_of_property j.
Proof.
  induction h; cbn [argsV_of_property] in *; try exact tt; try assumption.
  - intros u tel _ _. destruct tel; exact tt.
  - intros u tel [hN hr] [[hE hL] hr'].
    pose proof (certified_no_el _ h2) as hne. cbn [no_el_property] in hne.
    destruct tel as [|d tel]; cbn [el_args argsV_sound].
    + rewrite (nf_strip_el_id _ hne). split; [split; assumption|].
      exact (IHh3 u [] hr hr').
    + split; [|exact (IHh3 u tel hr hr')].
      apply el_arg_sound; assumption.
Qed.

Lemma masked_instance_eqb_cmp v u u' :
  #|v| = #|u| ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true ->
  cmp_universe_instance_variance (eq_universe Σ) v u u'.
Proof.
  unfold cmp_universe_instance_variance.
  induction u as [|l u ih] in v, u' |- *; destruct v as [|x v], u' as [|l' u'];
    cbn [masked_instance length]; intros hl e; try discriminate hl.
  - constructor.
  - cbn in e. discriminate e.
  - destruct x; cbn in e; discriminate e.
  - assert (hr : normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true).
    { destruct x; cbn [normal_form_eqb] in e; apply andb_true_iff in e as [_ e]; exact e. }
    constructor; [|apply ih; [lia|exact hr]].
    destruct x; cbn; [exact I| |]; cbn [normal_form_eqb] in e;
      apply andb_true_iff in e as [e _]; now apply normal_universe_eqb_spec.
Qed.

Definition indV_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf Γ T n S0 =>
      forall i s m a, n = nfIndV i s m a ->
      ∑ u args mdecl idecl v nargs sl,
        declared_inductive Σ i mdecl idecl ×
        (ind_var i mdecl idecl = Some v) ×
        (m = masked_instance v u) ×
        (a = el_args u (ind_declared_telescope mdecl idecl) nargs) ×
        deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ×
        typing Σ Γ (tInd i u args) (tSort sl) ×
        eq_sort Σ sl (subst_instance_sort u idecl.(ind_sort)) ×
        wf_sort Σ S0 ×
        leq_sort Σ sl S0 ×
        eq_sort Σ S0 s ×
        convSpec0 typing Σ Γ T (tUp sl S0 (tInd i u args)) (tSort S0)
  | _ => unit
  end.

Lemma certified_indV_inv j (h : certified_derivation Σ j) : indV_inv_property j.
Proof.
  induction h; cbn [indV_inv_property] in *; try exact tt;
    intros iX sX mX aX eX; try discriminate eX.
  - (* the node *)
    injection eX as <- <- <- <-.
    pose proof (typing_wf_sort wfΣ t) as wS.
    assert (eS : eq_sort Σ S (subst_instance_sort u (ind_sort idecl)))
      by now apply normal_sort_eqb_spec.
    exists u, args, mdecl, idecl, v, nargs, S.
    split; [exact d|].
    repeat split; try assumption; try reflexivity.
    apply conv_Sym. exact (conv_up_refl typing Σ Γ _ S S t wS ltac:(reflexivity)).
  - (* a neutral type *)
    exfalso. subst nA.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property neutral_nf] in hf. discriminate hf.
  - (* a stuck lift *)
    destruct (nf_up_indV_inv _ _ _ _ _ _ _ eX) as [s1 [-> <-]].
    destruct (IHh iX s1 mX aX eq_refl)
      as (u & args & mdecl & idecl & v & nargs & sl & hd & hv & em & ea & hargs & tI
          & esl & ws & lsl & es & c).
    pose proof (typing_wf_sort wfΣ t) as wS.
    pose proof (typing_wf_sort wfΣ tI) as wsl.
    assert (eS : eq_sort Σ S s') by now apply normal_sort_eqb_spec.
    assert (lsl' : leq_sort Σ sl s') by (transitivity s; assumption).
    assert (lslS : leq_sort Σ sl S).
    { transitivity s'; [exact lsl'|]. apply eq_leq_sort. symmetry. exact eS. }
    exists u, args, mdecl, idecl, v, nargs, sl.
    split; [exact hd|].
    repeat split; try assumption.
    pose proof (typing_closed_context t) as hcl.
    eapply conv_retype_sort_eqb; [exact (typing_wf_local t)|exact wS|exact w|eassumption|].
    eapply conv_Trans; [exact hcl| |].
    { exact (conv_Up typing Σ Γ _ _ s s' s s' ws w ws w ltac:(reflexivity)
        ltac:(reflexivity) l l c). }
    eapply conv_Trans; [exact hcl| |].
    { exact (conv_up_up typing Σ Γ _ sl s s' tI ws w lsl l). }
    exact (conv_Up typing Σ Γ _ _ sl s' sl S wsl w wsl wS ltac:(reflexivity)
      ltac:(symmetry; exact eS) lsl' lslS (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma conv_ctx_inst_of_pairs_plain Γ args args' Ξ :
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (fun a b => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a b T) args args' ->
  conv_ctx_inst (fun Γ t u T => convSpec0 typing Σ Γ t u T) Γ args args' Ξ.
Proof.
  intro h. induction h in args' |- *; intro hp.
  - depelim hp. constructor.
  - depelim hp. constructor; [apply c; assumption|apply IHh; assumption].
  - constructor. apply IHh; assumption.
Qed.

Lemma certified_red_from_prod Γ na a b X Y Z :
  whred Σ Γ (tProd na a b X Y) Z -> Z = tProd na a b X Y.
Proof.
  intro h. depelim h; [reflexivity|].
  exfalso. pose proof (certified_step_not_value_former _ _ _ h1) as hs.
  discriminate hs.
Qed.

(** A normal form at a product whose sort is not [SProp] is a lambda form:
    the term reduces to a weak head normal function, eta expanded. *)
Lemma deep_normal_at_prod_inv Γ g n na a b X Y nA sA :
  deep_normal Σ Γ g n (tProd na a b X Y) nA sA ->
  Sort.is_sprop sA = false ->
  ∑ f1 r nD nC nb,
    (n = nfLambda r a b nD nC nb) ×
    convSpec0 typing Σ Γ g f1 (tProd na a b X Y) ×
    deep_normal Σ (Γ ,, vass na a X)
      (tApp na a b (lift0 1 X) (lift 1 1 Y) (lift0 1 f1) (tRel 0)) nb Y nC b ×
    typing Σ Γ g (tProd na a b X Y).
Proof.
  intros h hs. unfold deep_normal in h. depelim h.
  2:{ discriminate hs. }
  pose proof h1 as hr. depelim hr.
  match goal with H : certified_derivation _ (nj_red _ (tProd _ _ _ _ _) _) |- _ =>
    apply certified_red_from_prod in H; subst end.
  depelim h2.
  depelim h3; try contradiction.
  all: try (exfalso; match goal with H : _ = prim_type _ _ |- _ => prim_type_absurd H
    | H : prim_type _ _ = _ |- _ => prim_type_absurd H end).
  do 5 eexists. repeat split; try reflexivity; eassumption.
Qed.

Lemma deep_args_tel_cons_inv Γ args na ty sd s w (tel0 : context) n :
  deep_args Σ Γ args (subst_telescope s 0 (subst_instance w
    ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := sd |} :: tel0))) n ->
  ∑ a rest nh nr nA,
    (args = a :: rest) × (n = nfCons nh nr) ×
    deep_normal Σ Γ a nh (subst0 s (subst_instance w ty)) nA (subst_instance_sort w sd) ×
    deep_args Σ Γ rest (subst_telescope (a :: s) 0 (subst_instance w tel0)) nr.
Proof.
  rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
  unfold deep_args. intro h. depelim h.
  match goal with H : certified_derivation _ (nj_args _ _ (subst_telescope [_] 0 _) _) |- _ =>
    rewrite -(subst_app_telescope [_] s 0) in H end.
  do 5 eexists. repeat split; try reflexivity; eassumption.
Qed.

Lemma closed_el_arg u ty a :
  closedn 0 ty -> (forall l, ty <> tSort l) -> el_arg u ty a = a.
Proof.
  intros hcl hns. destruct ty; try reflexivity.
  - exfalso. eapply hns. reflexivity.
  - destruct ty1; try reflexivity. cbn in hcl. discriminate hcl.
Qed.

Section Walk.
Context (u u' uJ : Instance.t).
Context (hleq : forall l : sort,
  leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l)).
Context (hleq' : forall l : sort,
  leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l)).

(** The two argument lists walked so far ([s], [s']) and their raised forms
    ([sJ], [sJ']), along the declared types of their entries ([pre]): the
    two arguments of a sort entry are types whose lifts are convertible. *)
Inductive walk_inv (Γ Δ : context) :
    list term -> list term -> list term -> list term -> list term -> Type :=
| walk_inv_nil : walk_inv Γ Δ [] [] [] [] []
| walk_inv_cons ty x x' y y' pre s s' sJ sJ' :
    walk_inv Γ Δ pre s s' sJ sJ' ->
    (forall l, ty = tSort l ->
       typing Σ Γ x (tSort (subst_instance_sort u l)) ×
       typing Σ Δ x' (tSort (subst_instance_sort u' l)) ×
       wf_sort Σ (subst_instance_sort uJ l) ×
       (y = tUp (subst_instance_sort u l) (subst_instance_sort uJ l) x) ×
       (y' = tUp (subst_instance_sort u' l) (subst_instance_sort uJ l) x') ×
       convSpec0 typing Σ Γ y y' (tSort (subst_instance_sort uJ l))) ->
    walk_inv Γ Δ (ty :: pre) (x :: s) (x' :: s') (y :: sJ) (y' :: sJ').

Lemma walk_inv_nth Γ Δ pre s s' sJ sJ' j lA :
  walk_inv Γ Δ pre s s' sJ sJ' -> nth_error pre j = Some (tSort lA) ->
  ∑ x x', (nth_error s j = Some x) × (nth_error s' j = Some x') ×
    (nth_error sJ j = Some (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)) ×
    (nth_error sJ' j = Some (tUp (subst_instance_sort u' lA) (subst_instance_sort uJ lA) x')) ×
    typing Σ Γ x (tSort (subst_instance_sort u lA)) ×
    typing Σ Δ x' (tSort (subst_instance_sort u' lA)) ×
    wf_sort Σ (subst_instance_sort uJ lA) ×
    convSpec0 typing Σ Γ
      (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)
      (tUp (subst_instance_sort u' lA) (subst_instance_sort uJ lA) x')
      (tSort (subst_instance_sort uJ lA)).
Proof.
  intro h. induction h in j |- *; destruct j; cbn; try discriminate.
  - intro e. injection e as ->.
    destruct (p _ eq_refl) as (tx & tx' & w & -> & -> & c).
    exists x, x'.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (tx, (tx', (w, c))))))).
  - apply IHh.
Qed.

Lemma indV_args_walk (tel : context) :
  forall pre s s' sJ sJ' Γ Δ args args' n m,
    normal_ctx_bridge Σ Γ Δ ->
    movable_tel pre tel = true ->
    All (fun d => forall l, arity_concl (decl_type d) = Some l ->
           wf_sort Σ (subst_instance_sort uJ l)) tel ->
    walk_inv Γ Δ pre s s' sJ sJ' ->
    deep_args Σ Γ args (subst_telescope s 0 (subst_instance u tel)) n ->
    deep_args Σ Δ args' (subst_telescope s' 0 (subst_instance u' tel)) m ->
    normal_form_eqb Σ (el_args u tel n) (el_args u' tel m) = true ->
    argsV_sound (el_args u tel n) ->
    All2 (fun x y => forall T, typing Σ Γ x T -> convSpec0 typing Σ Γ x y T)
      (raise_args_from u uJ sJ tel args) (raise_args_from u' uJ sJ' tel args').
Proof.
  induction tel as [|d tel0 ih];
    intros pre s s' sJ sJ' Γ Δ args args' n m hbr hm hwf hinv ha hb e hV.
  - cbn in ha, hb. unfold deep_args in ha, hb. depelim ha. depelim hb. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd; [discriminate|].
    apply andb_true_iff in hd as [hd hso].
    depelim hwf. cbn in w.
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ ha)
      as (a & rest & nh & nr & nA & -> & -> & ha2 & ha3).
    destruct (deep_args_tel_cons_inv _ _ _ _ _ _ _ _ _ hb)
      as (a' & rest' & mh & mr & mA & -> & -> & hb2 & hb3).
    cbn [el_args raise_args_from decl_type] in *.
    cbn [normal_form_eqb] in e. apply andb_true_iff in e as [eh er].
    cbn [argsV_sound] in hV. destruct hV as [[hN hE] hVr].
    pose proof (certified_no_el _ ha2) as hne. cbn [no_el_property] in hne.
    pose proof (normal_derivation_typing Σ _ ha2) as tya. cbn [normalization_typing] in tya.
    pose proof (normal_derivation_typing Σ _ hb2) as tyb. cbn [normalization_typing] in tyb.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l ->]|[j [lA [-> hj]]]]|[na' [lA [l [j [-> hj]]]]]]|[[hcl hcu] [hra hns]]].
    + (* a sort *)
      specialize (w l eq_refl).
      cbn [el_arg nf_strip_el raise_arg] in *.
      cbn [normal_form_eqb] in eh.
      change (deep_normal Σ Γ a nh (tSort (subst_instance_sort u l)) nA
        (subst_instance_sort u sd)) in ha2.
      change (deep_normal Σ Δ a' mh (tSort (subst_instance_sort u' l)) mA
        (subst_instance_sort u' sd)) in hb2.
      change (typing Σ Γ a (tSort (subst_instance_sort u l))) in tya.
      change (typing Σ Δ a' (tSort (subst_instance_sort u' l))) in tyb.
      pose proof (sort_typed_normal_is_type ha2) as hta.
      pose proof (sort_typed_normal_is_type hb2) as htb.
      destruct (hE Γ Δ _ _ _ _ _ hbr hta htb eh) as [_ hU].
      specialize (hU _ w (hleq _) (hleq' _)).
      constructor.
      * intros T hT.
        pose proof (conv_typing wfΣ _ _ _ _ hU).1 as ht'.
        exact (conversion_along_conv_path Γ _ _ _ _
          (typing_unique_path wfΣ Γ _ _ _ ht' hT) hU).
      * eapply (ih (tSort l :: pre) (a :: s) (a' :: s')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. injection e0 as <-.
        exact (tya, (tyb, (w, (eq_refl, (eq_refl, hU))))).
    + (* an earlier variable *)
      cbn [el_arg raise_arg] in *. rewrite (nf_strip_el_id _ hne) in hN.
      constructor.
      * intros T hT. exact (hN Γ Δ _ _ _ _ _ _ _ _ _ T hbr ha2 hb2 eh hT).
      * eapply (ih (tRel j :: pre) (a :: s) (a' :: s')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. discriminate e0.
    + (* an arity over an earlier sort entry *)
      destruct (walk_inv_nth _ _ _ _ _ _ _ _ _ hinv hj)
        as (x & x' & hx & hx' & hy & hy' & tx & tx' & wA & cX).
      specialize (w l eq_refl).
      change (deep_normal Σ Γ a nh (tProd na' (subst_instance_sort u lA)
        (subst_instance_sort u (Sort.super l)) (subst0 s (tRel j))
        (tSort (subst_instance_sort u l))) nA (subst_instance_sort u sd)) in ha2.
      rewrite (subst0_rel_nth _ _ _ hx) subst_instance_sort_super in ha2.
      change (deep_normal Σ Δ a' mh (tProd na' (subst_instance_sort u' lA)
        (subst_instance_sort u' (Sort.super l)) (subst0 s' (tRel j))
        (tSort (subst_instance_sort u' l))) mA (subst_instance_sort u' sd)) in hb2.
      rewrite (subst0_rel_nth _ _ _ hx') subst_instance_sort_super in hb2.
      assert (hsd : forall w0, Sort.is_sprop (subst_instance_sort w0 sd) = false).
      { intro w0. cbn in hso. destruct sd; cbn in hso |- *; first [reflexivity|discriminate]. }
      destruct (deep_normal_at_prod_inv _ _ _ _ _ _ _ _ _ _ ha2 (hsd u))
        as (f1 & r & nD & nC & nb & -> & cg & hbody & hg).
      destruct (deep_normal_at_prod_inv _ _ _ _ _ _ _ _ _ _ hb2 (hsd u'))
        as (f1' & r' & mD & mC & mb & -> & cg' & hbody' & hg').
      cbn [el_arg nf_strip_el raise_arg] in *. cbn [normal_form_eqb] in eh.
      pose proof (sort_typed_normal_is_type hbody) as htL.
      pose proof (sort_typed_normal_is_type hbody') as htR.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ htL)) as wfL.
      pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ htR)) as wfR.
      pose proof (typing_wf_local tx) as wfΓ.
      pose proof (normal_ctx_bridge_typing wfΣ hbr tx') as tx'Γ.
      assert (ch : Chain Σ Γ x x').
      { refine (chain_raise tx wA (hleq lA) _).
        refine (chain_cons _ (chain_sym (chain_raise tx'Γ wA (hleq' lA) (chain_nil _ _ _)))).
        exists (subst_instance_sort uJ lA). exact cX. }
      pose proof (normal_ctx_bridge_vass_chain wfΣ hbr wfL wfR ch) as hbr1.
      destruct (hE _ _ _ _ _ _ _ hbr1 htL htR eh) as [_ hU].
      specialize (hU _ w (hleq _) (hleq' _)).
      constructor.
      * intros T hT.
        rewrite (nth_error_nth _ _ _ hy) (nth_error_nth _ _ _ hy')
          ?subst_instance_sort_super in hT |- *.
        exact (arity_raise_conv_red wfΣ Γ na' _ _ _ _ _ _ x x' a a' f1 f1' T
          wfΓ wA (hleq lA) (hleq' lA) cX w (hleq l) (hleq' l)
          hg (normal_ctx_bridge_typing wfΣ hbr hg')
          cg (normal_ctx_bridge_conv wfΣ hbr cg') hU hT).
      * eapply (ih (tProd na' lA (Sort.super l) (tRel j) (tSort l) :: pre)
          (a :: s) (a' :: s')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. discriminate e0.
    + (* a type with no variable and no universe variable *)
      rewrite !hra. rewrite !(closed_el_arg _ _ _ hcl hns) in eh, hN.
      rewrite (nf_strip_el_id _ hne) in hN.
      constructor.
      * intros T hT. exact (hN Γ Δ _ _ _ _ _ _ _ _ _ T hbr ha2 hb2 eh hT).
      * eapply (ih (ty :: pre) (a :: s) (a' :: s')); try eassumption.
        constructor; [exact hinv|]. intros l0 e0. destruct (hns _ e0).
Qed.

End Walk.

Lemma sort_inst_common_lower (l : sort) u u' :
  ∑ c, leq_sort Σ c (subst_instance_sort u l) × leq_sort Σ c (subst_instance_sort u' l).
Proof.
  destruct l as [| |l].
  - eexists. split; reflexivity.
  - eexists. split; reflexivity.
  - exists Sort.type0. split; cbn; intros w hw; cbn; apply val_zero_exprs.
Qed.

Lemma ind_var_some i mdecl idecl v :
  ind_var i mdecl idecl = Some v ->
  ind_movable i mdecl idecl = true /\ mdecl.(ind_variance) = Some v.
Proof.
  unfold ind_var. destruct (ind_movable i mdecl idecl); [|discriminate].
  intro h. split; [reflexivity|exact h].
Qed.

Lemma ind_typing_consistent Γ i u args T mdecl idecl :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ (tInd i u args) T ->
  consistent_instance_ext Σ mdecl.(ind_universes) u.
Proof.
  intros hd tI.
  destruct (typing_ind_origin tI i u args eq_refl) as [md' [id' [hd' cu]]].
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'. exact cu.
Qed.

(** Two nodes with equal forms, under a common lift. *)
(** The typing level core of the comparison of two nodes: it mentions no
    normalization derivation, so both soundness proofs use it. *)
Lemma indV_upper_core Γ i u u' args args' mdecl idecl v sl sl' U :
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Γ (tInd i u' args') (tSort sl') ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true ->
  (forall uJ,
    (forall l : sort, leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l)) ->
    (forall l : sort, leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l)) ->
    All (fun d => forall l, arity_concl (decl_type d) = Some l -> wf_sort Σ (subst_instance_sort uJ l))
      (List.rev (ind_params mdecl ,,, ind_indices idecl)) ->
    All2 (fun x y => forall T, typing Σ Γ x T -> convSpec0 typing Σ Γ x y T)
      (raise_args u uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args)
      (raise_args u' uJ (List.rev (ind_params mdecl ,,, ind_indices idecl)) args')) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hd hv tI tI' em hwalk wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  assert (ca : ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u))).
  { destruct (typing_ind_args tI i u args eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  assert (ca' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u'))).
  { destruct (typing_ind_args tI' i u' args' eq_refl) as [md' [id' [hd' [_ hi]]]].
    pose proof hd as hdg. pose proof hd' as hdg'.
    unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
    destruct (declared_inductive_inj hdg hdg') as [? ?]. subst md' id'. exact hi. }
  eapply (conv_Ind_irr_upper Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - exact (hwalk uJ hleq hleq' hwf).
Qed.

(** The typing level core of reading a node under a lift. *)
Lemma indV_side_core Γ A i u args mdecl idecl sl S0 :
  declared_inductive Σ i mdecl idecl ->
  typing Σ Γ A (tSort S0) ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  eq_sort Σ sl (subst_instance_sort u idecl.(ind_sort)) ->
  wf_sort Σ S0 ->
  leq_sort Σ sl S0 ->
  convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0) ->
  forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
    convSpec0 typing Σ Γ (tUp S0 U A)
      (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U).
Proof.
  intros hd tA tI esl wS lsl cAI U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_upper Γ Δ i u u' args args' mdecl idecl v nargs nargs' sl sl' U :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ i mdecl idecl ->
  ind_var i mdecl idecl = Some v ->
  typing Σ Γ (tInd i u args) (tSort sl) ->
  typing Σ Δ (tInd i u' args') (tSort sl') ->
  deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ->
  deep_args Σ Δ args' (List.rev (ind_telescope mdecl idecl u')) nargs' ->
  normal_form_eqb Σ (masked_instance v u) (masked_instance v u') = true ->
  normal_form_eqb Σ (el_args u (ind_declared_telescope mdecl idecl) nargs)
    (el_args u' (ind_declared_telescope mdecl idecl) nargs') = true ->
  argsV_sound (el_args u (ind_declared_telescope mdecl idecl) nargs) ->
  wf_sort Σ U ->
  leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) U ->
  leq_sort Σ (subst_instance_sort u' idecl.(ind_sort)) U ->
  convSpec0 typing Σ Γ (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args))
    (tUp (subst_instance_sort u' idecl.(ind_sort)) U (tInd i u' args')) (tSort U).
Proof.
  intros hbr hd hv tI tI' ha ha' em ea hV wU lU lU'.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  pose proof (typing_wf_local tI) as wfΓ.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI') as hu'.
  pose proof (declared_variance_length i u v mdecl idecl hd hvar hu) as hlv.
  pose proof (masked_instance_eqb_cmp v u u' hlv em) as hc.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  set (uJ := join_instance u u').
  assert (huJ : consistent_instance_ext Σ (ind_universes mdecl) uJ)
    by (apply consistent_instance_ext_join; assumption).
  assert (hleq : forall l : sort,
    leq_sort Σ (subst_instance_sort u l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_l; exact hlen).
  assert (hleq' : forall l : sort,
    leq_sort Σ (subst_instance_sort u' l) (subst_instance_sort uJ l))
    by (intro l; apply leq_sort_join_r; exact hlen).
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  pose proof (normal_derivation_typing Σ _ ha) as ca.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hbr (normal_derivation_typing Σ _ ha')) as ca'.
  eapply (conv_Ind_irr_upper Γ i u u' args args' mdecl idecl v U); try eassumption.
  eapply conv_ctx_inst_of_pairs_plain.
  - exact (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hmov hleq huJ ca).
  - unfold ind_telescope in ha, ha'. rewrite PCUICUnivSubst.rev_subst_instance in ha.
    rewrite PCUICUnivSubst.rev_subst_instance in ha'.
    rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
    rewrite -(subst_telescope_empty 0 (subst_instance u' _)) in ha'.
    exact (indV_args_walk u u' uJ hleq hleq' _ [] [] [] [] [] Γ Δ args args' nargs nargs'
      hbr (ind_movable_tel _ _ _ hmov) hwf (walk_inv_nil u u' uJ Γ Δ) ha ha' ea hV).
Qed.

(** One node form, read under any lift. *)
Lemma deep_type_indV_side Γ A i s m a S0 :
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  ∑ u args mdecl idecl v nargs sl,
    declared_inductive Σ i mdecl idecl ×
    (ind_var i mdecl idecl = Some v) ×
    (m = masked_instance v u) ×
    (a = el_args u (ind_declared_telescope mdecl idecl) nargs) ×
    deep_args Σ Γ args (List.rev (ind_telescope mdecl idecl u)) nargs ×
    typing Σ Γ (tInd i u args) (tSort sl) ×
    eq_sort Σ S0 s ×
    wf_sort Σ S0 ×
    leq_sort Σ (subst_instance_sort u idecl.(ind_sort)) S0 ×
    (forall U, wf_sort Σ U -> leq_sort Σ S0 U ->
      convSpec0 typing Σ Γ (tUp S0 U A)
        (tUp (subst_instance_sort u idecl.(ind_sort)) U (tInd i u args)) (tSort U)).
Proof.
  intro hA.
  destruct (deep_type_reduction_certificate Σ Γ A _ S0 hA) as [A' [hRed hw]].
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [tA cA].
  destruct (certified_indV_inv _ hw i s m a eq_refl)
    as (u & args & mdecl & idecl & v & nargs & sl & hd & hv & em & ea & hargs & tI
        & esl & wS & lsl & es & c).
  exists u, args, mdecl, idecl, v, nargs, sl.
  split; [exact hd|]. split; [exact hv|]. split; [exact em|]. split; [exact ea|].
  split; [exact hargs|]. split; [exact tI|]. split; [exact es|]. split; [exact wS|].
  assert (lI : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) S0).
  { transitivity sl; [apply eq_leq_sort; symmetry; exact esl|exact lsl]. }
  split; [exact lI|].
  intros U wU lU.
  pose proof (typing_closed_context tA) as hcl.
  pose proof (typing_wf_sort wfΣ tI) as wsl.
  pose proof (ind_typing_consistent _ _ _ _ _ _ _ hd tI) as hu.
  pose proof (conv_boundary_ind_telescope (typing_wf_local tI) hd hu).2 as wI.
  assert (cAI : convSpec0 typing Σ Γ A (tUp sl S0 (tInd i u args)) (tSort S0))
    by (eapply conv_Trans; [exact hcl|exact cA|exact c]).
  assert (lslU : leq_sort Σ sl U) by (transitivity S0; assumption).
  assert (lIU : leq_sort Σ (subst_instance_sort u (ind_sort idecl)) U)
    by (transitivity S0; assumption).
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_Up typing Σ Γ _ _ S0 U S0 U wS wU wS wU ltac:(reflexivity)
      ltac:(reflexivity) lU lU cAI). }
  eapply conv_Trans; [exact hcl| |].
  { exact (conv_up_up typing Σ Γ _ sl S0 U tI wS wU lsl lU). }
  exact (conv_Up typing Σ Γ _ _ sl U _ U wsl wU wI wU esl ltac:(reflexivity)
    lslU lIU (conv_Refl typing Σ Γ _ _ tI)).
Qed.

Lemma indV_two_sides Γ Δ A B i s s' m m' a a' S0 S1 U :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfIndV i s m a) S0 ->
  deep_type Σ Δ B (nfIndV i s' m' a') S1 ->
  normal_form_eqb Σ m m' = true ->
  normal_form_eqb Σ a a' = true ->
  argsV_sound a ->
  (∑ c, leq_sort Σ c S0 × leq_sort Σ c S1) ×
  (wf_sort Σ U -> leq_sort Σ S0 U -> leq_sort Σ S1 U ->
   convSpec0 typing Σ Γ (tUp S0 U A) (tUp S1 U B) (tSort U)).
Proof.
  intros hbr hA hB em ea hV.
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
    as (u & args & md & id & v & nargs & sl & hd & hv & -> & -> & hargs & tI
        & es & wS & lI & cU).
  destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
    as (u' & args' & md' & id' & v' & nargs' & sl' & hd' & hv' & -> & -> & hargs' & tI'
        & es' & wS' & lI' & cU').
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid]. subst md' id'.
  assert (v' = v) as -> by congruence.
  split.
  - destruct (sort_inst_common_lower (ind_sort id) u u') as [c [l1 l2]].
    exists c. split; [transitivity (subst_instance_sort u (ind_sort id))|
      transitivity (subst_instance_sort u' (ind_sort id))]; assumption.
  - intros wU lU lU'.
    pose proof (typing_closed_context tI) as hcl.
    eapply conv_Trans; [exact hcl|exact (cU U wU lU)|].
    eapply conv_Trans; [exact hcl|
      |apply conv_Sym; exact (normal_ctx_bridge_conv wfΣ hbr (cU' U wU lU'))].
    eapply (indV_upper Γ Δ); try eassumption.
    + transitivity S0; assumption.
    + transitivity S1; assumption.
Qed.

Definition up_core_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      forall i s m a, nf_strip_up n = nfIndV i s m a -> n = nfIndV i s m a
  | _ => unit
  end.

(** No type form is a stuck lift over a node of a variance block: the lift
    is absorbed by the node form. *)
Lemma certified_up_core j (h : certified_derivation Σ j) : up_core_property j.
Proof.
  induction h; cbn [up_core_property] in *; try exact tt; try assumption;
    intros iX sX mX aX eX; try (cbn in eX; discriminate eX); try exact eX.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    cbn [neutral_nf_property] in hf. destruct nA; cbn in hf, eX |- *; congruence.
  - destruct nA; cbn in eX |- *; try discriminate eX; try exact eX.
    pose proof (IHh _ _ _ _ eX) as hh. discriminate hh.
Qed.

Theorem deep_type_indV_both i s m a :
  argsV_sound a -> DeepTypeBothAt Σ (nfIndV i s m a).
Proof.
  intro hV. split.
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct m'; cbn [normal_form_eqb] in e; try discriminate e.
    apply andb_true_iff in e as [e ea]. apply andb_true_iff in e as [e em].
    apply andb_true_iff in e as [ei es].
    apply eqb_eq in ei. subst.
    pose proof (deep_type_has_type Σ _ _ _ _ hA) as tA.
    pose proof (normal_ctx_bridge_typing wfΣ hbr (deep_type_has_type Σ _ _ _ _ hB)) as tB.
    pose proof (typing_wf_sort wfΣ tA) as wS.
    assert (eS : eq_sort Σ S1 S0).
    { destruct (deep_type_indV_side _ _ _ _ _ _ _ hA)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e0 & _).
      destruct (deep_type_indV_side _ _ _ _ _ _ _ hB)
        as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & e1 & _).
      apply normal_sort_eqb_spec in es.
      etransitivity; [exact e1|]. etransitivity; [symmetry; exact es|].
      symmetry. exact e0. }
    destruct (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV) as [_ c].
    specialize (c wS ltac:(reflexivity) ltac:(apply eq_leq_sort; exact eS)).
    pose proof (typing_closed_context tA) as hcl.
    eapply conv_Trans; [exact hcl|
      apply conv_Sym; exact (conv_up_refl typing Σ Γ A S0 S0 tA wS ltac:(reflexivity))|].
    eapply conv_Trans; [exact hcl|exact c|].
    exact (conv_up_refl typing Σ Γ B S1 S0 tB wS eS).
  - intros Γ Δ A B m' S0 S1 hbr hA hB e.
    destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ e) as (s2 & m2 & a2 & est & em & ea).
    pose proof (certified_up_core _ hB _ _ _ _ est) as ->.
    split.
    + exact (indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 S0 hbr hA hB em ea hV).1.
    + intros U wU lU lU'.
      exact ((indV_two_sides Γ Δ A B _ _ _ _ _ _ _ S0 S1 U hbr hA hB em ea hV).2 wU lU lU').
Qed.

(** *** The node as a term *)

Lemma deep_normal_whnf_indV_shape Γ t A nA S0 i s m a :
  deep_normal_whnf Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ S1 U,
    raises Σ Γ (tSort S1) A ×
    deep_normal_whnf Σ Γ t (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0.
  pose proof h as hw.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try ctor_mask_absurd.
  all: try neutral_intro_absurd.
  all: try ctor_mask_absurd.
  all: do 2 eexists; split; [eassumption|exact hw].
Qed.

Lemma deep_normal_indV_reduction_certificate Γ t A nA S0 i s m a :
  deep_normal Σ Γ t (nfIndV i s m a) A nA S0 ->
  ∑ t' A' S1 U,
    deep_red_type Σ Γ A A' S0 ×
    deep_red_term Σ Γ t t' A' S0 ×
    whnf Σ Γ t' ×
    raises Σ Γ (tSort S1) A' ×
    deep_normal_whnf Σ Γ t' (nfIndV i s m a) (tSort S1) (nfSort S1) U.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  assert (hwt : whnf Σ Γ t').
  { clear -h2. unfold deep_red_term in h2. depelim h2. assumption. }
  destruct (deep_normal_whnf_indV_shape Γ t' A' nA S0 i s m a h3)
    as [S1 [U [hr hw]]].
  exists t', A', S1, U.
  repeat split; assumption.
Qed.

Theorem deep_normal_indV_context_comparison i s m a :
  argsV_sound a -> DeepNormalContextComparisonAt Σ (nfIndV i s m a).
Proof.
  intros hV Γ Δ t w A B m' nA mA s0 s0' T hm ht hw e hT.
  pose proof (deep_type_indV_both i s m a hV).1 as hUp.
  destruct m'; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_indV_reduction_certificate Γ t A nA s0 _ _ _ _ ht)
    as [t' [TL [S0 [U [hrA [hrT [hwt [hrS hW]]]]]]]].
  destruct (deep_normal_indV_reduction_certificate Δ w B mA s0' _ _ _ _ hw)
    as [w' [TR [S1 [U' [hrB [hrW [hww [hrS' hW']]]]]]]].
  pose proof (deep_type_whnf_to_type Σ Γ _ _ S0 hwt (sort_typed_whnf_is_type hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ _ _ S1 hww (sort_typed_whnf_is_type hW')) as hB.
  pose proof (hUp Γ Δ _ _ _ S0 S1 hm hA hB e) as cUp.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w _ _ TL TR T s0 s0'
    hm hrT hrW (raises_conv hrS cUp) hT).
Qed.



(** *** The comparison theorem, with the type reading of sort typed terms *)

Lemma both_el n : DeepTypeBothAt Σ n -> DeepTypeElUpperAt Σ n.
Proof. exact snd. Qed.

Definition indV_args_sound (n : normal_form) : Type :=
  match n with
  | nfIndV _ _ _ a => argsV_sound a
  | _ => unit
  end.

Definition normal_comparison_full_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt Σ n × indV_args_sound n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt Σ n × (DeepTypeElUpperAt Σ n × lam_body_sound n)
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt Σ n
  | nj_args _ _ _ n => args_comparison_sound Σ n × args_el_sound n
  | nj_prims _ _ _ _ _ n => args_comparison_sound Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound Σ n
  | nj_context _ _ n => context_comparison_sound Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound Σ n
  | _ => unit
  end.

Ltac argsV_from_args :=
  match goal with
  | H : certified_derivation _ (nj_args _ _ _ ?n) |- argsV_sound (el_args _ _ ?n) =>
      let hh := fresh "hh" in
      pose proof (certified_argsV _ H) as hh; cbn [argsV_of_property] in hh;
      apply hh; assumption
  end.

(** A constructor of a cumulative block (TO_REVIEW note 132).  Its form holds
    the tagged masked instance, the form of its node type compared up to
    lifts, and the forms of its fields. *)
Lemma args_comparison_sound_skipn k n :
  args_comparison_sound Σ n -> args_comparison_sound Σ (nf_skipn k n).
Proof.
  induction k in n |- *; cbn [nf_skipn]; [exact id|].
  destruct n; try exact id.
  cbn [args_comparison_sound]. intros [_ h]. exact (IHk _ h).
Qed.

Lemma deep_args_skipn Γ k : forall args Ξ n,
  deep_args Σ Γ args Ξ n ->
  ∑ Ξ', deep_args Σ Γ (skipn k args) Ξ' (nf_skipn k n).
Proof.
  induction k; intros args Ξ n h.
  - exists Ξ. exact h.
  - destruct args as [|a rest].
    + pose proof (deep_args_nil_form Σ Γ Ξ n h) as ->. exists Ξ. exact h.
    + destruct (deep_args_cons_inv Σ Γ a rest Ξ n h)
        as [na [nrest [A [nA [sa [Θ [-> [_ [_ hrest]]]]]]]]].
      cbn [nf_skipn skipn]. exact (IHk _ _ _ hrest).
Qed.

Lemma nf_eqb_nil_shape phi y : normal_form_eqb phi nfNil y = true -> y = nfNil.
Proof. destruct y; try discriminate; reflexivity. Qed.

Lemma nf_eqb_cons_nil_shape phi X m :
  normal_form_eqb phi (nfCons nfNil X) m = true ->
  ∑ X', (m = nfCons nfNil X') × (normal_form_eqb phi X X' = true).
Proof.
  destruct m; try discriminate. cbn [normal_form_eqb]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct m1; try discriminate h1. eexists; split; [reflexivity|exact h2].
Qed.

Lemma nf_eqb_el_shape phi s n y :
  normal_form_eqb phi (nfEl s n) y = true ->
  ∑ s' n', (y = nfEl s' n') × (normal_type_el_eqb phi s n s' n' = true).
Proof.
  destruct y; try discriminate. cbn [normal_form_eqb]. intro h.
  do 2 eexists; split; [reflexivity|exact h].
Qed.

Lemma nf_eqb_cons_el_shape phi s n f m :
  normal_form_eqb phi (nfCons (nfEl s n) f) m = true ->
  ∑ s' n' f', (m = nfCons (nfEl s' n') f') ×
    (normal_type_el_eqb phi s n s' n' = true) × (normal_form_eqb phi f f' = true).
Proof.
  destruct m; try discriminate. cbn [normal_form_eqb]. intro h.
  apply andb_true_iff in h as [h1 h2].
  destruct (nf_eqb_el_shape _ _ _ _ h1) as [s' [n' [-> h1']]].
  do 3 eexists; split; [reflexivity|split; assumption].
Qed.

Lemma deep_normal_whnf_constructV_shape Γ t A nA s i k X Y :
  deep_normal_whnf Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT,
    (t = tConstruct i k u args) ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h0.
  destruct (deep_normal_whnf_peel Σ _ _ _ _ _ _ h0 I)
    as (Ar & nAr & sr & hr & h & hu). clear h0 hr.
  unfold deep_normal_whnf in h. dependent destruction h; try discriminate; try nf_up_absurd.
  all: try peel_absurd.
  all: try neutral_intro_absurd.
  all: try (exfalso; match goal with
    | H : nfConstruct _ _ (normal_instance ?u) _ = _ |- _ => destruct u; discriminate H
    | H : _ = nfConstruct _ _ (normal_instance ?u) _ |- _ => destruct u; discriminate H
    end).
  unfold ctor_mask in *.
  match goal with H : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ =>
    injection H; intros; subst end.
  do 9 eexists.
  refine (eq_refl, (_, (_, (eq_refl, (eq_refl, (_, _)))))); eassumption.
Qed.

Lemma deep_normal_constructV_certificate Γ t A nA s i k X Y :
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  ∑ u args mdecl idecl cdecl vr nargs nT sT T,
    deep_red_term Σ Γ t (tConstruct i k u args) T s ×
    typing Σ Γ (tConstruct i k u args) T ×
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    (ind_var i mdecl idecl = Some vr) ×
    (X = masked_instance vr u) ×
    (Y = nfCons (nfEl sT nT) (nf_skipn mdecl.(ind_npars) nargs)) ×
    deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) nargs ×
    deep_type Σ Γ (cstr_node_type i mdecl cdecl u args) nT sT.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate; try nf_up_absurd.
  destruct (deep_normal_whnf_constructV_shape Γ t' A' nA s i k X Y h3)
    as (u & args & md & id & cd & vr & nargs & nT & sT & et & hd & hv & eX & eY & ha & hN).
  subst t'. exists u, args, md, id, cd, vr, nargs, nT, sT, A'.
  exact (h2, (normal_derivation_typing Σ _ h3, (hd, (hv, (eX, (eY, (ha, hN))))))).
Qed.

Lemma constructor_args_npars Γ i k u args md id cd :
  declared_constructor Σ (i, k) md id cd ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  md.(ind_npars) <= #|args|.
Proof.
  intros hd ca.
  pose proof (ctx_inst_length ca) as hl.
  rewrite context_assumptions_rev in hl. unfold cstr_telescope in hl.
  rewrite context_assumptions_app !context_assumptions_subst_instance in hl.
  destruct hd as [[hdm _] _].
  pose proof (onNpars (PCUICWeakeningEnvTyp.on_declared_minductive wfΣ hdm)) as hn.
  lia.
Qed.

Theorem deep_normal_constructV_context_comparison i k X sT nT nf :
  DeepTypeElUpperAt Σ nT ->
  args_comparison_sound Σ nf ->
  DeepNormalContextComparisonAt Σ
    (nfConstruct i k (nfCons nfNil X) (nfCons (nfEl sT nT) nf)).
Proof.
  intros hEl hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (nf_eqb_cons_nil_shape _ _ _ eInst) as [X' [-> eMask]].
  destruct (nf_eqb_cons_el_shape _ _ _ _ _ eArgs) as [sT' [nT' [nf' [-> [eEl eF]]]]].
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ ht)
    as (u & args & md & id & cd & vr & nargs & nT0 & sT0 & TL & hrT & htL & hd & hv
        & eX & eY & ha & hN).
  destruct (deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ hw)
    as (u' & args' & md' & id' & cd' & vr' & nargs' & nT0' & sT0' & TR & hrW & htR & hd' & hv'
        & eX' & eY' & hb & hN').
  injection eY as eY1 eY2 eY3. injection eY' as eY1' eY2' eY3'.
  subst sT0 nT0 nf sT0' nT0' nf' X X'.
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'. clear hdg hdg'.
  assert (vr' = vr) as -> by congruence.
  destruct (ind_var_some _ _ _ _ hv) as [hmov hvar].
  destruct (typing_construct_origin htL i k u args eq_refl) as [md1 [id1 [cd1 [hd1 cu]]]].
  destruct (typing_construct_origin htR i k u' args' eq_refl) as [md2 [id2 [cd2 [hd2 cu']]]].
  pose proof hd as hdg. pose proof hd1 as hdg1. pose proof hd2 as hdg2.
  unshelve eapply declared_constructor_to_gen in hdg, hdg1, hdg2; tea.
  destruct (declared_constructor_inj hdg hdg1) as [eMd [eId eCd]]. subst md1 id1 cd1.
  destruct (declared_constructor_inj hdg hdg2) as [eMd [eId eCd]]. subst md2 id2 cd2.
  clear hdg hdg1 hdg2.
  pose proof (declared_variance_length i u vr md id (proj1 hd) hvar cu) as hlv.
  pose proof (masked_instance_eqb_cmp vr u u' hlv eMask) as hc.
  pose proof (deep_type_el_upper_chain wfΣ nT hEl Γ Δ _ _ nT' sT sT' hm hN hN' eEl) as ch.
  pose proof (normal_derivation_typing Σ _ ha) as ca. cbn in ca.
  pose proof (normal_derivation_typing Σ _ hb) as cb0. cbn in cb0.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ hm cb0) as cb.
  pose proof (typing_wf_local htL) as wfΓ.
  pose proof (type_Construct Σ Γ i k u args md id cd wfΓ hd cu ca) as tL.
  pose proof (type_Construct Σ Γ i k u' args' md id cd wfΓ hd cu' cb) as tR.
  pose proof (type_chain_with_sortings ch (chain_target_sortings_of wfΣ ch) _ tL) as tLR.
  destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ ha) as [Ξ1 ha1].
  destruct (deep_args_skipn Δ md.(ind_npars) _ _ _ hb) as [Ξ2 hb1].
  pose proof (deep_args_sound_pairwise Σ Γ Δ _ _ _ _ _ _ ha1 hb1 eF hat) as hp.
  assert (hp' : All2 (fun a b => forall T, typing Σ Γ a T -> convSpec0 typing Σ Γ a b T)
    (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')).
  { eapply All2_impl; [exact hp|].
    intros a b p T0 h. exact (normal_sound_arg_pair_sound Γ Δ a b T0 hm p h). }
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd ca) as hlen.
  pose proof (constructor_args_npars _ _ _ _ _ _ _ _ hd cb) as hlen'.
  assert (hc0 : convSpec0 typing Σ Γ (tConstruct i k u args) (tConstruct i k u' args')
    (cstr_node_type i md cd u' args')).
  { clear -wfΣ wfΓ hd hvar cu cu' hc tLR tR ca hp' hlen hlen'.
    revert tLR tR. generalize (cstr_node_type i md cd u' args') as N. intros N tLR tR.
    pose proof (firstn_skipn md.(ind_npars) args) as ea.
    pose proof (firstn_skipn md.(ind_npars) args') as ea'.
    assert (hl : #|firstn md.(ind_npars) args| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen|reflexivity]).
    assert (hl' : #|firstn md.(ind_npars) args'| = md.(ind_npars))
      by (rewrite firstn_length_le; [exact hlen'|reflexivity]).
    revert hp' hl hl' ea ea'.
    generalize (firstn md.(ind_npars) args) as pars, (skipn md.(ind_npars) args) as fields,
      (firstn md.(ind_npars) args') as pars', (skipn md.(ind_npars) args') as fields'.
    intros pars fields pars' fields' hp' hl hl' ea ea'. subst args args'.
    eapply conv_Construct_irr;
      [exact wfΓ|exact hd|exact hvar|exact cu|exact cu'|exact hc|exact hl|exact hl'
      |exact tLR|exact tR|].
    eapply conv_ctx_inst_of_pairs_plain; [exact ca|].
    apply All2_app; [|exact hp'].
    apply All2_same. intros x T0 h. exact (conv_Refl typing Σ Γ x T0 h). }
  pose proof (conversion_along_conv_path Γ _ _ _ TL
    (typing_unique_path wfΣ Γ _ _ TL tLR htL) hc0) as hcL.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k u' args') TL TR T s s'
    hm hrT hrW hcL hT).
Qed.

Ltac full_extra :=
  first
  [ exact tt
  | assumption
  | cbn [indV_args_sound args_el_sound]; exact tt
  | cbn [indV_args_sound]; argsV_from_args
  | cbn [args_el_sound]; refine ((_, _), _); assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- indV_args_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- indV_args_sound (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; first [exact tt|assumption]
    end
  | apply el_upper_not_type; reflexivity
  | match goal with
    | |- DeepTypeElUpperAt _ (nfSort ?s) =>
        exact (snd (snd (snd (sound_form_context_sound wfΣ (nfSort s)
          (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl))) eq_refl))
    end
  | apply both_el; eapply deep_type_indV_both; argsV_from_args
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- DeepTypeElUpperAt _ ?n =>
        apply both_el; eapply (deep_type_of_neutral_both wfΣ);
          [exact (normal_derivation_neutral_nf Σ _ H)|assumption]
    end
  | match goal with
    | |- DeepTypeElUpperAt _ (nf_up _ _ ?n) =>
        destruct n; cbn [nf_up indV_args_sound] in *; apply both_el;
        first [eapply deep_type_indV_both; assumption
              |eapply (deep_type_up_both wfΣ); assumption]
    end
  | apply both_el;
    solve [eauto 7 using deep_type_product_both, deep_type_ind_args_both] ].

Ltac lam_extra :=
  first
  [ assumption
  | exact tt
  | cbn [lam_body_sound]; exact tt
  | cbn [lam_body_sound]; split; assumption
  | match goal with
    | H : certified_derivation _ (nj_neutral _ _ ?n _ _) |- lam_body_sound ?n =>
        let hf := fresh "hf" in
        pose proof (normal_derivation_neutral_nf _ _ H) as hf;
        cbn [neutral_nf_property] in hf; destruct n; try exact tt; discriminate hf
    end
  | match goal with
    | |- lam_body_sound (nf_up _ _ ?n) => destruct n; exact tt
    end
  | idtac ].

Lemma normal_derivation_comparison_sound_full j
    (h : certified_derivation Σ j) : normal_comparison_full_property j.
Proof.
  induction h; cbn [normal_comparison_full_property] in *; try exact tt; try assumption.
  all: repeat match goal with
    | H : DeepTypeBothAt _ _ × indV_args_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    | H : DeepNormalContextComparisonAt _ _ × (DeepTypeElUpperAt _ _ × lam_body_sound _) |- _ =>
        let E := fresh "E" in let L := fresh "L" in destruct H as [H [E L]]
    | H : args_comparison_sound _ _ × args_el_sound _ |- _ =>
        let E := fresh "E" in destruct H as [H E]
    end.
  all: try solve [cbn [mfix_comparison_sound]; refine (_, (_, _)); assumption].
  all: try solve [first [eapply (deep_neutral_case_context_comparison wfΣ)
    | eapply (deep_neutral_case_irrel_context_comparison wfΣ)
    | eapply (deep_neutral_case_empty_context_comparison wfΣ)]; eassumption].
  all: repeat match goal with H : DeepTypeBothAt _ _ |- _ => destruct H end.
  all: try match goal with
    | |- DeepTypeBothAt _ _ × _ => split; [|full_extra]
    | |- DeepNormalContextComparisonAt _ _ × _ => split; [|split; [full_extra|lam_extra]]
    | |- args_comparison_sound _ _ × _ => split; [|full_extra]
    end.
  all: try solve [eapply deep_type_indV_both; argsV_from_args].
  all: try solve [eapply deep_normal_indV_context_comparison; argsV_from_args].
  all: try solve [unfold ctor_mask; eapply deep_normal_constructV_context_comparison;
    [assumption|apply args_comparison_sound_skipn; assumption]].
  all: try match goal with
    | |- DeepTypeBothAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_type_indV_both; assumption
                |eapply (deep_type_up_both wfΣ); assumption]]
    | |- DeepNormalContextComparisonAt _ (nf_up _ _ ?n) =>
        solve [destruct n; cbn [nf_up indV_args_sound] in *;
          first [eapply deep_normal_indV_context_comparison; assumption
                |eapply (deep_normal_up_context_comparison wfΣ); assumption]]
    end.
  all: try solve [eauto 7 using
    deep_type_product_both,
    deep_type_ind_args_both,
    deep_type_of_neutral_both,
    deep_normal_proof_context_comparison,
    deep_normal_product_context_comparison,
    deep_normal_lambda_context_comparison_step,
    deep_normal_ind_args_context_comparison,
    deep_normal_construct_nonrecord_context_comparison,
    deep_normal_record_context_comparison,
    deep_normal_cofix_context_comparison,
    deep_normal_prim_scalar_context_comparison,
    deep_normal_prim_array_context_comparison,
    deep_normal_of_neutral_context_sound,
    deep_neutral_rel_context_comparison,
    deep_neutral_const_context_comparison,
    deep_neutral_app_context_comparison_step,
    deep_neutral_proj_context_comparison,
    deep_neutral_case_context_comparison,
    deep_neutral_case_irrel_context_comparison,
    deep_neutral_case_empty_context_comparison,
    deep_neutral_fix_context_comparison].
  all: try solve [cbn [spine_comparison_sound args_comparison_sound
      context_comparison_sound branches_comparison_sound mfix_comparison_sound];
    repeat split; assumption].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (snd (snd hs) eq_refl).
  - eapply (deep_type_of_neutral_both wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - pose proof (sound_form_context_sound wfΣ (nfSort s)
      (@sf_atom cf gc Σ (nfSort s) (tSort s) eq_refl)) as hs.
    exact (fst (snd hs)).
  - eapply (deep_normal_of_neutral_context_sound wfΣ);
      [exact (normal_derivation_neutral_nf Σ _ h2)|exact IHh2].
  - eapply (deep_neutral_case_empty_context_comparison wfΣ); eauto.
    split; assumption.
  - cbn [spine_comparison_sound].
    refine (_, (_, (IHh3, IHh7))); first [assumption | split; assumption].
Qed.

End VarianceForms.
(* END-VARIANCE-BLOCK *)
Definition normal_comparison_property {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ => DeepTypeBothAt Σ n
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ =>
      DeepNormalContextComparisonAt Σ n
  | nj_neutral _ _ n _ _ => DeepNeutralContextComparisonAt Σ n
  | nj_args _ _ _ n => args_comparison_sound Σ n
  | nj_prims _ _ _ _ _ n => args_comparison_sound Σ n
  | nj_spine _ _ _ _ n _ => spine_comparison_sound Σ n
  | nj_context _ _ n => context_comparison_sound Σ n
  | nj_branches _ _ _ _ _ _ _ _ n => branches_comparison_sound Σ n
  | nj_mfix _ _ _ n => mfix_comparison_sound Σ n
  | _ => unit
  end.

Lemma normal_derivation_comparison_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) j
    (h : certified_derivation Σ j) : normal_comparison_property Σ j.
Proof.
  pose proof (normal_derivation_comparison_sound_full wfΣ j h) as hf.
  destruct j; cbn [normal_comparison_property normal_comparison_full_property] in *;
    try exact tt; try exact hf; exact (fst hf).
Qed.

(** Deep comparison soundness, unrestricted: both terms normalized at the
    same assigned type, and the finite comparison of their forms is enough
    for declarative conversion. *)
Theorem deep_normal_comparison_sound
    {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  intros ht hu e.
  pose proof (normal_derivation_comparison_sound wfΣ _ ht) as hs.
  pose proof (normal_derivation_typing Σ _ ht) as hT.
  exact (hs Γ Γ t u A A m nA mA s s' A
    (normal_ctx_bridge_refl (typing_wf_local hT)) ht hu e hT).
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
