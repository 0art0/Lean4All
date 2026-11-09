(* Distributed under the terms of the MIT license. *)
(** * Conversion along a raise (note 45c (1), plan step 2 (iv))

    A raise [Raise Γ P A] relates two types of the same arity whose final
    sorts may differ.  Two terms of type [P] are converted at [P] exactly when
    terms of type [A] with the same erasure are converted at [A].  The forward
    direction lifts by [cumul_Up] and closes with erasure coherence.  The
    backward direction needs injectivity of the lift under conversion, which
    a chain through the lift and [chain_conversion_at_sort] provide; it uses
    no assumption beyond those of erasure coherence.  At products both
    directions go through eta and the codomains. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound
  PCUICChainCollapse PCUICArityRaise PCUICNormalForms PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICErasureSimulation PCUICErasureNormalDeterminism
  PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICCertifiedNormalComputation.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RaiseConversion.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Lemma raise_coherence {Γ t u T U} : ea t = ea u ->
  typing Σ Γ t T -> typing Σ Γ u U -> Chain Σ Γ T U -> conv Γ t u T.
Proof.
  intros e ht hu ch.
  eapply erasure_coherence; try eassumption.
  exact (normal_ctx_move_refl (typing_wf_local ht), eq_refl).
Qed.

Lemma raise_trans {Γ t u v A} : typing Σ Γ t A -> conv Γ t u A -> conv Γ u v A -> conv Γ t v A.
Proof.
  intros ht h1 h2. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)|exact h1|exact h2].
Qed.

Lemma raise_sym {Γ t u A} : conv Γ t u A -> conv Γ u t A.
Proof. intro h. exact (cumul_Sym _ _ _ _ _ _ _ h). Qed.

(** The application of a weakened term of product type to the new variable,
    with the product's own annotations. *)
Lemma raise_eta_app {Γ t0 na sD sX D X' na' sD' D'} :
  typing Σ Γ t0 (tProd na sD sX D X') -> Chain Σ Γ D' D ->
  lift_typing typing Σ Γ (j_vass_s na' D' sD') ->
  typing Σ (Γ ,, vass na' sD' D')
    (tApp na sD sX (lift0 1 D) (lift 1 1 X') (lift0 1 t0) (tRel 0)) X'.
Proof.
  intros ht cd hD'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) ht) as [sp hp].
  pose proof (typing_wf_local ht) as hwΓ.
  assert (hw : wf_local Σ (Γ ,, vass na' sD' D')) by (constructor; assumption).
  pose proof (weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw ht) as ht1.
  pose proof (weakening Σ Γ [vass na' sD' D'] _ _ wfΣ hw hp) as hp1.
  cbn in ht1, hp1. destruct (inversion_tProd hp1) as [hD1 hX1].
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na' sD' D']) hw cd) as cd1. cbn in cd1.
  pose proof (chain_retype wfΣ cd1 (type_Rel Σ _ 0 (vass na' sD' D') hw eq_refl)) as hv.
  pose proof (type_App _ _ _ _ _ _ _ _ _ hD1 hX1 ht1 hv) as h.
  rewrite rel0_lift_subst in h. exact h.
Qed.

(** Weakening a conversion at a product and applying both sides to the new
    variable. *)
Lemma raise_eta_congr {Γ x y na sD sX D X' na' sD' D'} :
  typing Σ Γ x (tProd na sD sX D X') -> Chain Σ Γ D' D ->
  lift_typing typing Σ Γ (j_vass_s na' D' sD') ->
  conv Γ x y (tProd na sD sX D X') ->
  conv (Γ ,, vass na' sD' D')
    (tApp na sD sX (lift0 1 D) (lift 1 1 X') (lift0 1 x) (tRel 0))
    (tApp na sD sX (lift0 1 D) (lift 1 1 X') (lift0 1 y) (tRel 0)) X'.
Proof.
  intros hx cd hD' h.
  pose proof (raise_eta_app hx cd hD') as happ.
  assert (hw : wf_local Σ (Γ ,, vass na' sD' D')) by (constructor; [exact (typing_wf_local hx)|exact hD']).
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ) (Γ' := [vass na' sD' D']) hw
    (typing_closed_context (wfΣ := wfΣ) hx) h) as h1. cbn in h1.
  exact (ComputationalSoundness.app_head_comparison_sound wfΣ happ h1).
Qed.

Theorem raise_conversion {Γ P A} : Raise Σ Γ P A ->
  forall x'' y'' x y, typing Σ Γ x'' P -> typing Σ Γ y'' P -> typing Σ Γ x A -> typing Σ Γ y A ->
  ea x'' = ea x -> ea y'' = ea y ->
  (conv Γ x'' y'' P -> conv Γ x y A) * (conv Γ x y A -> conv Γ x'' y'' P).
Proof.
  induction 1 as [Γ X A c|Γ X A a b c c' w l|Γ X A na sD sX D X' na' sD' sA D' A' c cd c' r IH];
    intros x'' y'' x y hx'' hy'' hx hy ex ey.
  - pose proof (chain_retype wfΣ c hx'') as hx''A.
    pose proof (chain_retype wfΣ c hy'') as hy''A.
    pose proof (raise_coherence (eq_sym ex) hx hx'' (chain_sym c)) as cx.
    pose proof (raise_coherence ey hy'' hy c) as cy.
    split.
    + intro h. eapply raise_trans; [exact hx|exact cx|].
      eapply raise_trans; [exact hx''A|exact (conversion_retype wfΣ h hx''A)|].
      exact (conversion_retype wfΣ cy hy''A).
    + intro h. eapply raise_trans; [exact hx''|exact (conversion_retype wfΣ (raise_sym cx) hx'')|].
      pose proof (chain_retype wfΣ (chain_sym c) hx) as hxX.
      eapply raise_trans; [exact hxX|exact (conversion_retype wfΣ h hxX)|].
      exact (raise_sym cy).
  - pose proof (chain_retype wfΣ c hx'') as hx''a.
    pose proof (chain_retype wfΣ c hy'') as hy''a.
    pose proof (chain_retype wfΣ (chain_sym c') hx) as hxb.
    pose proof (chain_retype wfΣ (chain_sym c') hy) as hyb.
    pose proof (typing_wf_sort wfΣ hx''a) as wa.
    pose proof (type_Up _ _ _ _ _ hx''a w l) as ux.
    pose proof (type_Up _ _ _ _ _ hy''a w l) as uy.
    pose proof (raise_coherence (t := tUp a b x'') ex ux hxb (chain_nil _ _ _)) as cx.
    pose proof (raise_coherence (t := tUp a b y'') ey uy hyb (chain_nil _ _ _)) as cy.
    split.
    + intro h. pose proof (conversion_retype wfΣ h hx''a) as hs.
      pose proof (cumul_Up typing Σ Γ Conv _ _ _ _ _ _ wa w wa w (compare_sort_refl _ _ _) (compare_sort_refl _ _ _) l l hs) as hu.
      apply (conversion_retype wfΣ (A := tSort b)); [|exact hx].
      eapply raise_trans; [exact hxb|exact (raise_sym cx)|].
      eapply raise_trans; [exact ux|exact hu|exact cy].
    + intro h. pose proof (conversion_retype wfΣ h hxb) as hs.
      assert (hu : conv Γ (tUp a b x'') (tUp a b y'') (tSort b)).
      { eapply raise_trans; [exact ux|exact cx|].
        eapply raise_trans; [exact hxb|exact hs|exact (raise_sym cy)]. }
      pose proof (chain_raise hx''a w l (chain_cons (b; hu) (chain_lower hy''a w l (chain_nil _ _ _)))) as ch.
      apply (conversion_retype wfΣ (A := tSort a)); [|exact hx''].
      exact (chain_conversion_at_sort wfΣ hNorm hInj hComparison ch hx''a hy''a (normal_sort_eqb_refl _ a)).
  - pose proof (chain_retype wfΣ c hx'') as hxP.
    pose proof (chain_retype wfΣ c hy'') as hyP.
    pose proof (chain_retype wfΣ (chain_sym c') hx) as hxA.
    pose proof (chain_retype wfΣ (chain_sym c') hy) as hyA.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hxP) as [sp hp].
    destruct (annotated_typing_boundary (wfΣ := wfΣ) hxA) as [sq' hq].
    destruct (inversion_tProd hp) as [hD hX'].
    destruct (inversion_tProd hq) as [hD' hA'].
    pose proof (raise_eta_app hxP cd hD') as ax''.
    pose proof (raise_eta_app hyP cd hD') as ay''.
    pose proof (raise_eta_app hxA (chain_nil _ _ _) hD') as ax.
    pose proof (raise_eta_app hyA (chain_nil _ _ _) hD') as ay.
    assert (eax : ea (tApp na sD sX (lift0 1 D) (lift 1 1 X') (lift0 1 x'') (tRel 0)) =
      ea (tApp na' sD' sA (lift0 1 D') (lift 1 1 A') (lift0 1 x) (tRel 0))).
    { cbn [erase_annotations]. rewrite !erase_lift ex. reflexivity. }
    assert (eay : ea (tApp na sD sX (lift0 1 D) (lift 1 1 X') (lift0 1 y'') (tRel 0)) =
      ea (tApp na' sD' sA (lift0 1 D') (lift 1 1 A') (lift0 1 y) (tRel 0))).
    { cbn [erase_annotations]. rewrite !erase_lift ey. reflexivity. }
    destruct (IH _ _ _ _ ax'' ay'' ax ay eax eay) as [fw bw].
    split.
    + intro h. apply (conversion_retype wfΣ (A := tProd na' sD' sA D' A')); [|exact hx].
      apply cumul_η_fun; [exact hD'|exact hA'|exact hxA|exact hyA|].
      apply fw. exact (raise_eta_congr hxP cd hD' (conversion_retype wfΣ h hxP)).
    + intro h. apply (conversion_retype wfΣ (A := tProd na sD sX D X')); [|exact hx''].
      apply cumul_η_fun; [exact hD|exact hX'|exact hxP|exact hyP|].
      pose proof (bw (raise_eta_congr hxA (chain_nil _ _ _) hD' (conversion_retype wfΣ h hxA))) as hb.
      pose proof (normal_ctx_move_vass_chain wfΣ (normal_ctx_move_refl (typing_wf_local hx))
        (typing_wf_local hX') (typing_wf_local hA') (chain_sym cd)) as mv.
      exact (normal_ctx_move_cumul wfΣ mv hb).
Qed.
End RaiseConversion.
