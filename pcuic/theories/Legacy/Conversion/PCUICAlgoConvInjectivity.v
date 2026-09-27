(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICEquality PCUICContextConversionTyp PCUICConvStatements PCUICSortRelevance PCUICCumulTypingCore
  PCUICTelescopeChain PCUICAlgoConvBeta PCUICAlgoConvReduction PCUICAlgoConvCase
  PCUICConvCheckSound PCUICRecordEta PCUICNormalInjectivity PCUICNormalSound
  PCUICNormalReduction PCUICNormal PCUICNormalDet PCUICOpenStatementsCore.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The uniqueness consequence needed to synchronize consecutive path edges.
    Only certified, typed weak-head results are compared, at possibly
    different sorting indices. The producer below reduces this obligation
    to consistency of local deep tests. Neither is
    an axiom or an extra field of the normalization assumption. *)
Definition TypeWhnfCertificateUnique {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A s s' (c : type_whnf_certificate Σ Γ A s)
    (c' : type_whnf_certificate Σ Γ A s'), c.π1 = c'.π1.

(** Raw weak-head uniqueness is independent of the sort annotations and
    declarative conversion decorations of these certificates. *)
Theorem type_whnf_certificate_unique_closed {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} : TypeWhnfCertificateUnique Σ.
Proof.
  intros Γ A s s' c c'.
  exact (deep_whnf_unique irrelevant_case_test_consistent
    c.π2.1.1.1 c.π2.1.1.2 c'.π2.1.1.1 c'.π2.1.1.2).
Qed.

Section ProductPaths.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
(** Certificate uniqueness is not assumed: it is the theorem just above, on
    [wf] alone. *)
Let hUnique : TypeWhnfCertificateUnique Σ := type_whnf_certificate_unique_closed.
Context (gaps : CumulTypingStatement Σ).
Let hTyped : SpecTypedStatement Σ := cumulSpec0_typing_of_boundary Σ wfΣ gaps.

(** Every edge is normalized at its own sort, using its endpoint typings.
    The normalization witnesses themselves supply declarative conversion;
    arbitrary raw-step soundness is never used. *)
Lemma deep_chain_propagate Γ (I : term -> Type)
    (hI : forall X Y, deep_type_ctor_agree Σ Γ Conv X Y -> I X -> I Y)
    X Y (ch : Chain Σ Γ X Y) :
  forall sX (c : type_whnf_certificate Σ Γ X sX), I c.π1 ->
  ∑ sY, ∑ cY : type_whnf_certificate Σ Γ Y sY, I cY.π1.
Proof.
  induction ch as [X|X Z Y [s hc] ch IH]; intros sX c iX.
  - exists sX, c. exact iX.
  - destruct (hTyped _ _ _ _ _ hc) as [tX tZ].
    pose (cX := normalize_type_with_certificate Γ X s tX).
    pose (cZ := normalize_type_with_certificate Γ Z s tZ).
    pose proof (certified_type_agreement hInj Γ Conv X Z s cX cZ hc) as ag.
    pose proof (hUnique Γ X s sX cX c) as ex.
    rw ex in ag.
    exact (IH s cZ (hI _ _ ag iX)).
Qed.

(** Domains travel back to the original domain. Codomain comparisons are
    transported into the original binder context before they are appended.
    Both component paths retain the target sorting of every edge. *)
Definition deep_product_path_inv Γ na0 A0 B0 W : Type :=
  ∑ na A B, (W = tProd na A B) * typed_cumul_path Σ Γ A A0 *
    (forall pb t u T, cumulSpec0 typing Σ (Γ ,, vass na A) pb t u T ->
      cumulSpec0 typing Σ (Γ ,, vass na0 A0) pb t u T) *
    typed_cumul_path Σ (Γ ,, vass na0 A0) B0 B.

Lemma deep_product_path_agree Γ na0 A0 B0 X Y :
  deep_type_ctor_agree Σ Γ Conv X Y ->
  deep_product_path_inv Γ na0 A0 B0 X -> deep_product_path_inv Γ na0 A0 B0 Y.
Proof.
  intros ag [na [A [B [[[ex hpA] move] hpB]]]]. subst X.
  destruct (deep_product_agreement_left ag)
    as [na' [A' [B' [[[ey he] [sd hd]] [sc hb]]]]].
  destruct (hTyped _ _ _ _ _ hd) as [hA hA'].
  pose proof (typing_wf_local (fst (hTyped _ _ _ _ _ hb))) as wfBinder.
  assert (hctx : conv_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A')).
  { constructor; [exact (cumul_ctx_pb_refl (typing_wf_local hA))|].
    exact (all_decls_alpha_vass he (hd, hA')). }
  pose proof (move _ _ _ _ hb) as hb0.
  exists na', A', B'. split; [split; [split|]|].
  - exact ey.
  - exact (tcp_cons hA (cumul_Sym typing Σ Γ Conv _ _ _ hd) hpA).
  - intros pb t u T h. apply move.
    exact (context_conversion_cumulSpec0 hctx wfBinder h).
  - eapply typed_cumul_path_trans; [exact hpB|].
    exact (tcp_cons (snd (hTyped _ _ _ _ _ hb0)) hb0 (tcp_refl _)).
Qed.

Theorem deep_typed_product_path_injectivity : TypedProductPathInjectivity Σ.
Proof.
  intros Γ na0 A0 B0 na A B s0 s hP0 hP [ch hsorts].
  assert (hi : deep_product_path_inv Γ na0 A0 B0 (tProd na0 A0 B0)).
  { exists na0, A0, B0. exact (((eq_refl, tcp_refl _), fun _ _ _ _ h => h), tcp_refl _). }
  pose (c0 := (existT _ (tProd na0 A0 B0)
      (((dn_red_refl Σ Γ _, dn_whnf_prod Σ Γ _ _ _), hP0),
        cumul_Refl typing Σ Γ Conv _ _ hP0) :
      type_whnf_certificate Σ Γ (tProd na0 A0 B0) s0)).
  destruct (deep_chain_propagate Γ (deep_product_path_inv Γ na0 A0 B0)
    (deep_product_path_agree Γ na0 A0 B0) _ _ ch s0 c0 hi)
    as [sY [cY [ny [Ay [By [[[ey hA] move] hB]]]]]].
  pose proof (deep_product_red Σ Γ na A B cY.π1 cY.π2.1.1.1) as eY.
  rw eY in ey. inversion ey; subst. exact (hA, hB).
Qed.
End ProductPaths.

(** This assembly replaces the beta/product-path premise by the new
    injectivity and normalization interfaces. Endpoint typing remains
    visible, alongside the unrelated case and record obligations; certificate
    uniqueness does not, being a theorem here. *)
Theorem sound_from_deep_injectivity {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}
    (hInj : DeepTypeCtorInjStatement Σ)
    (gaps : CumulTypingStatement Σ)
    (hirrel : iota_irrel_indices_independent Σ)
    (hdeep : DeepTypeComparisonSound Σ)
    (** [cumul_cofix_case] carries its reduct's typing, so building one asks
        for this; it is no longer an input of endpoint typing. *)
    (hcofix : CoFixCaseRhsStatement Σ)
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : PCUICAlgoConvSound.SpecRetypeStatement Σ)
    Γ pb t u A :
  PCUICAlgoConv.conv_check Σ Γ pb t u A ->
  cumulSpec0 typing Σ Γ pb t u A.
Proof.
  exact (sound_from_product_paths
    (deep_typed_product_path_injectivity hInj gaps)
    hirrel hdeep hcofix hParams hProjs hRetype Γ pb t u A).
Qed.
