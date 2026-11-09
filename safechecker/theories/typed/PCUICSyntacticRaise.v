(* Distributed under the terms of the MIT license. *)
(** * Syntactic raises (TO_REVIEW notes 65 and 67)
    A [SynRaise Γ X A] is a [Raise] whose strict product steps are taken at
    a syntactic product [X]: the types the direct checker infers have this
    form, which lets its structural interpolation follow the raise. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionChain PCUICConversionBoundary PCUICAlphaAdmissible PCUICWfUniverses
  PCUICSubstitution PCUICSubslet PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICChainCollapse PCUICArityRaise PCUICRaiseJoin.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionElChains PCUICRaiseInterpolation.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Inductive SynRaise {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| syn_chain X A : Chain Σ Γ X A -> SynRaise Σ Γ X A
| syn_sort X A a b : Chain Σ Γ X (tSort a) -> Chain Σ Γ (tSort b) A ->
    wf_sort Σ b -> leq_sort (global_ext_constraints Σ) a b -> SynRaise Σ Γ X A
| syn_prod A na sD sX D X' na' sD' sA D' A' :
    Chain Σ Γ D' D -> Chain Σ Γ (tProd na' sD' sA D' A') A ->
    SynRaise Σ (Γ ,, vass na' sD' D') X' A' -> SynRaise Σ Γ (tProd na sD sX D X') A.

Section Syntactic.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma syn_raise_raise {Γ X A} : SynRaise Σ Γ X A -> Raise Σ Γ X A.
Proof.
  induction 1 as [Γ X A c|Γ X A a b c c' w l|Γ A na sD sX D X' na' sD' sA D' A' cd c' r IH].
  - exact (raise_chain _ _ _ _ c).
  - exact (raise_sort _ _ _ _ a b c c' w l).
  - exact (raise_prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chain_nil _ _ _) cd c' IH).
Qed.

Lemma syn_chain_right {Γ X A B} : SynRaise Σ Γ X A -> Chain Σ Γ A B -> SynRaise Σ Γ X B.
Proof.
  intros r ch. destruct r as [X A c|X A a b c c' w l|A na sD sX D X' na' sD' sA D' A' cd c' r].
  - exact (syn_chain _ _ _ _ (chain_trans c ch)).
  - exact (syn_sort _ _ _ _ a b c (chain_trans c' ch) w l).
  - exact (syn_prod _ _ _ _ _ _ _ _ _ _ _ _ _ cd (chain_trans c' ch) r).
Qed.

Lemma syn_refl Γ X : SynRaise Σ Γ X X.
Proof. apply syn_chain, chain_nil. Qed.

Lemma syn_substitution {Γ Γ' Δ s X A} :
  subslet Σ Γ s Γ' ->
  SynRaise Σ (Γ ,,, Γ' ,,, Δ) X A ->
  SynRaise Σ (Γ ,,, subst_context s 0 Δ) (subst s #|Δ| X) (subst s #|Δ| A).
Proof.
  intros hs r. remember (Γ ,,, Γ' ,,, Δ) as G eqn:eG. revert Δ eG.
  induction r as [G X A c|G X A a b c c' w l|G A na sD sX D X' na' sD' sA D' A' cd c' r IH];
    intros Δ eG; subst G.
  - exact (syn_chain _ _ _ _ (chain_substitution wfΣ hs c)).
  - pose proof (chain_substitution wfΣ hs c) as c1. pose proof (chain_substitution wfΣ hs c') as c2.
    cbn in c1, c2. exact (syn_sort _ _ _ _ a b c1 c2 w l).
  - pose proof (chain_substitution wfΣ hs cd) as c2.
    pose proof (chain_substitution wfΣ hs c') as c3. cbn in c3.
    pose proof (IH (Δ ,, vass na' sD' D') eq_refl) as r'.
    change (Δ ,, vass na' sD' D') with (vass na' sD' D' :: Δ) in r'.
    rewrite subst_context_snoc in r'. cbn [length subst_decl map_decl decl_type vass] in r'.
    rewrite Nat.add_0_r in r'. cbn [subst].
    exact (syn_prod _ _ _ _ _ _ _ _ _ _ _ _ _ c2 c3 r').
Qed.

Lemma syn_substitution0 {Γ na sA A a X B} :
  typing Σ Γ a A ->
  SynRaise Σ (Γ ,, vass na sA A) X B ->
  SynRaise Σ Γ (X {0 := a}) (B {0 := a}).
Proof.
  intros ha r.
  exact (syn_substitution (Γ' := [vass na sA A]) (Δ := []) (subslet_ass_tip ha) r).
Qed.

Lemma syn_transport {Δ Γ} (tr : normal_ctx_transport Σ Δ Γ) Θ {X A} :
  SynRaise Σ (Γ ,,, Θ) X A -> SynRaise Σ (Δ ,,, Θ) X A.
Proof.
  enough (H : forall Ξ X A, SynRaise Σ Ξ X A -> forall Θ, Ξ = Γ ,,, Θ -> SynRaise Σ (Δ ,,, Θ) X A)
    by (intro r; exact (H _ _ _ r Θ eq_refl)).
  clear X A Θ. intros Ξ X A r.
  induction r as [Ξ X A c|Ξ X A a b c c' w l|Ξ A na sD sX D X' na' sD' sA D' A' cd c' r IH];
    intros Θ ->.
  - apply syn_chain. exact (chain_transport tr Θ c).
  - exact (syn_sort _ _ _ _ a b (chain_transport tr Θ c) (chain_transport tr Θ c') w l).
  - exact (syn_prod _ _ _ _ _ _ _ _ _ _ _ _ _ (chain_transport tr Θ cd)
      (chain_transport tr Θ c') (IH (Θ ,, vass na' sD' D') eq_refl)).
Qed.

Lemma syn_move_vass {Γ na na' s s' D D' X A} :
  wf_local Σ (Γ ,, vass na s D) -> Chain Σ Γ D D' ->
  SynRaise Σ (Γ ,, vass na' s' D') X A -> SynRaise Σ (Γ ,, vass na s D) X A.
Proof.
  intros hw ch r.
  exact (syn_transport (normal_ctx_transport_vass_chain wfΣ hw ch) [] r).
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** A syntactic raise into a sort reaches every larger sort. *)
Lemma syn_up {Γ X s s'} : wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s s' ->
  SynRaise Σ Γ X (tSort s) -> SynRaise Σ Γ X (tSort s').
Proof.
  intros wΓ ws ws' l r.
  destruct (raise_to_sort wfΣ hNorm hInj wΓ ws (syn_raise_raise r)) as [a [c la]].
  exact (syn_sort _ _ _ _ a s' c (chain_nil _ _ _) ws' ltac:(etransitivity; [exact la|exact l])).
Qed.

End Syntactic.
