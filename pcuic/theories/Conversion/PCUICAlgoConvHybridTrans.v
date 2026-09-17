(* Distributed under the terms of the MIT license. *)
(** Reduce symmetry and transitivity of hybrid checking to their weak-head
   counterparts. Transitivity aligns the two reductions of the middle term
   using weak-head uniqueness; the remaining weak-head properties stay
   explicit hypotheses. Longer notes:
   [proof-commentary.md#pcuicalgoconvhybridtrans]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICClosedTyp PCUICNormal PCUICNormalReduction
     PCUICAlgoConvHybrid PCUICAlgoConvHybridSound.

Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Trans.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A typed reduction sequence forgets its typing onto a bare one, which is
    what [deep_whnf_unique] compares. *)
Lemma hybrid_red_whred {Γ A t u} :
  hybrid_red_typed Σ Γ A t u -> whred Σ Γ t u.
Proof using Type.
  induction 1 as [t ht|t v u ht r rr IH].
  - exact (dn_red_refl Σ Γ t).
  - exact (dn_red_step Σ Γ t v u r IH).
Qed.

Context (hRed : HybridReductionSound Σ).

(** Both subjects of a checking derivation are typed at ITS type index, not
    merely at the weak head normal form the rule reduces to.  This is what the
    [hcc_irrel] cases of transitivity need, and it is the only place reduction
    soundness is used. *)
Lemma hybrid_check_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤H↑[pb] u : A -> (typing Σ Γ t A) × (typing Σ Γ u A).
Proof using wfΣ hRed.
  destruct 1 as [t u A ht hu hirr|t u A B t' u' s hA rA wB rt wt' ru wu' hc].
  - exact (ht, hu).
  - assert (hBA : cumulSpec0 typing Σ Γ Conv B A (tSort s)).
    { apply cumul_Sym. exact (hRed _ _ _ _ rA). }
    split.
    + eapply type_Cumul; [exact (hybrid_red_source _ _ _ _ _ rt)|exact hA|exact hBA].
    + eapply type_Cumul; [exact (hybrid_red_source _ _ _ _ _ ru)|exact hA|exact hBA].
Qed.

(** The residue: transitivity at the weak head normal form layer. *)
Definition HybridWhnfTrans : Type :=
  forall Γ pb t v u A,
    Σ ;;; Γ ⊢ t ≤H↓[pb] v : A -> Σ ;;; Γ ⊢ v ≤H↓[pb] u : A ->
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : A.

Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hW : HybridWhnfTrans).

Theorem hybrid_conv_check_trans {Γ pb t v u A} :
  Σ ;;; Γ ⊢ t ≤H↑[pb] v : A -> Σ ;;; Γ ⊢ v ≤H↑[pb] u : A ->
  Σ ;;; Γ ⊢ t ≤H↑[pb] u : A.
Proof using wfΣ hRed hTest hW.
  intros h1 h2.
  destruct h1 as [t v A ht hv hirr|t v A B1 t' v1 s1 hA1 rA1 wB1 rt wt' rv1 wv1 hc1].
  - (* the left half is proof irrelevance: so is the whole *)
    apply hcc_irrel; [exact ht| |exact hirr].
    exact (snd (hybrid_check_typed h2)).
  - destruct h2 as [v u A hv hu hirr|v u A B2 v2 u' s2 hA2 rA2 wB2 rv2 wv2 ru wu' hc2].
    + (* the right half is proof irrelevance: so is the whole *)
      apply hcc_irrel; [|exact hu|exact hirr].
      exact (fst (hybrid_check_typed
                    (hcc_red Σ Γ pb t v A B1 t' v1 s1 hA1 rA1 wB1 rt wt' rv1 wv1 hc1))).
    + (* both reduce: the type and the middle term have ONE normal form each *)
      pose proof (eB := deep_whnf_unique (wfΣ := wfΣ) hTest
                    (hybrid_red_whred rA1) wB1 (hybrid_red_whred rA2) wB2).
      subst B2.
      pose proof (ev := deep_whnf_unique (wfΣ := wfΣ) hTest
                    (hybrid_red_whred rv1) wv1 (hybrid_red_whred rv2) wv2).
      subst v2.
      eapply hcc_red; [exact hA1|exact rA1|exact wB1|exact rt|exact wt'
                      |exact ru|exact wu'|].
      exact (hW _ _ _ _ _ _ hc1 hc2).
Qed.

(** ** Symmetry, which is the same reduction

    [hcc_irrel] is symmetric on the nose, and [hcc_red] is symmetric as soon
    as the whnf layer is, the two reductions simply changing places.  So
    symmetry of the checking layer costs neither uniqueness nor reduction
    soundness: unlike transitivity it does not have to identify anything. *)
Definition HybridWhnfSym : Type :=
  forall Γ pb t u A,
    Σ ;;; Γ ⊢ t ≤H↓[pb] u : A -> Σ ;;; Γ ⊢ u ≤H↓[pb] t : A.

Theorem hybrid_conv_check_sym (hS : HybridWhnfSym) {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤H↑[pb] u : A -> Σ ;;; Γ ⊢ u ≤H↑[pb] t : A.
Proof using Type.
  destruct 1 as [t u A ht hu hirr|t u A B t' u' s hA rA wB rt wt' ru wu' hc].
  - exact (hcc_irrel Σ Γ pb u t A hu ht hirr).
  - eapply hcc_red; [exact hA|exact rA|exact wB|exact ru|exact wu'
                    |exact rt|exact wt'|].
    exact (hS _ _ _ _ _ hc).
Qed.

End Trans.
