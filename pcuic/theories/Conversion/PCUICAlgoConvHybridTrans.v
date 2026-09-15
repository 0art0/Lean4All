(* Distributed under the terms of the MIT license. *)
(** * Transitivity and symmetry of the hybrid CHECKING layer

    Two of the five things Conversion/PCUICAlgoConvHybridComplete.v lists as
    still open for completeness, "general reflexivity, symmetry, transitivity,
    type transport and congruence".  Neither is proved outright here.  What is
    proved is that both reduce to the WHNF layer, which is where the content
    is: at the checking layer they need no confluence and no normalisation.

    The two residues are named, [HybridWhnfTrans] and [HybridWhnfSym].  They
    are the hybrid readings of what the legacy development calls the
    transitivity alignment statements and (O5).

    ** Why it is cheap, and where the legacy argument has to be adapted

    In the legacy development the argument is section 63 of the old log:
    [cc_red] is the ONLY rule of the checking layer, so two composable
    derivations reduce the same type and the same middle term to weak head
    normal form, and uniqueness of weak head normal forms makes those equal.

    The hybrid layer has TWO rules, [hcc_red] and [hcc_irrel], so the argument
    splits into four cases rather than one.  The three involving [hcc_irrel]
    are the new work and they are not quite free: [hcc_irrel] concludes at [A]
    and needs both subjects typed AT [A], while [hcc_red] only exhibits them
    typed at the weak head normal form [B] of [A].  [hybrid_check_typed] below
    closes that gap, by retyping along the conversion that
    [HybridReductionSound] reads off the type's own reduction.  So proof
    irrelevance costs one use of reduction soundness, and nothing else.

    ** What it rests on

    - [IrrelevantCaseTestConsistent], through [deep_whnf_unique] of
      Conversion/PCUICNormalReduction.v.  This is the hypothesis the
      counterexample files are about, and it is used here for exactly one
      thing: that the type and the middle term have at most one weak head
      normal form.
    - [HybridReductionSound], which Conversion/PCUICAlgoConvHybridSound.v
      proves from [HybridHeadSound].
    - [HybridWhnfTrans], transitivity at the whnf layer, which is the residue
      and is not proved here.

    Symmetry costs none of the three: see the note at [hybrid_conv_check_sym].

    Nothing is admitted and this file declares no axiom. *)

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
