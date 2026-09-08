(** The easy direction: algorithmic implies declarative.

    Proved here: the two rules that carry reduction, [cc_red] of [conv_check]
    and [cnw_red] of [conv_ne_whnf].  They are the genuinely new content of
    the algorithmic layers, and they are where the type index has to be moved
    between [A] and its weak head normal form.  The sixteen congruence cases
    are left unfinished; see the comment at the [admit]s.

    Note that no appeal to subject reduction is made anywhere below: the
    typing witnesses come out of [red_typed] itself.  See PCUICAlgoConv.v,
    statements (O2) and (O3). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICAlgoConv.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Easy.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** (O2) of PCUICAlgoConv.v.  UNFINISHED: every [red1] rule has a matching
    [cumulSpec0] rule, but the [cumulSpec0] one carries typing premises that
    [red1] does not and concludes at the natural type of the redex, so the
    proof is inversion of typing at each redex followed by [cumul_Cumul]. *)
Lemma red1_cumulSpec Γ t u A :
  Σ ;;; Γ |- t : A -> red1 Σ Γ t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof.
Admitted.

(** [cumul_Sym] takes a [Conv] premise to a [pb] conclusion, so applying it
    twice frees the [pb] without changing the direction. *)
Lemma spec_conv_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof. intro h. now apply cumul_Sym, cumul_Sym. Qed.

Lemma spec_sym_pb Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A -> Σ ;;; Γ ⊢ u ≤S[pb] t : A.
Proof. intro h. now apply cumul_Sym. Qed.

(** A typed reduction sequence is a declarative conversion.  Modulo (O2) this
    is a three-line induction, and it needs no subject reduction because
    [red_typed] carries a typing witness at every term it passes through. *)
Lemma red_typed_spec Γ A t u :
  is_closed_context Γ ->
  red_typed typing Σ Γ A t u ->
  Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof.
  intro h. induction 1 as [t ht|t v w ht r _ IH].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [exact h| |exact IH].
    eapply red1_cumulSpec; eassumption.
Qed.

Lemma algo_impl_spec Γ pb t u A :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A.
Proof.
  intro d; revert d.
  apply (conv_check_rect cf typing Σ
    (fun Γ pb t u A _ => is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
    (fun Γ pb t u A _ => is_closed_context Γ -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)).

  (* --- cc_red: A ⇝* B, t ⇝* t', u ⇝* u', and t' ≤s u' at B.
         Chain the three reduction sequences with [cumul_Trans] at B, then
         move the type index back from B to A with [cumul_Cumul].  Both
         [typing Σ Γ A (tSort s)] and the direction of the type conversion
         come straight from the rule's own premises. --------------------- *)
  1:{ intros Γ' pb' t' u' A' B t'' u'' s hA rA hB rt wt ru wu c IH h.
      assert (hAB : Σ ;;; Γ' ⊢ A' ≤S[Conv] B : tSort s)
        by (eapply red_typed_spec; eassumption).
      assert (htt : Σ ;;; Γ' ⊢ t' ≤S[Conv] t'' : B)
        by (eapply red_typed_spec; eassumption).
      assert (huu : Σ ;;; Γ' ⊢ u' ≤S[Conv] u'' : B)
        by (eapply red_typed_spec; eassumption).
      eapply cumul_Cumul with (A := B) (s := s).
      1:{ eapply cumul_Trans; [exact h|now apply spec_conv_pb|].
          eapply cumul_Trans; [exact h|exact (IH h)|].
          now apply spec_sym_pb. }
      1: exact hA.
      1: now apply spec_sym_pb. }

  (* --- cnw_red: the neutral layer infers A, and the rule reduces it to the
         whnf B.  [red_typed_target] supplies [typing Σ Γ B (tSort s)] with
         no appeal to subject reduction. ---------------------------------- *)
  17:{ intros Γ' pb' t' u' A' B s c IH hA rA hB h.
       eapply cumul_Cumul with (A := A') (s := s).
       1: now apply spec_conv_pb, IH.
       1: (eapply red_typed_target; eassumption).
       1: (apply spec_conv_pb; eapply red_typed_spec; eassumption). }

  (* --- the sixteen congruence cases of [conv_whnf] and [conv_ne].
         UNFINISHED.  Each is the corresponding [cumulSpec0] constructor;
         what is missing is (a) transporting the nested premises, where the
         scheme hands over [All3_all] / [All2_all] / [Alli_all] / [prod_all]
         rather than the [All3_dep] / [All2_dep] shape that
         [cumul_predicate_impl] and friends want, (b) reestablishing
         [is_closed_context] in the extended contexts of [cd_Prod],
         [cd_eta_fun], [cn_Case], [cn_Fix] and [cn_CoFix], for which the
         technique of [cumulSpec0_is_open_gen] in
         Conversion/PCUICOnFreeVarsSpec.v carries over verbatim, (c) at
         [cd_eta_record], the bridge (O10) between the pairwise projection
         rule used here and the declarative [cumul_η_record], and (d) at
         [cd_Ind], [cd_Construct] and [cd_Prod], simply discarding the mirror
         typing premises that symmetry needs and [cumulSpec0] does not have. *)
  all: admit.
Admitted.

End Easy.
