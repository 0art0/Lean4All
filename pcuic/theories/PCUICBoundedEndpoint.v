(* Distributed under the terms of the MIT license. *)
(** Endpoint typing bounded by a derivation size, and the collapse of the
    [type_Cumul] steps of a typing derivation into a single conversion.

    Conversion/PCUICCumulTyping.cumul_typing proves [CumulTypingStatement] by
    induction on [cumulSpec0]. Three of its cases ([cumul_iota_rel],
    [cumul_proj] and [cumul_Case]) have to invert a TYPING premise of the
    rule, and every inversion of that kind ends up needing endpoint typing:
    the assigned type and the type the head's declaration gives are related
    by the derivation's [type_Cumul] steps, and using such a step to move a
    term or a conversion needs its two ends typed. Assuming an unrestricted
    [CumulTypingStatement] there closes a loop that type-checks and proves
    nothing. What those cases may assume is [GapsBelow] of
    PCUICOpenStatementsCore.v: endpoint typing at derivations strictly
    smaller than the one being analysed, which is what
    [PCUICCumulSize.typing_cumulSpec0_size_ind] hands out.

    [cumul_step_collapse] is the workhorse. The [type_Cumul] steps of a
    typing derivation are SUB-DERIVATIONS, so bounded endpoint typing types
    both ends of each one, and sort coherence reindexes it at the sort the
    caller works at. Collapsing the path step by step, as the derivation is
    walked, is what avoids handing an undecorated [Chain] to a later stage:
    recovering the sortings of such a chain after the fact is exactly what
    needed unrestricted endpoint typing before.

    Sort coherence is [PCUICTypeJoin.SortCoherence], which
    Conversion/PCUICDeepTypeJoin.sort_coherence_deep proves from unary
    normalization alone. It is a premise here rather than a use of
    normalization, so that a caller with another proof of it may use these
    results. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICOpenStatementsCore
  PCUICCumulTypingCore PCUICValidity PCUICValidityFull PCUICWfUniverses
  PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(** Endpoint typing, restricted to conversion derivations STRICTLY SMALLER
    than a bound. It is stated here rather than in PCUICOpenStatementsCore.v,
    the file that collects the development's open obligations, because it is
    not one: it is the form in which a case of [cumul_typing] may legitimately
    use the very theorem being proved. Consumers import it from here, so it is
    still written once.

    The bound is on [cumul_size], the measure of PCUICCumulSize.v that counts
    the conversion premise of [type_Cumul] and so decreases across both
    judgments. *)
Definition GapsBelow {cf} (Σ : global_env_ext) (n : nat) : Type :=
  forall Γ pb t u A (c : cumulSpec0 typing Σ Γ pb t u A),
    cumul_size c < n -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

(** Once endpoint typing is available, the bounded form is free at every
    bound; the converse is what the size induction supplies. *)
Lemma gaps_below_of_cumul_typing {cf} {Σ : global_env_ext} :
  CumulTypingStatement Σ -> forall n, GapsBelow Σ n.
Proof.
  intros h n Γ pb t u A c _. exact (h Γ pb t u A c).
Qed.

Lemma gaps_below_le {cf} {Σ : global_env_ext} {m n} :
  m <= n -> GapsBelow Σ n -> GapsBelow Σ m.
Proof.
  intros hle h Γ pb t u A c hc.
  exact (h Γ pb t u A c (Nat.lt_le_trans _ _ _ hc hle)).
Qed.

Section Bounded.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {n : nat} (gaps : GapsBelow Σ n) (hSorts : SortCoherence Σ).

(** Two sorts of one type give a conversion between the sorts themselves,
    at the successor of the second. This is [cumul_Sort] with the two
    well-formedness side conditions read off the typings. *)
Lemma sorts_conv {Γ A s s'} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
  cumulSpec0 typing Σ Γ Conv (tSort s) (tSort s') (tSort (Sort.super s')).
Proof using wfΣ hSorts.
  intros hs hs'.
  exact (cumul_Sort typing Σ Γ Conv s s' (typing_wf_local hs)
           (typing_wf_sort wfΣ hs) (typing_wf_sort wfΣ hs')
           (hSorts Γ A s s' hs hs')).
Qed.

(** Reindex a conversion between types at another sort of its SOURCE. Both
    ends of the step are typed by the bounded hypothesis, so the coherence
    of the two sorts of the source is available, and the target comes along
    at the new sort. This is the single place where [gaps] is used. *)
Lemma cumul_step_collapse {Γ A B s s0} (c : cumulSpec0 typing Σ Γ Conv A B (tSort s0)) :
  cumul_size c < n -> Σ ;;; Γ |- A : tSort s ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) × (Σ ;;; Γ |- B : tSort s).
Proof using wfΣ gaps hSorts.
  intros hlt hA.
  destruct (gaps Γ Conv A B (tSort s0) c hlt) as [hA0 hB0].
  pose proof (hsort := type_Sort Σ Γ s (typing_wf_local hA) (typing_wf_sort wfΣ hA)).
  pose proof (cs := sorts_conv hA0 hA).
  split.
  - exact (cumul_Cumul typing Σ Γ Conv A B (tSort s0) (tSort s)
             (Sort.super s) c hsort cs).
  - exact (type_Cumul Σ Γ B (tSort s0) (tSort s) (Sort.super s) hB0 hsort cs).
Qed.

End Bounded.

(* ========================================================================== *)
(** * Sorted conversions                                                      *)
(*                                                                            *)
(*  A conversion between two types TOGETHER WITH both endpoints' typings at   *)
(*  the sort it is indexed by. This is the form to walk a typing derivation   *)
(*  in, and it is what replaces an undecorated [Chain] here.                  *)
(*                                                                            *)
(*  A [Chain], and even a [typed_cumul_path], is the wrong shape for this     *)
(*  layer. Its decoration covers TARGETS, so composing two edges at different *)
(*  sorts needs a sorting of the shared node at the second edge's sort, which *)
(*  only endpoint typing supplies. A sorted conversion carries both ends, so  *)
(*  composition needs nothing beyond sort coherence, and the edges that come  *)
(*  out of a typing derivation are sorted at both ends by BOUNDED endpoint    *)
(*  typing, which is legitimate inside the proof of the unbounded one.        *)
(* ========================================================================== *)

Definition sconv_pb {cf} (Σ : global_env_ext) (Γ : context) (pb : conv_pb)
    (A B : term) (s : sort) : Type :=
  (Σ ;;; Γ |- A : tSort s) × (Σ ;;; Γ |- B : tSort s)
  × cumulSpec0 typing Σ Γ pb A B (tSort s).

(** At [Conv], which is where the type-level reasoning lives; the comparison
    direction is kept only for the codomain of a product, where injectivity
    returns it at the ambient direction. *)
Definition sconv {cf} (Σ : global_env_ext) (Γ : context) (A B : term) (s : sort)
    : Type := sconv_pb Σ Γ Conv A B s.

Definition sconv_left {cf} {Σ : global_env_ext} {Γ A B s}
  (h : sconv Σ Γ A B s) : Σ ;;; Γ |- A : tSort s := h.1.
Definition sconv_right {cf} {Σ : global_env_ext} {Γ A B s}
  (h : sconv Σ Γ A B s) : Σ ;;; Γ |- B : tSort s := h.2.1.
Definition sconv_conv {cf} {Σ : global_env_ext} {Γ A B s}
  (h : sconv Σ Γ A B s) : cumulSpec0 typing Σ Γ Conv A B (tSort s) := h.2.2.

Section Sorted.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma sconv_refl {Γ A s} : Σ ;;; Γ |- A : tSort s -> sconv Σ Γ A A s.
Proof using Type.
  intro hA. exact (hA, (hA, cumul_Refl typing Σ Γ Conv A (tSort s) hA)).
Qed.

Lemma sconv_sym {Γ A B s} : sconv Σ Γ A B s -> sconv Σ Γ B A s.
Proof using Type.
  intros (hA & hB & c).
  exact (hB, (hA, cumul_Sym typing Σ Γ Conv A B (tSort s) c)).
Qed.

(** Reindexing is where the two sortings pay off: the shared node carries one
    at each sort, so sort coherence compares them with no endpoint typing. *)
Lemma sconv_reindex (hSorts : SortCoherence Σ) {Γ A B s s'} :
  sconv Σ Γ A B s -> Σ ;;; Γ |- A : tSort s' -> sconv Σ Γ A B s'.
Proof using wfΣ.
  intros (hA & hB & c) hA'.
  pose proof (hsort := type_Sort Σ Γ s' (typing_wf_local hA')
                         (typing_wf_sort wfΣ hA')).
  pose proof (cs := cumul_Sort typing Σ Γ Conv s s' (typing_wf_local hA)
                      (typing_wf_sort wfΣ hA) (typing_wf_sort wfΣ hA')
                      (hSorts Γ A s s' hA hA')).
  refine (hA', (_, _)).
  - exact (type_Cumul Σ Γ B (tSort s) (tSort s') (Sort.super s') hB hsort cs).
  - exact (cumul_Cumul typing Σ Γ Conv A B (tSort s) (tSort s')
             (Sort.super s') c hsort cs).
Qed.

Lemma sconv_trans (hSorts : SortCoherence Σ) {Γ A B C s s'} :
  sconv Σ Γ A B s -> sconv Σ Γ B C s' -> sconv Σ Γ A C s.
Proof using wfΣ.
  intros h1 h2.
  destruct (sconv_reindex hSorts h2 (sconv_right h1)) as (hB & hC & cBC).
  refine (sconv_left h1, (hC, _)).
  exact (cumul_Trans typing Σ Γ Conv A B C (tSort s)
           (typing_closed_context (sconv_left h1)) (sconv_conv h1) cBC).
Qed.

Lemma typing_along_sconv {Γ t A B s} :
  sconv Σ Γ A B s -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B.
Proof using Type.
  intros (_ & hB & c) ht. exact (type_Cumul Σ Γ t A B s ht hB c).
Qed.

Lemma cumul_along_sconv {Γ pb t u A B s} :
  sconv Σ Γ A B s -> cumulSpec0 typing Σ Γ pb t u A ->
  cumulSpec0 typing Σ Γ pb t u B.
Proof using Type.
  intros (_ & hB & c) htu. exact (cumul_Cumul typing Σ Γ pb t u A B s htu hB c).
Qed.

(** A sorted conversion is a one-edge decorated path, for the interfaces that
    still speak that language. The converse is not free: it is what endpoint
    typing is for. *)
Lemma typed_cumul_path_of_sconv {Γ A B s} :
  sconv Σ Γ A B s -> typed_cumul_path Σ Γ A B.
Proof using Type.
  intros (_ & hB & c). exact (tcp_cons hB c (tcp_refl B)).
Qed.

End Sorted.

(** The one edge that bounded endpoint typing produces: a [type_Cumul] step of
    a typing derivation, which is a sub-derivation and so within the bound. *)
Lemma sconv_of_step {cf : checker_flags} {Σ : global_env_ext} {m : nat}
    (gaps : GapsBelow Σ m) {Γ A B s}
    (c : cumulSpec0 typing Σ Γ Conv A B (tSort s)) :
  cumul_size c < m -> sconv Σ Γ A B s.
Proof.
  intro hlt. destruct (gaps Γ Conv A B (tSort s) c hlt) as [hA hB].
  exact (hA, (hB, c)).
Qed.
