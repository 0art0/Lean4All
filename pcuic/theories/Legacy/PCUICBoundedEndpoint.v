(* Distributed under the terms of the MIT license. *)
(** Endpoint typing and cumulative conversion bounded by derivation size. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICOpenStatementsCore
  PCUICCumulTypingCore PCUICValidity PCUICValidityFull PCUICWfUniverses
  PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormal PCUICDeepTypeJoin.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(** Use smaller conversion derivations as endpoint-typing induction hypotheses. *)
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
Context (hSorts : SortCoherence Σ).
Context {n : nat} (gaps : GapsBelow Σ n).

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

(** [sconv] and [sconv_pb] are defined in Conversion/PCUICNormalInjectivity.v,
    beside the injectivity assumption stated with them, since every layer of
    the development is downstream of that file. What is here is their
    algebra. *)

Section Sorted.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ).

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
Lemma sconv_reindex {Γ A B s s'} :
  sconv Σ Γ A B s -> Σ ;;; Γ |- A : tSort s' -> sconv Σ Γ A B s'.
Proof using wfΣ hSorts.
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

Lemma sconv_trans {Γ A B C s s'} :
  sconv Σ Γ A B s -> sconv Σ Γ B C s' -> sconv Σ Γ A C s.
Proof using wfΣ hSorts.
  intros h1 h2.
  destruct (sconv_reindex h2 (sconv_right h1)) as (hB & hC & cBC).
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
