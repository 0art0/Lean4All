(* Distributed under the terms of the MIT license. *)
(** * [relevance_exclusive], from uniqueness of types and Property 1

    [Conversion/PCUICNormalLegacy.relevance_exclusive] says that a term does
    not have both a relevant and an irrelevant type.  It is the last statement
    of the relevance layer that the branch assumes outright, and the header of
    the file that states it calls it half of relevance uniqueness.

    It is not independent.  This file proves it from two things the
    development already names:

    - UNIQUENESS OF TYPES, [Conversion/PCUICNormalComplete.DeepTypeAgree]: two
      convertible terms have convertible types.  That file assumes it for deep
      comparison completeness and calls it the standard principality theorem.
      Read at [t = u = a] and the reflexive conversion, it says that any two
      types of one term are convertible AT A SORT.

    - PROPERTY 1, [PCUICInjectivity.TypeCtorInjStatement], through
      [sort_chain_leq_of_inj]: a conversion chain out of a sort ends at a sort
      and accumulates a [compare_sort], and [compare_sort] preserves relevance.

    The two meet as follows.  Uniqueness of types turns [a : T] and [a : T']
    into one sort [S] at which both [T] and [T'] are typed, by
    [cumulSpec0_typing].  What is then needed is that the relevance of the
    sort a TYPE inhabits does not depend on the derivation, which is
    [RelSortUniqueStatement] of Conversion/PCUICOpenStatements.v, and that is
    the same two inputs again: uniqueness of types joins the two sortings of
    one type into a chain between the two sorts, and Property 1 reads the
    relevance off that chain.

    So this file also closes [RelSortUniqueStatement] itself, which
    Conversion/PCUICAlgoConvType.v assumes as [hRelUniq], and
    [Conversion/PCUICSortRelevance.chain_sorts_statement] together with
    [Conversion/PCUICTypeShape.chain_sorts_unique], neither of which needs
    uniqueness of types: they are Property 1 alone. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICCumulativitySpec PCUICTyping PCUICCumulTyping
     PCUICAlgoConv PCUICNormalLegacy PCUICOpenStatements PCUICSortRelevance
     PCUICTypeShape PCUICWhnfTypeShape PCUICNormalComplete PCUICIndSpine
     PCUICInjectivity.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * 1. Chains, reversed, and chains out of a sort                           *)
(*                                                                            *)
(*  [Chain] is the reflexive transitive closure of [cstep], one [cumulSpec0]  *)
(*  step at a sort index.  [cumul_Sym] makes each step reversible, so the     *)
(*  closure is symmetric; and a chain whose source is a sort is the           *)
(*  [sort_chain] of Conversion/PCUICWhnfTypeShape.v, which is the form        *)
(*  Property 1 is already stated against.                                     *)
(* ========================================================================== *)

Section Chains.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma cstep_sym {Γ X Y} : cstep Σ Γ X Y -> cstep Σ Γ Y X.
Proof.
  intros [s h]. exists s. exact (cumul_Sym typing Σ Γ Conv X Y (tSort s) h).
Qed.

Lemma chain_sym {Γ X Y} : Chain Σ Γ X Y -> Chain Σ Γ Y X.
Proof.
  induction 1 as [X|X Y Z st ch IH].
  - apply chain_nil.
  - exact (chain_snoc IH (cstep_sym st)).
Qed.

(** A chain extends a [sort_chain] on the right. *)
Lemma sort_chain_chain {Γ a X Y} :
  sort_chain Σ Γ a X -> Chain Σ Γ X Y -> sort_chain Σ Γ a Y.
Proof.
  intros sc ch. induction ch as [X|X Y Z [s st] ch IH] in a, sc |- *.
  - exact sc.
  - exact (IH a (sc_conv Σ Γ a X Y s sc st)).
Qed.

Lemma chain_sort_chain {Γ a Y} : Chain Σ Γ (tSort a) Y -> sort_chain Σ Γ a Y.
Proof. exact (sort_chain_chain (sc_base Σ Γ a)). Qed.

End Chains.

(* ========================================================================== *)
(** * 2. What Property 1 alone gives                                          *)
(*                                                                            *)
(*  The relevance of a sort is invariant along a chain, whatever the chain    *)
(*  passes through.                                                           *)
(* ========================================================================== *)

Section FromProperty1.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** [chain_sorts_statement] of Conversion/PCUICSortRelevance.v, which section 8
    of that file leaves open: a chain between two sorts preserves relevance.
    [sort_chain_leq_of_inj] turns the chain into a [compare_sort], and
    [compare_sort_relevance] reads the relevance off it. *)
Theorem chain_sorts_of_inj : chain_sorts_statement Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ a b ch.
  exact (compare_sort_relevance Σ Conv a b
           (sort_chain_leq_of_inj hTest hInj hO2 hWhnf gaps Γ a b
              (chain_sort_chain ch))).
Qed.

(** [chain_sorts_unique] of Conversion/PCUICTypeShape.v, the strengthening
    with an arbitrary source: reversing the first chain and composing gives a
    chain between the two sorts. *)
Theorem chain_sorts_unique_of_inj : chain_sorts_unique Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ X s s' ch ch'.
  exact (chain_sorts_of_inj Γ s s' (chain_trans (chain_sym ch) ch')).
Qed.

End FromProperty1.

(* ========================================================================== *)
(** * 3. And what uniqueness of types adds                                    *)
(* ========================================================================== *)

Section FromAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context (hAg : DeepTypeAgree Σ).

(** [sort_types_join] of Conversion/PCUICTypeShape.v, which that file proves
    only at a [tSort] and a [tRel] subject.  Uniqueness of types gives it at
    every subject, and gives it in the sharpest form: the join is one of the
    two sorts, the chain to it being empty. *)
Theorem sort_types_join_of_agree : sort_types_join Σ.
Proof using hAg.
  intros Γ A s s' h h'.
  destruct (hAg Γ A A (tSort s) (tSort s') (tSort s) h h'
              (cumul_Refl typing Σ Γ Conv A (tSort s) h)) as [S hc].
  exists (tSort s). split.
  - apply chain_nil.
  - exact (chain_cons (existT _ S hc) (chain_nil Σ Γ (tSort s'))).
Qed.

(** The relevance of the sort a TYPE inhabits does not depend on the
    derivation. *)
Theorem sort_relevance_of_type {Γ A s s'} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
  relevance_of_sort s = relevance_of_sort s'.
Proof using wfΣ hTest hInj hO2 hWhnf gaps hAg.
  intros h h'.
  destruct (sort_types_join_of_agree Γ A s s' h h') as [T0 [ch ch']].
  exact (chain_sorts_unique_of_inj hTest hInj hO2 hWhnf gaps Γ T0 s s' ch ch').
Qed.

(** [RelSortUniqueStatement] of Conversion/PCUICOpenStatements.v, which
    Conversion/PCUICAlgoConvType.v assumes as [hRelUniq]. *)
Theorem rel_sort_unique_of_agree : RelSortUniqueStatement Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps hAg.
  intros Γ A s s' h h' hr.
  rewrite -(sort_relevance_of_type h h'). exact hr.
Qed.

(** [relevance_exclusive] of Conversion/PCUICNormalLegacy.v.

    Uniqueness of types, read at the reflexive conversion of [a] with itself,
    puts the two types at ONE sort [S]; [cumulSpec0_typing] hands back the two
    sortings at it; and the relevance of each of the given sorts is then the
    relevance of [S]. *)
Theorem relevance_exclusive_of_agree : relevance_exclusive Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps hAg.
  intros Γ a T T' ha ha' [s [hT hrel]] [s' [hT' hirrel]].
  destruct (hAg Γ a a T T' T ha ha'
              (cumul_Refl typing Σ Γ Conv a T ha)) as [S hc].
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv T T' (tSort S) hc)
    as [hTS hT'S].
  pose proof (e := sort_relevance_of_type hT hTS).
  pose proof (e' := sort_relevance_of_type hT' hT'S).
  congruence.
Qed.

End FromAgreement.

(* ========================================================================== *)
(** * 4. The fixpoint relevance certificate, with its last input discharged   *)
(*                                                                            *)
(*  Section 18 of PCUICInjectivity.v left [fix_relevance_certificate]         *)
(*  resting on [relevance_exclusive] alone, beyond the global residues.  That *)
(*  input is uniqueness of types, which PCUICTypeJoin.v proves.               *)
(* ========================================================================== *)

Section FixRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context (hAg : DeepTypeAgree Σ).

Theorem fix_relevance_certificate_of_agree : fix_relevance_certificate Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps hAg.
  exact (fix_relevance_certificate_closed hTest hInj hO2 hWhnf gaps
           (relevance_exclusive_of_agree hTest hInj hO2 hWhnf gaps hAg)).
Qed.

End FixRelevance.
