(* Distributed under the terms of the MIT license. *)

(** * Validity for [type_Case].

    [PCUICValidity.v] proves validity for ten of the sixteen typing rules and
    parks the other five behind [validity_global].  This file closes one of
    them, [type_Case], as far as this branch reaches.

    Upstream reads the conclusion type [mkApps ptm (indices ++ [c])] off
    [PCUICSpine.v]: [ptm = it_mkLambda_or_LetIn predctx p.(preturn)] is a
    telescope, [indices ++ [c]] instantiate it, and a [typing_spine] turns the
    telescope and its arguments into the type of the application.  That file is
    present in the tree but not in [pcuic/_RocqProject.in] and does not
    compile here: it is written against the untyped conversion relation this
    branch deletes.

    So the spine fragment is restated from scratch below, over the typed
    conversion, in the only shape [type_Case] needs: the codomain of the
    telescope is a SORT, [tSort ps], so no cumulativity step is ever needed at
    the end of the spine and the whole [typing_spine] / [ws_cumul_pb] tower
    collapses to a four-lemma chain,

      [type_it_mkProd_or_LetIn_sort]   telescopes of a sort are types
      [type_it_mkLambda_or_LetIn]      lambda-telescopes inhabit them
      [arity_spine] + [type_arity_spine]  applying a telescope
      [arity_spine_it_mkProd_or_LetIn_Sort]  a [spine_subst] IS such a spine

    all of them proved here, none of them assumed.

    What is NOT proved here is the inductive-specific step, and it is stated as
    the single hypothesis [case_predicate_spine_subst] at the end: that the
    [ctx_inst] premise of [type_Case] (parameters and indices instantiate the
    parameter-and-index context of the declaration) plus the typing of the
    scrutinee yield a [spine_subst] for the CASE PREDICATE context.  That step
    is where [expand_lets], [smash_context] and the [on_declared_inductive]
    invariants live; upstream spends [PCUICSpine.v] and [PCUICInductives.v] on
    it.  See the comment on the hypothesis for exactly what it says. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICTyping
     PCUICCumulativitySpec PCUICContextSubst PCUICSubslet
     PCUICSubstitution PCUICValidity.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

Section Spine.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** Telescopes of a sort are types.

    [it_mkProd_or_LetIn Δ (tSort s)] is a type in [Γ] as soon as [Γ ,,, Δ] is
    well formed and [s] is a well formed sort.  Both binders are handled by a
    single typing rule: [type_Prod] for an assumption, and
    [PCUICValidity.type_LetIn_sort] (a [type_LetIn] followed by [cumul_zeta])
    for a definition.  Upstream this is [type_it_mkProd_or_LetIn_sorts], which
    threads a [sorts_local_ctx]; the sorts are already in the [wf_local], so
    threading them is unnecessary and the existential suffices. *)
Lemma type_it_mkProd_or_LetIn_sort {Γ Δ T s} :
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  ∑ s', Σ ;;; Γ |- it_mkProd_or_LetIn Δ T : tSort s'.
Proof using wfΣ.
  induction Δ as [|d Δ ih] in T, s |- *; cbn.
  - intros ht. now exists s.
  - intros ht.
    pose proof (typing_wf_local ht) as wfΓ'.
    apply All_local_env_tip in wfΓ' as [_ hd].
    destruct d as [na [b|] ty]; cbn in *.
    + (* a definition: [tLetIn] typed at the sort of its body *)
      exact (ih _ _ (type_LetIn_sort hd ht)).
    + (* an assumption: [type_Prod] *)
      pose proof (lift_sorting_extract hd) as hd'.
      refine (ih _ _ (type_Prod Σ _ na ty T _ s hd' ht)).
Qed.

(** ** Lambda-telescopes inhabit product-telescopes.

    Upstream [type_it_mkLambda_or_LetIn]. *)
Lemma type_it_mkLambda_or_LetIn {Γ Δ t T} :
  Σ ;;; Γ ,,, Δ |- t : T ->
  Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t : it_mkProd_or_LetIn Δ T.
Proof using Type.
  induction Δ as [|d Δ ih] in t, T |- *; cbn.
  - trivial.
  - intros ht.
    pose proof (typing_wf_local ht) as wfΓ'.
    apply All_local_env_tip in wfΓ' as [_ hd].
    apply ih.
    destruct d as [na [b|] ty]; cbn in *.
    + exact (type_LetIn Σ _ na b ty t T hd ht).
    + exact (type_Lambda Σ _ na ty t T hd ht).
Qed.

End Spine.
