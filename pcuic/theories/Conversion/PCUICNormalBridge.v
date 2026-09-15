(* Distributed under the terms of the MIT license. *)
(** * The two weak head presentations, related rule by rule

    `PCUICSN.v` records that no implication has been established between
    [PCUICSN.NormalizationIn], the accessibility assumption the legacy
    development rests on, and [PCUICNormal.DeepNormalizationIn], the existence
    assumption the deep presentation rests on.  This file says why the question
    is not simply open but has a shape, and it locates the obstruction exactly.

    ** What the two assumptions assert

    [NormalizationIn] asserts [Acc (cored Σ Γ) t] for every well typed [t],
    which is STRONG normalisation of [red1].  [DeepNormalizationIn] asserts
    that a deep normal form EXISTS, as data, for every well typed type and
    term: it is a weak statement in that direction (it does not forbid an
    infinite reduction sequence) and a strong one in another (the normal form
    is deep, and its derivation carries typing and conversion witnesses that
    [Acc] does not).  So neither is a weakening of the other on its face.

    ** Why that is not the real obstruction

    The real one is that the two assumptions are about DIFFERENT weak head
    relations.  [PCUICNormal.normal_derivation] is one inductive indexed by a
    [normalization_judgment], and its [nj_step], [nj_whne] and [nj_whnf]
    fragment is a second presentation of what
    Conversion/PCUICNormalLegacy.v presents as [whred1], [whne] and [whnf].
    The two are close but not the same, and [normal_derivation_legacy] below
    measures the gap: of the thirty two rules of that fragment, TWENTY EIGHT
    map onto their legacy counterpart by [econstructor], and four do not.
    Those four are named here as [legacy_iota_irrel], [legacy_whne_fix_irrel],
    [legacy_whne_case_irrel] and [legacy_whne_case_empty].

    ** The four, and what they say

    All four point the same way: the NEW relation derives strictly more.

    - [dn_iota_irrel] fires when the two deep type normal forms of the
      irrelevant case data are EQUAL, [normal_form_eqb Σ nl nr = true].  The
      legacy [wh_iota_irrel] fires on a CONSTRUCTOR SPINE with its declared
      data.  These are different side conditions, and the new one is the new
      operational test that deep-normalization.md describes; identifying them
      is the equi-normalization theorem that note defers.
    - [dn_whne_fix_irrel] asks only that the recursive argument have an
      irrelevant type.  The legacy [whne_tFix_irrel] asks in addition that it
      be a weak head normal form.  So the new rule has strictly weaker
      premises.
    - [dn_whne_case_irrel] makes a case NEUTRAL when the same deep test
      answers [false].  The legacy [whne_tCase] can only do so when the
      SCRUTINEE is neutral, and under the new rule's premises it need not be.
    - [dn_whne_case_empty] makes a case on an empty inductive at an irrelevant
      type neutral.  The legacy relation has no rule of that shape at all.

    ** The consequence for the two assumptions

    A weak head normal form produced by [DeepNormalizationIn] is a
    [PCUICNormal.whnf] and need NOT be a [PCUICNormalLegacy.whnf], by the last
    two of the four.  So [DeepNormalizationIn] does not imply the legacy
    [WhnfOfStatement] by embedding, and the migration of the legacy consumers
    is not a renaming: the predicate they are stated over has changed.

    The other direction does not hold unconditionally either, and for a
    different and milder reason: the new rules carry TYPING premises that the
    legacy ones do not ([dn_whne_case] carries the scrutinee's type where
    [whne_tCase] carries nothing), so a legacy derivation embeds only when the
    typing data is supplied alongside.

    ** What IS worth having, and is not proved here

    [dn_red_type] is the one place where the deep presentation gives more than
    a normal form: it packages the weak head reduction, the [whnf] AND the
    conversion [cumulSpec0 typing Σ Γ Conv A A' (tSort s)].  So
    [DeepNormalizationIn] delivers, in one assumption, what the legacy side
    gets from [NormalizationIn], the five progress residues of
    Conversion/PCUICNoBlock.v and (O2) together.  Stating that as
    [WhnfOfStatement] over the NEW [whnf] and proving it from the class is a
    short step, and it is the step that would let the twelve statements of
    PCUICInjectivity.v move off the legacy presentation.  It is not taken
    here.

    Nothing is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICNormalLegacy PCUICNormal.

Set Default Goal Selector "!".

(** The legacy reading of a judgment of the new presentation, on the weak head
    fragment, and the unit type elsewhere: the motive [normalization_boundary]
    of Conversion/PCUICNormal.v already uses. *)
Definition legacy_of {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => PCUICNormalLegacy.whred1 Σ Γ t u
  | nj_whne Γ t => PCUICNormalLegacy.whne Σ Γ t
  | nj_whnf Γ t => PCUICNormalLegacy.whnf Σ Γ t
  | _ => unit
  end.

Section Bridge.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** ** The four rules that do not embed *)

Definition legacy_iota_irrel : Type :=
  forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = true ->
    PCUICNormalLegacy.whred1 Σ Γ (tCase ci p c brs) (ic_reduct d).

Definition legacy_whne_fix_irrel : Type :=
  forall Γ mfix idx args narg fn a Targ,
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    Σ ;;; Γ |- a : Targ ->
    is_irrelevant typing Σ Γ Targ ->
    PCUICNormalLegacy.whne Σ Γ (mkApps (tFix mfix idx) args).

Definition legacy_whne_case_irrel : Type :=
  forall Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
    normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = false ->
    PCUICNormalLegacy.whne Σ Γ (tCase ci p c brs).

Definition legacy_whne_case_empty : Type :=
  forall Γ ci p c mdecl idecl indices,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    PCUICNormalLegacy.whne Σ Γ (tCase ci p c []).

(** ** And the twenty eight that do

    One induction over the whole of [normal_derivation], with the motive above
    returning [unit] outside the weak head fragment, so the sixty odd rules of
    the deep layers cost one [exact tt] each. *)
Theorem normal_derivation_legacy
  (h1 : legacy_iota_irrel) (h2 : legacy_whne_fix_irrel)
  (h3 : legacy_whne_case_irrel) (h4 : legacy_whne_case_empty) {j} :
  normal_derivation Σ j -> legacy_of Σ j.
Proof using Type.
  induction 1; cbn in *; try exact tt.
  all: try solve [econstructor; eauto].
  - eapply h1; eassumption.
  - eapply h2; eassumption.
  - eapply h3; eassumption.
  - eapply h4; eassumption.
Qed.

End Bridge.
