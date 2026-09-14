(* Distributed under the terms of the MIT license. *)
(** * Injectivity and no-confusion of the TYPE constructors, as an assumption

    This file states, for the typed conversion of this branch, the analogue of

      Meven Lennon-Bertrand, "What Does It Take to Certify a Conversion
      Checker?", FSCD 2025, LIPIcs vol. 337, article 27,
      doi:10.4230/LIPIcs.FSCD.2025.27, extended version arXiv:2502.15500,

    Property 1, "Injectivity and no-confusion of type constructors", which that
    paper singles out as the property that carries the whole certification: it
    is what preservation, classification of normal forms and progress rest on,
    and it is not provable by induction, since it implies equational
    consistency.  Its statement there reads:

      Assume [T] and [T'] are convertible types in weak-head normal form, i.e.
      we have that [isTy T], [isTy T'], and [Γ ⊢ T ≅ T'].  Then one of the
      following holds:
        - [T = N = T'] or [T = U = T'];
        - [T = Πx:A.B], [T' = Πx:A'.B'], with [Γ ⊢ A' ≅ A] and
          [Γ, x:A' ⊢ B ≅ B'];
        - [T], [T'] are both neutral, and [Γ ⊢ T ≅ T' : U].
      Any other case is thus impossible (no-confusion).

    Nothing here is proved about the assumption itself: [TypeCtorInjStatement]
    is a [Definition] of a [Type], in the style of every other open statement of
    this development, and the file declares no axiom and admits nothing.  What
    IS proved is what the assumption buys and that the branch's standard
    refutation does not touch it.

    ** 1. What changes in this setting, and why

    Six things differ from the reference, and each of them is forced.

    *** The judgement is typed AND oriented

    [Γ ⊢ T ≅ T'] becomes [Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S], one instance of
    [cumulSpec0].  So "convertible types" is "related at a SORT index", and
    the comparison direction [pb] is carried through the conclusion: sorts are
    compared by [compare_sort Σ pb], a product's CODOMAIN at [pb] and its
    DOMAIN at [Conv], exactly as [cumul_Prod] of PCUICCumulativitySpec.v does.
    The reference has no cumulativity, so it can state the domain half as
    [Γ ⊢ A' ≅ A]; here the orientation of the domain half is immaterial, [Conv]
    being symmetric through [cumul_Sym], and it is written left to right to
    match the rule it inverts.

    *** [isTy] becomes [whnf] plus a sorting

    There is no [isTy] predicate on this branch.  Its role is played by [whnf]
    of Conversion/PCUICNormal.v together with a typing at a sort, and the fact
    that those two together leave exactly the four shapes below is
    [WhnfTypeShapeStatement] of Conversion/PCUICOpenStatements.v, proved in
    Conversion/PCUICWhnfTypeShape.v from [arity_reach_not_sort] and
    [no_prod_chain_to_sort].  Section 5 below shows that this file's
    assumption SUBSUMES it: [whnf_type_shape_of_inj] derives it, by reading the
    assumption at [T' := T] with [cumul_Refl] for the conversion.  So the four
    whnf shapes that are not types (a lambda, a constructor spine, a cofixpoint
    spine, a primitive) do not have to be excluded here a second time.

    *** [N] and [U] become a SORT and a general APPLIED INDUCTIVE

    This is the generalisation the title of this file's task names, and it is
    the only case where the reference's statement genuinely loses information
    when transported.  There [N] is the one inductive type of the theory: it has
    no parameters, no indices and no universe instance, so the case reads
    [T = N = T'], a SYNTACTIC equality.  Here an inductive type occurs applied,
    as [mkApps (tInd i u) args], and the two sides agree on the inductive NAME
    [i] only.  What relates the rest:

    - the universe instances, positionwise at [Conv] by
      [cmp_universe_instance (compare_universe Σ Conv)], NOT through the
      declaration's variance.  Inductive cumulativity is deliberately absent
      from [cumul_Ind], Lean's type theory (which this development targets)
      having no cumulative inductives, so [pb] is inert in this case;
    - the argument spines, by [conv_spine] of Conversion/PCUICAlgoConv.v walked
      against the DECLARED ARITY [idecl.(ind_type)@[u]].  A bare [All2] at a
      free list of types would leave each argument's type unconstrained, which
      is the defect the note at [cd_Ind] records: computed from the arity, the
      argument types are pinned by construction, and the spine ends at the
      arity's own sort.

    The universe case [T = U = T'] disappears as a separate case: a sort IS one
    of PCUIC's type formers, and with a lattice of sorts the two sides may be
    syntactically different sorts related by [compare_sort Σ pb].

    *** The neutral case is at [Conv], not at [pb]

    The reference's third case concludes [Γ ⊢ T ≅ T' : U].  Here it concludes
    [Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S], at [Conv] even when [pb] is [Cumul].
    That is a real strengthening and it is the right one: no rule of
    [cumulSpec0] introduces cumulativity slack between two NEUTRAL types.
    Slack is created by [cumul_Sort] and propagated by [cumul_Prod]'s codomain
    and by [cumul_Cumul]; a neutral is neither a sort nor a product, so
    subtyping between neutral types degenerates to conversion.  This mirrors
    [cd_ne_type] of Conversion/PCUICAlgoConv.v, whose premise is at [Conv]
    while its conclusion is at [pb].

    *** Why the index is a SORT, and not an arbitrary type

    At an arbitrary type index the statement would be FALSE, and the rule that
    refutes it is [cumul_PI]: proof irrelevance relates ANY two terms of an
    irrelevant type, so a sort and a product would be related at an irrelevant
    index with no shape agreement whatsoever.  At a SORT index the rule cannot
    fire, and precisely because of [sort_not_irrelevant] of
    Conversion/PCUICSortRelevance.v: [is_irrelevant] of [tSort S] asks the sort
    that [tSort S] itself inhabits to be [Sort.sProp], and no [Sort.super] is
    [Sort.sProp].  So the sort index is not a convenience, it is what keeps the
    statement true, and this file's statement is stated at it for the same
    reason every [cstep] of Conversion/PCUICSortRelevance.v is.

    *** The two sides are typed SEPARATELY

    Both sides carry their own sorting, [Σ ;;; Γ |- T : tSort s] and
    [Σ ;;; Γ |- T' : tSort s'], at possibly different sorts and both different
    from the index [S] of the comparison.  This is not redundancy with the
    conversion premise: [cumul_Ind] and [cumul_Construct] pin the conclusion
    type by typing the LEFT side only (see the judgement call recorded in
    section 1 of TO_REVIEW.md), so the right side's sorting is not a
    consequence of the conversion, and assuming it is what makes the statement
    applicable to both sides symmetrically.  Requiring it makes this a WEAKER
    assumption, which is the direction to err in.

    ** 2. Why the refutation this branch runs against every new hypothesis
       does not apply

    The standing refutation on this branch (section 2 of PCUICPiInjectivity.v,
    section 4 of Conversion/PCUICSortRelevance.v) is the BETA REDEX: a
    hypothesis that quantifies over the source of a conversion universally is
    refuted by taking that source to be [tApp (tLambda na A t) a], which
    [cumul_beta] connects to an arbitrary contractum while the hypothesis'
    conclusion asks the source to have a rigid shape.  It has no purchase here,
    and [beta_redex_not_whnf] of section 6 below is the machine-checked reason:
    both sides are required to be [whnf], and a beta redex is not one, its head
    being a [tLambda] under an application.  This is the same constraint that
    separates [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv] from the
    refuted [PCUICIndSpine.arity_spine_chain_app].

    ** 3. What this file does NOT state

    Only Property 1.  The reference's Corollary 2 (preservation), Corollary 3
    (types classify normal forms), Property 4 (injectivity and no-confusion at
    [N], which it observes is DIRECTLY provable from the eliminator's
    computation rule and so is not an assumption at all) and Properties 5, 7, 9
    (the neutral injectivities) are not transported here.  Property 11 (deep
    normalisation) is PCUICSN.v on this branch.

    Neither is the CHAIN form of injectivity: [chain_tProd_inj] and
    [chain_rigid_not_tProd] of PCUICTelescopeChain.v relate the two ends of a
    sequence of conversion steps whose INTERMEDIATE terms are arbitrary, and
    Property 1 says nothing about a step between two terms that are not normal.
    Getting from one to the other is weak head normalisation of the
    intermediates plus subject reduction, which is a separate piece of work;
    both chain statements are in any case already proved, in
    Conversion/PCUICChainProdInj.v.  What this assumption does give of them is
    their ONE-STEP instances, and those are proved below: [inj_tProd] of
    section 4 is [chain_tProd_inj] at one step, and [no_conf_sort_ind] and
    [no_conf_prod_ind] of section 5 are [chain_rigid_not_tProd] at one step,
    the two [rigid_concl] shapes being exactly a sort and an applied
    inductive. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICNormal PCUICAlgoConv PCUICOpenStatements.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The four ways two weak head normal TYPES may agree                   *)
(*                                                                            *)
(*  One constructor per shape of [WhnfTypeShapeStatement], carrying in each    *)
(*  case what the corresponding rule of [cumulSpec0] carries.  Reading the     *)
(*  four constructors as the possible conclusions IS the no-confusion half:    *)
(*  there is no constructor relating two different shapes.                     *)
(* ========================================================================== *)

Inductive type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=

(** Two sorts, related by [compare_sort] at the comparison direction.  This is
    [cumul_Sort]'s premise set, and it subsumes the reference's [T = U = T']:
    PCUIC has a lattice of sorts where the reference has one universe per
    level, so the two sides need not be syntactically equal. *)
| tca_Sort : forall s s',
    wf_sort Σ s -> wf_sort Σ s' ->
    compare_sort Σ pb s s' ->
    type_ctor_agree Σ Γ pb (tSort s) (tSort s')

(** Two products.  Domains at [Conv] and codomains at [pb], in the codomain's
    own context, which is [cumul_Prod] read backwards.  The binder annotations
    agree, which the reference does not have to say, its binders being
    anonymous de Bruijn. *)
| tca_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2 ->
    type_ctor_agree Σ Γ pb (tProd na a b) (tProd na' a' b')

(** Two applications of the SAME inductive.  This is the case the reference
    states as [T = N = T'], generalised to an inductive with parameters,
    indices and a universe instance: the name [i] is shared, the instances are
    compared positionwise at [Conv] as in [cumul_Ind], and the two argument
    spines are walked together against the declared arity, so that each
    argument is compared at the type the arity gives it. *)
| tca_Ind : forall i u u' args args' s mdecl idecl,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    type_ctor_agree Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args')

(** Two neutrals, related at [Conv] whatever [pb] is: see the header on why
    cumulativity between neutral types degenerates to conversion.  The sort
    index of that comparison is existential, as it is in [cd_ne_type]. *)
| tca_ne : forall T T' S,
    whne Σ Γ T -> whne Σ Γ T' ->
    Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S ->
    type_ctor_agree Σ Γ pb T T'.

Arguments tca_Sort {cf Σ Γ pb}.
Arguments tca_Prod {cf Σ Γ pb}.
Arguments tca_Ind {cf Σ Γ pb}.
Arguments tca_ne {cf Σ Γ pb}.

(* ========================================================================== *)
(** * 2. The assumption                                                       *)
(* ========================================================================== *)

(** Property 1 of the reference, in the vocabulary of this branch.

    Every variable of the conclusion is pinned by a premise, [T] and [T'] by
    their sortings and by the conversion, [pb] and [S] by the conversion.  The
    statement is NOT refutable by the beta redex of this branch's standing
    refutation ([beta_redex_not_whnf], section 6), and it is stated at a SORT
    index so that [cumul_PI] cannot fire (header, section 1). *)
Definition TypeCtorInjStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ pb T T' s s' S,
    whnf Σ Γ T -> whnf Σ Γ T' ->
    Σ ;;; Γ |- T : tSort s ->
    Σ ;;; Γ |- T' : tSort s' ->
    Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S ->
    type_ctor_agree Σ Γ pb T T'.

(* ========================================================================== *)
(** * 3. Inverting the agreement                                              *)
(*                                                                            *)
(*  One lemma, from which every no-confusion and every injectivity fact below  *)
(*  is a discrimination on the two shape equations.  Stated with the two sides *)
(*  left as variables, so that it needs no dependent elimination.              *)
(* ========================================================================== *)

Section Inversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma type_ctor_agree_inv {Γ pb T T'} (h : type_ctor_agree Σ Γ pb T T') :
  ((∑ s s', (T = tSort s) × (T' = tSort s') × compare_sort Σ pb s s')
   + (∑ na na' a a' b b',
        (T = tProd na a b) × (T' = tProd na' a' b') × eq_binder_annot na na'
        × (∑ s1, Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1)
        × (∑ s2, Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2)))
  + ((∑ i u u' args args',
        (T = mkApps (tInd i u) args) × (T' = mkApps (tInd i u') args')
        × cmp_universe_instance (compare_universe Σ Conv) u u'
        × (∑ mdecl idecl s,
             declared_inductive Σ i mdecl idecl
             × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ)
                 Γ (idecl.(ind_type)@[u]) args args' (tSort s)))
     + (whne Σ Γ T × whne Σ Γ T'
        × (∑ S, Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S))).
Proof using Type.
  destruct h as [s s' ws ws' cs
                |na na' a a' b b' s1 s2 ea ha hb
                |i u u' args args' s mdecl idecl hd cu cu' cmp sp
                |T0 T0' S hne hne' hc].
  - left. left. exists s, s'. split; [reflexivity|]. split; [reflexivity|].
    exact cs.
  - left. right. exists na, na', a, a', b, b'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact ea|].
    split; [exists s1; exact ha|]. exists s2. exact hb.
  - right. left. exists i, u, u', args, args'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact cmp|].
    exists mdecl, idecl, s. split; [exact hd|]. exact sp.
  - right. right. split; [exact hne|]. split; [exact hne'|].
    exists S. exact hc.
Qed.

(** The LEFT shape alone, which is the form [WhnfTypeShapeStatement] takes. *)
Lemma type_ctor_agree_shape {Γ pb T T'} :
  type_ctor_agree Σ Γ pb T T' ->
  ((∑ s0, T = tSort s0) + (∑ na A0 B0, T = tProd na A0 B0))
  + ((∑ i univ args, T = mkApps (tInd i univ) args) + whne Σ Γ T).
Proof using Type.
  destruct 1 as [s s' ? ? ?|na na' a a' b b' s1 s2 ? ? ?
                |i u u' args args' s mdecl idecl ? ? ? ? ?|T0 T0' S hne ? ?].
  - left. left. exists s. reflexivity.
  - left. right. exists na, a, b. reflexivity.
  - right. left. exists i, u, args. reflexivity.
  - right. right. exact hne.
Qed.

(** The two syntactic discriminations the shape equations need, beyond
    [discriminate]: an applied inductive is an application as soon as its spine
    is non-empty, so the equations against it go through [mkApps_nisApp]. *)
Lemma tSort_not_mkApps_tInd {s i u args} :
  tSort s = mkApps (tInd i u) args -> False.
Proof using Type.
  intro e. destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]. discriminate e'.
Qed.

Lemma tProd_not_mkApps_tInd {na a b i u args} :
  tProd na a b = mkApps (tInd i u) args -> False.
Proof using Type.
  intro e. destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]. discriminate e'.
Qed.

End Inversion.

(* ========================================================================== *)
(** * 4. Injectivity                                                          *)
(*                                                                            *)
(*  The positive half of the property: when the two sides DO have the same     *)
(*  head, the components are related.                                          *)
(* ========================================================================== *)

Section Injectivity.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : TypeCtorInjStatement Σ).

(** Injectivity of [tProd], on the domain and on the codomain.  This is the
    reference's second case, and the ONE-STEP instance of [chain_tProd_inj] of
    PCUICTelescopeChain.v. *)
Lemma inj_tProd {Γ pb na na' a a' b b' s s' S} :
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- tProd na' a' b' : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] tProd na' a' b' : tSort S ->
  eq_binder_annot na na'
  × (∑ s1, Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1)
  × (∑ s2, Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2).
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tProd Σ Γ na a b)
                    (whnf_tProd Σ Γ na' a' b') h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s0 [s1 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e [e' [ea [hd hcod]]]]]]]]]].
    noconf e. noconf e'. split; [exact ea|]. split; [exact hd|]. exact hcod.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne _]. exfalso. exact (whne_tProd_False hne).
Qed.

(** Injectivity at a sort: the reference's first case at [U], here with the
    sorts only related and not equal, cumulativity being present. *)
Lemma inj_tSort {Γ pb s0 s1 s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tSort s1 : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] tSort s1 : tSort S ->
  compare_sort Σ pb s0 s1.
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tSort Σ Γ s0) (whnf_tSort Σ Γ s1)
                    h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s2 [s3 [e [e' cs]]]]. noconf e. noconf e'. exact cs.
  - destruct H as [na [na' [a [a' [b [b' [e _]]]]]]]. discriminate e.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exfalso. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exfalso. exact (whne_tSort_False hne).
Qed.

(** Injectivity at an applied inductive: the generalisation of the reference's
    [T = N = T'] to an inductive with parameters, indices and a universe
    instance.  The inductive NAME is shared; what replaces syntactic equality
    of the rest is the positionwise comparison of the instances and the spine
    walked against the declared arity. *)
Lemma inj_tInd {Γ pb i i' u u' args args' s s' S} :
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i' u') args' : tSort s' ->
  Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤S[pb] mkApps (tInd i' u') args' : tSort S ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) u u'
  × (∑ mdecl idecl s0,
       declared_inductive Σ i mdecl idecl
       × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ)
           Γ (idecl.(ind_type)@[u]) args args' (tSort s0)).
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tInd Σ Γ i u args)
                    (whnf_tInd Σ Γ i' u' args') h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s2 [s3 [e _]]]. exfalso. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na [na' [a [a' [b [b' [e _]]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [e [e' [cmp rest]]]]]]]].
    destruct (mkApps_eq_inj (eq_sym e) eq_refl eq_refl) as [ej el].
    destruct (mkApps_eq_inj (eq_sym e') eq_refl eq_refl) as [ej' el'].
    noconf ej. noconf ej'. subst l l'.
    split; [reflexivity|]. split; [exact cmp|]. exact rest.
  - destruct H as [hne _]. exfalso. exact (whne_tInd_False hne).
Qed.

End Injectivity.

(* ========================================================================== *)
(** * 5. No-confusion, and what it subsumes                                   *)
(* ========================================================================== *)

Section NoConfusion.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : TypeCtorInjStatement Σ).

(** The no-confusion half in one statement: two convertible weak head normal
    types have the SAME shape, among the four that a type may have.  Every
    individual "an [X] is not a [Y]" below is a discrimination on this. *)
Lemma conv_type_same_head {Γ pb T T' s s' S} :
  whnf Σ Γ T -> whnf Σ Γ T' ->
  Σ ;;; Γ |- T : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S ->
  ((∑ s0 s1, (T = tSort s0) × (T' = tSort s1))
   + (∑ na na' a a' b b', (T = tProd na a b) × (T' = tProd na' a' b')))
  + ((∑ i u u' args args',
        (T = mkApps (tInd i u) args) × (T' = mkApps (tInd i u') args'))
     + (whne Σ Γ T × whne Σ Γ T')).
Proof using hInj.
  intros w w' h1 h2 hc.
  destruct (type_ctor_agree_inv (hInj Γ pb T T' s s' S w w' h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s0 [s1 [e [e' _]]]]. left. left. exists s0, s1. now split.
  - destruct H as [na [na' [a [a' [b [b' [e [e' _]]]]]]]].
    left. right. exists na, na', a, a', b, b'. now split.
  - destruct H as [i [u [u' [args [args' [e [e' _]]]]]]].
    right. left. exists i, u, u', args, args'. now split.
  - destruct H as [hne [hne' _]]. right. right. now split.
Qed.

(** A sort is not a product. *)
Lemma no_conf_sort_prod {Γ pb s0 na a b s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tProd na a b : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] tProd na a b : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_tProd Σ Γ na a b)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tSort_False hne).
Qed.

(** A sort is not an applied inductive. *)
Lemma no_conf_sort_ind {Γ pb s0 i u args s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] mkApps (tInd i u) args : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_tInd Σ Γ i u args)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tSort_False hne).
Qed.

(** A product is not an applied inductive.  With [no_conf_sort_ind] this is
    [chain_rigid_not_tProd] of PCUICTelescopeChain.v read at one step, the two
    [rigid_concl] shapes being exactly a sort and an applied inductive. *)
Lemma no_conf_prod_ind {Γ pb na a b i u args s s' S} :
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] mkApps (tInd i u) args : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tProd Σ Γ na a b) (whnf_tInd Σ Γ i u args)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [_ e]]]]]]].
    exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tProd_False hne).
Qed.

(** A type with a canonical head is not convertible to a NEUTRAL one.  This is
    the half of no-confusion that the reference's Corollary 3, classification
    of normal forms, is proved from. *)
Lemma no_conf_sort_ne {Γ pb s0 T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. subst T'. exact (whne_tSort_False hne).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne0 _]. exact (whne_tSort_False hne0).
Qed.

Lemma no_conf_prod_ne {Γ pb na a b T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tProd Σ Γ na a b) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [_ e]]]]]]].
    subst T'. exact (whne_tProd_False hne).
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne0 _]. exact (whne_tProd_False hne0).
Qed.

Lemma no_conf_ind_ne {Γ pb i u args T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tInd Σ Γ i u args) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]].
    exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [_ e]]]]]]. subst T'.
    exact (whne_tInd_False hne).
  - destruct H as [hne0 _]. exact (whne_tInd_False hne0).
Qed.

(** ** What the assumption subsumes

    [WhnfTypeShapeStatement] of Conversion/PCUICOpenStatements.v, which
    Conversion/PCUICWhnfTypeShape.v derives from [arity_reach_not_sort] and
    [no_prod_chain_to_sort], is the REFLEXIVE instance of this assumption: read
    it at [T' := T] with [cumul_Refl] supplying the conversion, and the four
    constructors of [type_ctor_agree] give the four shapes directly.

    So a consumer that assumes Property 1 does not have to assume the shape
    statement as well, and the two residues the shape statement reduces to are
    subsumed by it, not additional to it. *)
Theorem whnf_type_shape_of_inj : WhnfTypeShapeStatement Σ.
Proof using hInj.
  intros Γ A s w hA.
  exact (type_ctor_agree_shape
           (hInj Γ Conv A A s s s w w hA hA
                 (@cumul_Refl _ typing Σ Γ Conv A (tSort s) hA))).
Qed.

End NoConfusion.

(* ========================================================================== *)
(** * 6. The standing refutation of this branch does not apply                *)
(*                                                                            *)
(*  Every hypothesis added on this branch is run against the beta redex of     *)
(*  section 2 of PCUICPiInjectivity.v, which refutes any statement whose       *)
(*  source is universally quantified: [cumul_beta] connects an arbitrary redex *)
(*  to an arbitrary contractum, so the source cannot be assumed rigid.  Here   *)
(*  the source is required to be a weak head normal form, and a redex is not   *)
(*  one.  The head of [tApp (tLambda na A t) a] is the lambda, and a normal    *)
(*  form whose head is a lambda IS that lambda ([whnf_tLambda_inv]), which an  *)
(*  application is not.                                                        *)
(* ========================================================================== *)

Section NotRefutable.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma beta_redex_not_whnf {Γ na A t a} :
  whnf Σ Γ (tApp (tLambda na A t) a) -> False.
Proof using Type.
  intro w.
  pose proof (e := whnf_tLambda_inv (na := na) (A := A) (b := t) w eq_refl).
  discriminate e.
Qed.

End NotRefutable.
