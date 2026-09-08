(* Distributed under the terms of the MIT license. *)

(** * Type-directed algorithmic conversion for PCUIC

    ------------------------------------------------------------------------
    DESIGN NOTE
    ------------------------------------------------------------------------

    The goal is to split the declarative [cumulSpec0] of
    PCUICCumulativitySpec.v into

      (a) reduction, keeping only the genuine reduction rules (beta, zeta,
          rel, iota, fix, cofix, delta, proj), i.e. exactly the [red1] of
          PCUICReduction.v as it already stands on this branch, and

      (b) a structural comparison that absorbs the two extensionality
          principles, eta for functions and eta for records, together with
          proof irrelevance.

    The comparison must be type-directed: nothing in the syntax of [t] and [u]
    says when to eta-expand or when to accept by irrelevance.  The shape
    followed here is that of logrel-mltt's Definition/Conversion.agda,
    transposed to PCUIC and extended with cumulativity.

    ------------------------------------------------------------------------
    1.  Why the untyped comparison cannot be the fallback
    ------------------------------------------------------------------------

    The cheap design would be

        compare_term_typed Σ Γ pb T t u :=
          | irrelevant T      -> anything well typed
          | T = tProd na A B  -> compare the eta-expansions
          | otherwise         -> compare_term Σ Σ pb t u

    with [compare_term] the existing untyped [eq_term_upto_univ_napp].  It is
    incomplete, and the counterexample is one node deep.  At a rigid inductive
    type, say [list (nat -> nat)], compare

        mkApps (tConstruct list 1 u) [nat->nat ; g            ; l ]
        mkApps (tConstruct list 1 u) [nat->nat ; fun x => g x ; l'] .

    The type is neither a product nor irrelevant, so the third branch fires
    and hands both sides to the untyped comparison, which compares the
    arguments [g] and [fun x => g x] untypedly and fails.  The declarative
    relation relates them: [cumul_Construct] on the spine, then [cumul_η_fun]
    on that one argument.  Eta at a subterm is visible only if the recursive
    call at that subterm knows the subterm's type.

    So the structural layer itself has to be typed.  [eq_term_upto_univ_napp]
    is therefore neither extended nor wrapped.  It is SUPERSEDED as a
    comparison, and kept for two other jobs: it supplies the universe-level
    ingredients [cmp_universe_instance], [cmp_global_instance],
    [compare_sort], reused verbatim here; and it remains the untyped
    approximation, with 'the typed comparison contains the untyped one on
    well-typed terms' as a lemma, (O7) below.

    ------------------------------------------------------------------------
    2.  Four judgements, after logrel-mltt
    ------------------------------------------------------------------------

    An earlier draft of this file used a single mutual pair kept in bijection
    with [cumulSpec0]'s constructors.  That is not what is wanted: it is not
    deterministic, and determinism is the whole point of an algorithmic
    presentation.  The stratification below is Conversion.agda's, with its
    [conv-up] / [conv-down] and [~-up] / [~-down] intertwining:

      conv_check   Σ ;;; Γ ⊢ t ≤↑[pb] u : A
        reduce the TYPE to a whnf B, reduce each TERM to a whnf at B, hand
        off to conv_whnf.  Agda's [_⊢_[conv↑]_∷_], a record with fields
        [D], [d], [d'] and the three [Whnf] witnesses.

      conv_whnf    Σ ;;; Γ ⊢ t ≤↓[pb] u : A     (A, t, u all in whnf)
        dispatch on the head of A: irrelevant A accepts anything well typed;
        A a product gives eta; A a record inductive gives record eta; A a
        sort puts t and u in the type-former congruences; otherwise the
        constructor congruence or the neutral layer.  Agda's
        [_⊢_[conv↓]_∷_].

      conv_ne      Σ ;;; Γ ⊢ t ~↑ u ▹ A
        the spine walk on neutrals, which INFERS A rather than checking
        against it.  Agda's [_⊢_~_↑_].  It must infer, because at a neutral
        head the type of each argument comes from the head's telescope and is
        not given.  It must also exclude eta and proof irrelevance, or it is
        not a spine walk and the system loses determinism.

      conv_ne_whnf Σ ;;; Γ ⊢ t ~↓ u ▹ A
        conv_ne with the INFERRED type reduced to a whnf.  Agda's
        [_⊢_~_↓_].  This is what [cn_App] consumes, so that the head's type
        is exposed as a [tProd] before its domain and codomain are read off.

    Two structural payoffs of the split.

      - [cumul_Lambda] disappears.  At a product type the only rule is eta,
        and lambda congruence is derivable from it plus the two beta
        reductions.  This is why the system is deterministic at products.
      - [cumul_LetIn] disappears.  A [tLetIn] is never a whnf (it always
        zeta-reduces), so no rule at a whnf can have it as its subject.

    The declarative rules that survive as congruences are distributed as
    follows.  Of [cumulSpec0]'s 29 constructors:

      3 non-analytic  Trans, Sym, Cumul       -> admissible, (O4) (O5) (O6)
     10 reduction     beta ... proj           -> red1, consumed by conv_check
      2 dropped       Lambda, LetIn           -> derivable, see above
      3 extensional   PI, eta_fun, eta_record -> conv_whnf
      4 type formers  Sort, Prod, Ind         -> conv_whnf at a sort
                      Construct               -> conv_whnf at an inductive
      1 refl          Refl                    -> conv_whnf (see below)
      6 neutral       Const, App, Case, Proj,
                      Fix, CoFix              -> conv_ne

    [ct_Refl] is kept as a rule of conv_whnf.  Unlike Trans, Sym and Cumul it
    is decidable (syntactic equality) and creates no completeness problem, and
    without it reflexivity of the comparison would be an induction over typing
    rather than a one-liner.  MetaRocq's untyped [cumulAlgo_gen] has it too,
    via reflexivity of [compare_term].

    ------------------------------------------------------------------------
    3.  Record eta: pairwise projections, not constructor-of-projections
    ------------------------------------------------------------------------

    [cumul_η_record] says, morally, that [x] and [y] are equal when
    [(x.1, x.2)] and [(y.1, y.2)] are, by rebuilding both sides with the
    record constructor applied to all their projections and comparing THOSE.
    That is fine declaratively and fatal algorithmically: the rebuilt terms
    are strictly larger and live at the SAME type, so nothing decreases, and
    read as a rewriting step it loops forever (a constructor expands into the
    constructor of its own projections, and again, and again).

    [cd_eta_record] below instead compares the projections PAIRWISE:
    [t.i ≤↑ u.i] for every projection [i], each at that projection's own type

        subst0 (t :: List.rev args) pdecl.(proj_type)@[univ]

    which is the type [cumul_Proj] and [type_Proj] give it, and which is
    smaller than the record type.  The recursion now descends.

    This is the one place where the algorithmic rule is NOT a transcription of
    the declarative one, so their equivalence is a proof obligation and not a
    matter of reading off a constructor: (O10) below, in both directions.
    Left to right (pairwise implies constructor-of-projections) should follow
    from [cumul_Construct] on the rebuilt spine.  Right to left needs
    [cumul_proj] to fire on each projection of the rebuilt constructor, which
    is where [cumul_η_record]'s [#|args| = ind_npars] side condition earns its
    keep.  Note also that [cumul_η_record] is unguarded, while [cd_eta_record]
    carries whnf guards on [t] and [u], so the two directions are not
    symmetric in difficulty.

    ------------------------------------------------------------------------
    4.  The whnf guards
    ------------------------------------------------------------------------

    logrel-mltt's [η-eq] carries [Function f] and [Function g] premises, and
    its [Σ-η] carries [Product]/[Whnf] ones.  Those are exactly the guards the
    declarative [cumul_η_fun] and [cumul_η_record] lack, and they belong on
    the algorithmic rule: without them, eta applies to terms that have not
    been reduced yet and the system is again nondeterministic.  [cd_eta_fun]
    and [cd_eta_record] below carry [whnf t] and [whnf u].

    [PCUICNormal.v] does not exist on this branch, so [whnf] and [whne] are
    defined here.  They are deliberately a COARSE over-approximation: [whne]
    treats every [tConst] as neutral without checking that it has no body, and
    every [tFix] / [tCoFix] head as neutral without checking whether its
    recursive argument is a constructor.  A coarser guard makes the relation
    LARGER, which is the safe direction: it can only make soundness
    (algorithmic implies declarative) easier and completeness harder, never
    the reverse.  Sharpening [whnf] to the real one is exactly what a decision
    procedure will need, and is noted as (O11).

    ------------------------------------------------------------------------
    5.  What happens to [napp]
    ------------------------------------------------------------------------

    [napp] exists in [eq_term_upto_univ_napp] only because that relation walks
    the BINARY [tApp] tree, so at [tInd] / [tConstruct] it has to be told how
    many arguments it is under, to decide whether the declared variance may be
    used ([cmp_global_instance] consults [global_variance_gen gr napp]).

    The typed comparison has no use for it.  [cd_Ind] and [cd_Construct] are
    stated on the collected spine, so the application count is read off as
    [#|args|].  This is forced anyway: to type the arguments one must walk the
    head's telescope, which means collecting the spine.  So [napp] is replaced
    by [#|args|] and disappears as a judgement index.

    In the single-pair draft this created an overlap: [tApp (tInd i u) a]
    matched both the [tInd] spine rule and the application rule, which are not
    equivalent, since [cmp_global_instance] at napp 0 falls back on instance
    equality while at napp 1 may use variance.  THE STRATIFICATION REMOVES
    THAT OVERLAP.  [tInd] and [tConstruct] are not neutral, so they never
    appear as the head of [cn_App]; a [tInd] spine can only be compared by
    [cd_Ind], with its full spine, and cumulativity of inductives is never
    silently downgraded to equality.  This is a concrete argument for the
    stratified presentation independent of determinism.

    Cumulativity of inductives is also the only place where [pb] survives a
    congruence at a non-sort type.  Everywhere else [pb] is consumed at
    [tSort] or [tProd].  In particular lambda bodies are compared at [Conv]
    (as in [cumul_Lambda]), so at a product type there is no cumulativity to
    propagate and the eta rule compares the codomain at [Conv], matching
    [cumul_η_fun].  The two neutral judgements carry [pb] only because Rocq
    requires the members of a mutual inductive to share their parameters; they
    are always used at [Conv], and [pb] is inert in them.

    ------------------------------------------------------------------------
    6.  Where the type index moves
    ------------------------------------------------------------------------

    [cumulSpec0] is closed under arbitrary conversion of the type index via
    [cumul_Cumul].  The algorithmic system must not be, or it is not
    algorithmic.  Instead [cc_red] reduces the type to a whnf, which is what
    exposes a [tProd] or an inductive head for the eta rules, and closure
    under type conversion,

        t ≤↑[pb] u : A  ->  A ≤↑[Cumul] B : tSort s  ->  t ≤↑[pb] u : B ,

    is left ADMISSIBLE, (O4).  This mirrors logrel-mltt, where the algorithmic
    system whnfs the type and closure under type conversion comes out of the
    logical relation rather than being a rule.

    The three reduction positions of [cc_red] each carry a typing derivation
    at every step, via [red_typed] below, mirroring what [cumulSpec0]'s own
    reduction rules carry.  This is what lets the easy direction go through
    WITHOUT subject reduction, which is not available on this branch.

    ------------------------------------------------------------------------
    7.  Symmetry: which side of the fork, and why
    ------------------------------------------------------------------------

    [cumul_Ind] carries [typing Σ Γ (mkApps (tInd i u) args) A], the LEFT side
    only.  That suffices declaratively because [cumul_Sym] is a rule, so the
    symmetric statement is one constructor away.  Algorithmically [Sym] is not
    a rule, so proving it by induction requires rebuilding [cd_Ind] with the
    roles swapped, and that needs the right side typed, which no premise
    supplies.  Same for [cd_Construct], [cn_Case], [cn_Fix], [cn_CoFix].

    THE STRATIFICATION SETTLES THIS, and not in the direction the single-pair
    draft suggested.  Two observations.

      - At the two CHECKING layers ([conv_check], [conv_whnf]) the type is
        given, so symmetry can be stated at the same [A], and the missing
        premise is a genuine gap that has to be filled.
      - At the two NEUTRAL layers the type is INFERRED, and the inferred type
        mentions the LEFT side: [cn_App] concludes at [B {0 := a}],
        [cn_Proj] at [subst0 (c :: List.rev args) ...], [cn_Case] at
        [mkApps ptm (indices ++ [c])].  Swapping the roles changes the
        inferred type to a convertible but not identical one.  So at the
        neutral layers symmetry CANNOT be stated at a fixed [A] at all.  It
        has to read

            t ~↑ u ▹ A  ->  ∑ B, (u ~↑ t ▹ B) × (A ≅ B) ,

        which is exactly the shape of logrel-mltt's [sym~↑] in Symmetry.agda.

    Given that the neutral layers force the existential form regardless, the
    cheap option, 'assume both sides well typed at A', buys nothing there: at
    a neutral there is no given [A] to assume both sides typed at.  So the
    choice made here is the other one: ADD THE MIRROR TYPING PREMISES to the
    checking-layer rules that need them ([cd_Ind], [cd_Construct], [cd_Prod]),
    and state symmetry unconditionally at the checking layers and in the
    existential form at the neutral layers, (O5).

    The price is that those rules are no longer verbatim copies of
    [cumulSpec0]'s, so the easy direction is no longer constructor-for-
    constructor.  It becomes constructor-for-constructor PLUS discarding the
    mirror premises, which is the easy direction of the trade.  The stratified
    presentation had already given up the verbatim correspondence anyway, via
    (O10) and the dropped [Lambda] / [LetIn] rules.

    One residual obligation that symmetry at [cd_Prod] exposes: its codomain
    premise lives in [Γ ,, vass na a], and the swapped rule needs it in
    [Γ ,, vass na' a'].  Those two contexts are convertible but not equal, so
    symmetry at products needs stability of the judgement under context
    conversion, (O12).

    ------------------------------------------------------------------------
    8.  Structural recursion: no
    ------------------------------------------------------------------------

    The comparison cannot be a [Fixpoint].  With record eta fixed as in
    section 3 the recursion does now descend, but three obstructions remain,
    any one of which is fatal:

      - the irrelevance case needs the NEGATION of
        [is_irrelevant typing Σ Γ A] in every other branch, and
        [is_irrelevant] is a [Type]-valued judgement (a typing derivation plus
        [isSortRel]), not a boolean.  One cannot match on it.
      - [cc_red] must weak-head normalise the type and both terms before
        dispatching, and whnf is only well defined on well-typed terms, by
        normalisation ([PCUICSN.NormalizationIn]), not structurally.
      - the neutral layer INFERS types, i.e. it needs type inference, which is
        an inductive relation here, not a function.

    So an inductive presentation it is, and deciding conversion later must be
    recursive on the [NormalizationIn] accessibility witness, exactly as
    MetaRocq's [SafeChecker] already is for the untyped comparison.  The extra
    cost over the untyped checker is that the fuel now has to cover the type
    argument as well as the two terms: three normalising positions in
    [cc_red], not two.
*)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** [Alli] is used as a nested premise by [cd_eta_record] below.  Utils'
    All_Forall.v leaves [Scheme All for Alli.] commented out, and without it
    Rocq's [Scheme Induction] cannot thread an induction hypothesis through
    that premise.  Registering it here (a local declaration; no repo file is
    touched) is what makes [conv_mutrect] usable at [cd_eta_record]. *)
Scheme All for Alli.

(* ========================================================================== *)
(** * Weak head normal forms                                                  *)
(*                                                                            *)
(*  PCUICNormal.v is not on this branch, so these are defined here.  They are  *)
(*  a COARSE over-approximation on purpose; see design note, section 4.        *)
(*  [whne] does not check that a [tConst] lacks a body, nor that a stuck       *)
(*  [tFix] really is stuck, nor that a [tCase] scrutinee is not a [tCoFix].    *)
(*  Every such omission enlarges the relation, which is the safe direction.    *)
(* ========================================================================== *)

Inductive whne : term -> Type :=
| whne_tRel i : whne (tRel i)
| whne_tVar id : whne (tVar id)
| whne_tEvar n l : whne (tEvar n l)
| whne_tConst c u : whne (tConst c u)
| whne_tFix mfix idx : whne (tFix mfix idx)
| whne_tCoFix mfix idx : whne (tCoFix mfix idx)
| whne_tApp t a : whne t -> whne (tApp t a)
| whne_tCase ci p c brs : whne c -> whne (tCase ci p c brs)
| whne_tProj p c : whne c -> whne (tProj p c).

Inductive whnf : term -> Type :=
| whnf_ne t : whne t -> whnf t
| whnf_tSort s : whnf (tSort s)
| whnf_tProd na A B : whnf (tProd na A B)
| whnf_tLambda na A t : whnf (tLambda na A t)
| whnf_tInd i u args : whnf (mkApps (tInd i u) args)
| whnf_tConstruct i k u args : whnf (mkApps (tConstruct i k u) args)
| whnf_tPrim p : whnf (tPrim p).

(* ========================================================================== *)
(** * Typed reduction sequences                                               *)
(*                                                                            *)
(*  A [red] sequence carrying a typing witness at every term it passes         *)
(*  through, INCLUDING its endpoint (which is why [red_typed_refl] takes a     *)
(*  typing derivation).  Upstream's bridge lemmas ([red_cumul], [red_conv],    *)
(*  ...) are stated over the untyped multi-step [red]; with a type index the   *)
(*  typing derivation has to be available at each intermediate term, and       *)
(*  recovering the untyped statements from these is exactly subject reduction, *)
(*  (O1).  Carrying the witnesses is what lets the easy direction avoid SR     *)
(*  entirely: the relation states its own typing invariants rather than        *)
(*  deriving them.                                                             *)
(* ========================================================================== *)

Inductive red_typed {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (A : term) : term -> term -> Type :=
| red_typed_refl t : typing Σ Γ t A -> red_typed typing Σ Γ A t t
| red_typed_step t v u :
    typing Σ Γ t A ->
    red1 Σ Γ t v ->
    red_typed typing Σ Γ A v u ->
    red_typed typing Σ Γ A t u.

(* ========================================================================== *)
(** * The four judgements                                                     *)
(* ========================================================================== *)

Reserved Notation " Σ ;;; Γ ⊢ t ≤↑[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤↑[ pb ]  u : A ").
Reserved Notation " Σ ;;; Γ ⊢ t ≤↓[ pb ] u : A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ≤↓[ pb ]  u : A ").
Reserved Notation " Σ ;;; Γ ⊢ t ~↑[ pb ] u ▹ A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ~↑[ pb ]  u  ▹  A ").
Reserved Notation " Σ ;;; Γ ⊢ t ~↓[ pb ] u ▹ A " (at level 50, Γ, t, u at next level,
  format "Σ  ;;;  Γ  ⊢  t  ~↓[ pb ]  u  ▹  A ").

Local Unset Elimination Schemes.

(** ** conv_check: reduce the type and both terms, then dispatch.
    logrel-mltt's [_⊢_[conv↑]_∷_]. *)

Inductive conv_check {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

| cc_red : forall t u A B t' u' s,
    typing Σ Γ A (tSort s) ->
    red_typed typing Σ Γ (tSort s) A B ->  whnf B ->
    red_typed typing Σ Γ B t t' ->         whnf t' ->
    red_typed typing Σ Γ B u u' ->         whnf u' ->
    Σ ;;; Γ ⊢ t' ≤↓[pb] u' : B ->
    Σ ;;; Γ ⊢ t ≤↑[pb] u : A

(** ** conv_whnf: the type and both terms are weak head normal.
    logrel-mltt's [_⊢_[conv↓]_∷_]. *)

with conv_whnf {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* --- reflexivity; see design note, section 2 ------------------------------ *)
| cd_Refl : forall t A,
    typing Σ Γ t A ->
    Σ ;;; Γ ⊢ t ≤↓[pb] t : A

(* --- the neutral layer, injected.  logrel-mltt's [ne-ins].  That rule also
       demands [Neutral A]; omitting it enlarges the relation, which is the
       safe direction, and it costs nothing in the easy direction. ---------- *)
| cd_ne : forall t u A,
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ A ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : A

(* --- proof irrelevance.  Verbatim [cumul_PI].  A checker resolves the
       overlap with every other rule by testing irrelevance of the whnf of the
       type first, before looking at the terms at all. --------------------- *)
| cd_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : A

(* --- eta for functions.  [cumul_η_fun] plus the whnf guards that are
       logrel-mltt's [Function f] / [Function g].  This subsumes
       [cumul_Lambda]: at a product type eta is the only rule. ------------- *)
| cd_eta_fun : forall na t u A B,
    lift_typing typing Σ Γ (j_vass na A) ->
    typing Σ Γ t (tProd na A B) ->
    typing Σ Γ u (tProd na A B) ->
    whnf t -> whnf u ->
    Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0) ≤↑[Conv] tApp (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : tProd na A B

(* --- eta for records, PAIRWISE on projections.  See design note, section 3;
       this is the one rule that is not a transcription of the declarative
       one, and (O10) is its equivalence with [cumul_η_record].  Each
       projection is compared at its own type, the one [cumul_Proj] and
       [type_Proj] give it, which is what makes the recursion descend. ----- *)
| cd_eta_record : forall t u p mdecl idecl cdecl pdecl univ args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    let ind := p.(proj_ind) in
    let nargs := mdecl.(ind_npars) in
    #|args| = nargs ->
    typing Σ Γ t (mkApps (tInd ind univ) args) ->
    typing Σ Γ u (mkApps (tInd ind univ) args) ->
    whnf t -> whnf u ->
    Alli (fun i pd =>
            Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                 ≤↑[Conv] tProj (mkProjection ind nargs i) u
                 : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
         0 idecl.(ind_projs) ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : mkApps (tInd ind univ) args

(* --- type formers, at a sort ---------------------------------------------- *)
(* The conclusion type is taken from the two typing premises, the way
   [cd_Construct] takes its [A], and NOT written [tSort (Sort.super s')].
   Written that way the type index was syntactically pinned to the RIGHT-hand
   sort, while [compare_sort] is a semantic comparison, so two [Conv]-comparable
   sorts had their comparison at one type index and at no other, refuting (O4)
   and (O5).  A typing premise would not do: [cumul_Sort] in the specification
   is pinned the same way, so deriving the conclusion at [tSort S] from
   [typing Σ Γ (tSort s') (tSort S)] would need inversion on typing.  The
   universe bound is the same content, stated so that (O3) closes by
   [cumul_Sort] followed by [cumul_Cumul].  At [Conv] symmetry recovers the
   bound for [s] from the one for [s'] by [leq_sort_super]. *)
| cd_Sort : forall s s' S,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ S ->
    compare_sort Σ pb s s' ->
    compare_sort Σ Cumul (Sort.super s') S ->
    Σ ;;; Γ ⊢ tSort s ≤↓[pb] tSort s' : tSort S

(* The mirror premise [lift_typing ... na' a' s1] is what symmetry needs and
   what [cumul_Prod] does not carry; see design note, section 7. *)
| cd_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    lift_typing typing Σ Γ (j_vass_s na' a' s1) ->
    Σ ;;; Γ ⊢ a ≤↑[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤↑[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤↓[pb] tProd na' a' b' : tSort (Sort.sort_of_product s1 s2)

(* Cumulativity of inductives.  Stated on the collected spine; this is where
   [napp] used to live, and the stratification guarantees this rule and not an
   iterated [cn_App] is what applies.  Mirror typing premise for symmetry. *)
| cd_Ind : forall i u u' s args args' typs mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Ind_univ Σ pb i #|args| u u' ->
    All3 (fun t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) args args' typs ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort s) ->
    typing Σ Γ (mkApps (tInd i u') args') (tSort s) ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤↓[pb] mkApps (tInd i u') args' : tSort s

(* --- constructors, at an inductive type ----------------------------------- *)
| cd_Construct : forall i k u u' A args args' typs mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cumul_Construct_univ Σ pb i k #|args| u u' ->
    All3 (fun t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) args args' typs ->
    typing Σ Γ (mkApps (tConstruct i k u) args) A ->
    typing Σ Γ (mkApps (tConstruct i k u') args') A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤↓[pb] mkApps (tConstruct i k u') args' : A

(** ** conv_ne: the spine walk on neutrals, INFERRING the type.
    logrel-mltt's [_⊢_~_↑_].  [pb] is inert here and always instantiated at
    [Conv]; it is a parameter only because Rocq requires the members of a
    mutual inductive to share their parameters. *)

with conv_ne {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* logrel-mltt's [var-refl], which reads [Γ ⊢ var x ∷ A -> Γ ⊢ var x ~ var x ↑ A].
   The type comes from a TYPING premise and not from [nth_error Γ n]: read off
   the context, the inferred type of a variable changes when one moves to a
   context whose n-th declaration has a merely convertible type, and [conv_ne]
   has no rule that converts an inferred type, which refuted (O12).  A typing
   premise is closed under conversion of the type by [type_Cumul], so the
   [cn_Rel] case of (O12) closes by [context_cumulativity_typing] alone. *)
| cn_Rel : forall n A,
    typing Σ Γ (tRel n) A ->
    Σ ;;; Γ ⊢ tRel n ~↑[pb] tRel n ▹ A

| cn_Const : forall c decl u u',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ ⊢ tConst c u ~↑[pb] tConst c u' ▹ decl.(cst_type)@[u]

(* logrel-mltt's [app-cong]: the head is compared at the ↓ layer, so its type
   is already a whnf and can be read as a [tProd]. *)
| cn_App : forall t t' a a' na A B s,
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ~↓[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ a ≤↑[Conv] a' : A ->
    Σ ;;; Γ ⊢ tApp t a ~↑[pb] tApp t' a' ▹ B {0 := a}

| cn_Case : forall ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    Σ ;;; Γ ⊢ c ~↓[Conv] c' ▹ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) Γ p brs brs' typs ->
    Σ ;;; Γ ⊢ tCase ci p c brs ~↑[pb] tCase ci p' c' brs' ▹ mkApps ptm (indices ++ [c])

| cn_Proj : forall p c c' u mdecl idecl cdecl pdecl args,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = ind_npars mdecl ->
    Σ ;;; Γ ⊢ c ~↓[Conv] c' ▹ mkApps (tInd p.(proj_ind) u) args ->
    Σ ;;; Γ ⊢ tProj p c ~↑[pb] tProj p c' ▹ subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

(* Fixpoints and cofixpoints are neutral heads in PCUIC: a stuck
   [mkApps (tFix mfix idx) args] is compared by [cn_App] down to a bare
   [tFix], so the congruence has to live here and not at the whnf layer. *)
| cn_Fix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tFix mfix idx ~↑[pb] tFix mfix' idx ▹ decl.(dtype)

| cn_CoFix : forall mfix mfix' idx decl,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) Γ mfix mfix' ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ~↑[pb] tCoFix mfix' idx ▹ decl.(dtype)

(** ** conv_ne_whnf: [conv_ne] with the inferred type reduced to a whnf.
    logrel-mltt's [_⊢_~_↓_].  This is what [cn_App], [cn_Proj] and [cn_Case]
    consume, so that the head's inferred type is exposed before its pieces are
    read off. *)

with conv_ne_whnf {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

| cnw_red : forall t u A B s,
    Σ ;;; Γ ⊢ t ~↑[Conv] u ▹ A ->
    typing Σ Γ A (tSort s) ->
    red_typed typing Σ Γ (tSort s) A B ->
    whnf B ->
    Σ ;;; Γ ⊢ t ~↓[pb] u ▹ B

where " Σ ;;; Γ ⊢ t ≤↑[ pb ] u : A" := (@conv_check _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ≤↓[ pb ] u : A" := (@conv_whnf _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~↑[ pb ] u ▹ A" := (@conv_ne _ _ Σ Γ pb t u A) : type_scope
and   " Σ ;;; Γ ⊢ t ~↓[ pb ] u ▹ A" := (@conv_ne_whnf _ _ Σ Γ pb t u A) : type_scope.

Set Elimination Schemes.

(** [conv_check] is the algorithmic conversion; this is the name upstream's
    PCUICCumulativity.v uses, kept so the port is recognisable. *)
Definition cumulAlgo_gen `{checker_flags} typing Σ Γ pb := conv_check typing Σ Γ pb.
Definition convAlgo `{checker_flags} typing (Σ : global_env_ext) Γ := conv_check typing Σ Γ Conv.
Definition cumulAlgo `{checker_flags} typing (Σ : global_env_ext) Γ := conv_check typing Σ Γ Cumul.

(** ** Mutual induction principle

    Rocq's automatic [Scheme Induction] produces a usable principle here, even
    though [Γ] and [pb] are NON-UNIFORM parameters (the premises of [cd_Prod]
    live in [Γ ,, vass na a], and most premises are at [Conv] while the
    conclusion is at [pb]).  Rocq generalises both in the motive, and threads
    induction hypotheses through the nested premises via [All3_all],
    [All2_all], [Alli_all], [prod_all] and [sigT_all], so [cumul_predicate],
    [cumul_branches], [cumul_mfixpoint] and the [Alli] of [cd_eta_record] all
    get their hypotheses.

    So the ~300-line hand-written [cumulSpec0_ind_all] of
    PCUICCumulativitySpec.v is not needed for this relation.  One caveat: the
    hypotheses arrive in the unary PARAMETRICITY shape ([All3_all], indexed
    over [list_all] witnesses for all three carriers), not the [All3_dep]
    shape that [cumul_predicate_impl], [cumul_branches_impl] and
    [cumul_mfixpoint_impl] consume; see the NOTE at [All3_dep] in
    Utils/All_Forall.v, which records exactly this mismatch.  A small adapter
    is needed before those [_impl] lemmas apply. *)

Scheme conv_check_rect := Induction for conv_check Sort Type
  with conv_whnf_rect := Induction for conv_whnf Sort Type
  with conv_ne_rect := Induction for conv_ne Sort Type
  with conv_ne_whnf_rect := Induction for conv_ne_whnf Sort Type.

Combined Scheme conv_mutrect
  from conv_check_rect, conv_whnf_rect, conv_ne_rect, conv_ne_whnf_rect.

(** ** Instantiating the generic conversion plumbing

    [PCUICConversion] (from Common/EnvironmentTyping.v) is already stated over
    a TYPED [cumul_gen Σ Γ pb t u A] on this branch, since [cumulSpec0] is
    typed, so the declaration and context combinators are reusable verbatim. *)

Module PCUICConversionParAlgo <: EnvironmentTyping.ConversionParSig
  PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.
  Definition cumul_gen := @cumulAlgo_gen.
End PCUICConversionParAlgo.

(* ========================================================================== *)
(** * Basic properties                                                        *)
(* ========================================================================== *)

(** The parametric notations cannot be used in lemma statements: the [typing]
    parameter occurs nowhere in the type of the relation, so it is not
    inferable.  These are the same notations at the concrete [typing]. *)
Notation " Σ ;;; Γ ⊢ t ≤A[ pb ] u : A " := (@conv_check _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ≤D[ pb ] u : A " := (@conv_whnf _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ~N[ pb ] u ▹ A " := (@conv_ne _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ~W[ pb ] u ▹ A " := (@conv_ne_whnf _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ ⊢ t ≤S[ pb ] u : A " := (@cumulSpec0 _ typing Σ Γ pb t u A)
  (at level 50, Γ, t, u at next level) : type_scope.

(** Reflexivity.  This is NOT a [Reflexive] instance and cannot be one: the
    relation is ternary and reflexivity holds only on well-typed terms.
    Upstream's [cumul_refl'] and [conv_refl'] are unconditional [Reflexive]
    instances; every downstream [reflexivity] on a conversion goal now has to
    supply a typing derivation instead. *)
Lemma conv_whnf_refl {cf} tying Σ Γ pb t A :
  tying Σ Γ t A -> @conv_whnf cf tying Σ Γ pb t t A.
Proof. intro; constructor; assumption. Qed.

Lemma conv_check_refl {cf} tying Σ Γ pb t A s :
  tying Σ Γ t A -> tying Σ Γ A (tSort s) -> whnf A -> whnf t ->
  @conv_check cf tying Σ Γ pb t t A.
Proof.
  intros ht hA hwA hwt.
  eapply cc_red with (B := A) (t' := t) (u' := t) (s := s).
  - exact hA.
  - now constructor.
  - exact hwA.
  - now constructor.
  - exact hwt.
  - now constructor.
  - exact hwt.
  - now apply conv_whnf_refl.
Qed.

(** Both endpoints of a typed reduction sequence are typed, with no appeal to
    subject reduction: the witnesses are carried by the sequence itself. *)
Lemma red_typed_source {cf} tying Σ Γ A t u :
  red_typed tying Σ Γ A t u -> tying Σ Γ t A.
Proof. destruct 1; assumption. Qed.

Lemma red_typed_target {cf} tying Σ Γ A t u :
  red_typed tying Σ Γ A t u -> tying Σ Γ u A.
Proof. induction 1; assumption. Qed.

(** Chaining reduction into the checking layer. *)
Lemma red_typed_trans {cf} tying Σ Γ A t v u :
  red_typed tying Σ Γ A t v -> red_typed tying Σ Γ A v u -> red_typed tying Σ Γ A t u.
Proof.
  induction 1 as [t ht|t v w ht r _ IH]; [trivial|].
  intro h. econstructor; [eassumption|eassumption|]. now apply IH.
Qed.

(* ========================================================================== *)
(** * Statements left open                                                    *)
(*                                                                            *)
(*  Stated precisely, proved nowhere.  These are the obligations the design    *)
(*  generates, in dependency order.                                           *)
(* ========================================================================== *)

Section OpenStatements.
  Context {cf : checker_flags}.

  (** (O1) Subject reduction, in the form needed to recover upstream's bridge
      lemmas ([red_cumul], [red_conv], ...) from [red_typed].  Not available
      on this branch: PCUICSR.v is not in pcuic/_RocqProject.in. *)
  Definition SubjectReductionStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> red1 Σ Γ t u -> Σ ;;; Γ |- u : A.

  (** (O2) One reduction step is a conversion in the declarative system: the
      workhorse of the easy direction.  Not free: every [red1] rule has a
      matching [cumulSpec0] rule, but the [cumulSpec0] one carries typing
      premises that [red1] does not, and concludes at the natural type of the
      redex rather than at an arbitrary [A]. *)
  Definition Red1CumulSpecStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> red1 Σ Γ t u ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** (O3) The easy direction, over all four judgements simultaneously.  By
      [conv_mutrect], using (O2) and [cumul_Trans] for [cc_red] and [cnw_red],
      and a congruence-for-congruence mapping elsewhere, except at
      [cd_eta_record] where (O10) is needed. *)
  Definition AlgoImpliesSpecStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : A.

  Definition NeutralImpliesSpecStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** (O4) Admissibility of type conversion.  Deliberately not a rule; see
      design note, section 6. *)
  Definition AlgoTypeConversionStatement :=
    forall (Σ : global_env_ext) Γ pb t u A B s,
      wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      Σ ;;; Γ |- B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : B.

  (** (O5) Symmetry at [Conv].  Not a [Symmetric] instance: the relations are
      ternary.  Two shapes, and the difference is the point of design note
      section 7: at the checking layers the type is given, so symmetry holds
      at the same [A]; at the neutral layers the type is INFERRED and mentions
      the left side, so it can only be stated existentially.  This is the
      shape of logrel-mltt's [sym~↑] in Symmetry.agda. *)
  Definition ConvCheckSymStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[Conv] u : A ->
      Σ ;;; Γ ⊢ u ≤A[Conv] t : A.

  Definition ConvNeSymStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ ->
      Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
      ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s).
  (* The residual equality on the inferred types is the DECLARATIVE [≤S] and
     not the algorithmic [≤A].  Stated algorithmically it implied weak
     normalisation of the type of every variable, since [cc_red] can only
     produce a reflexive comparison by exhibiting a weak head normal form; see
     PCUICAlgoConvProps.v, [conv_ne_sym_needs_whnf].  logrel-mltt's [sym~↑]
     likewise returns the declarative [Γ ⊢ A ≡ B]. *)

  (** (O6) [Conv] is contained in [Cumul].  Upstream this is
      [eq_term_leq_term], a one-line [eq_term_upto_univ_impl].  Typed it is a
      mutual induction over [conv_mutrect] plus
      [compare_sort Σ Conv ⊆ compare_sort Σ Cumul] and the same for
      [cmp_global_instance]. *)
  Definition ConvImpliesCumulStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ t ≤A[Cumul] u : A.

  (** (O7) The typed comparison contains the untyped one, on well-typed terms.
      This is the precise sense in which this development extends
      [compare_term] of PCUICEquality.v.  The converse is FALSE:
      [cd_eta_fun], [cd_eta_record] and [cd_PI] all relate terms with
      different head constructors. *)
  Definition UntypedImpliesTypedStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
      compare_term Σ Σ pb t u ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

  (** (O8) The hard direction.  Needs transitivity of the algorithmic
      relation, hence confluence of [red1], hence (via Newman) local
      confluence plus [PCUICSN.NormalizationIn].  Also needs (O4) for
      [cumul_Cumul] and (O5) for [cumul_Sym].  Explicitly out of scope. *)
  Definition SpecImpliesAlgoStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

  (** (O9) The coincidence theorem, the point of the exercise. *)
  Definition CoincidenceStatement :=
    forall (Σ : global_env_ext) Γ pb t u A,
      wf Σ -> wf_local Σ Γ ->
      (Σ ;;; Γ ⊢ t ≤A[pb] u : A) <~> (Σ ;;; Γ ⊢ t ≤S[pb] u : A).

  (** (O10) Pairwise record eta agrees with [cumul_η_record].  This is the
      obligation created by the change in design note section 3, and it is the
      only place where the algorithmic rule is not a transcription of the
      declarative one.  Stated in the direction the easy direction needs;
      the converse is what the hard direction will need. *)
  Definition EtaRecordPairwiseStatement :=
    forall (Σ : global_env_ext) Γ pb t u p mdecl idecl cdecl pdecl univ args,
      wf Σ -> wf_local Σ Γ ->
      declared_projection Σ p mdecl idecl cdecl pdecl ->
      let ind := p.(proj_ind) in
      let nargs := mdecl.(ind_npars) in
      #|args| = nargs ->
      Σ ;;; Γ |- t : mkApps (tInd ind univ) args ->
      Σ ;;; Γ |- u : mkApps (tInd ind univ) args ->
      Alli (fun i pd =>
              Σ ;;; Γ ⊢ tProj (mkProjection ind nargs i) t
                   ≤S[Conv] tProj (mkProjection ind nargs i) u
                   : subst0 (t :: List.rev args) pd.(proj_type)@[univ])
           0 idecl.(ind_projs) ->
      Σ ;;; Γ ⊢ t ≤S[pb] u : mkApps (tInd ind univ) args.

  (** (O11) [whnf] here is a coarse over-approximation (design note, section
      4).  A decision procedure needs the sharp one: no [tConst] with a body,
      no [tFix] whose recursive argument is a constructor application, no
      [tCase] or [tProj] on a [tCoFix].  Sharpening it shrinks the relation,
      so completeness has to be re-checked, which is this statement. *)
  Definition WhnfSharpeningStatement :=
    forall (Σ : global_env_ext) Γ t,
      wf Σ -> whnf t -> (∑ u, red1 Σ Γ t u) -> unit.
      (* placeholder shape: the real statement is that the sharp whnf is
         reached by [red_typed] from any coarse whnf, so replacing the guard
         loses nothing.  It cannot be stated before the sharp [whnf] exists. *)

  (** (O12) Stability under context conversion, which symmetry at [cd_Prod]
      needs: the codomain premise lives in [Γ ,, vass na a] and the swapped
      rule needs it in [Γ ,, vass na' a']. *)
  Definition ContextConversionStatement :=
    forall (Σ : global_env_ext) Γ Δ pb t u A,
      wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
      All2_fold (fun Γ' Δ' => All_decls_alpha_pb Conv
                   (fun pb x y T => @conv_check _ typing Σ Γ' pb x y T)) Γ Δ ->
      Σ ;;; Δ ⊢ t ≤A[pb] u : A.

  (** (O13) Reduction absorbed into [cc_red]: a [red_typed] prefix on either
      side can be merged into the derivation's own reduction sequence.  Easy
      in substance, but the type index of [red_typed] has to be realigned
      (the prefix reduces at [A], the derivation at the whnf [B] of [A]), so
      it wants (O1) or a version of [red_typed] indexed by nothing. *)
  Definition ConvCheckRedLStatement :=
    forall (Σ : global_env_ext) Γ pb t v u A,
      wf Σ ->
      red_typed typing Σ Γ A t v ->
      Σ ;;; Γ ⊢ v ≤A[pb] u : A ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A.

End OpenStatements.

(* ========================================================================== *)
(** * Inventory: what becomes of upstream's PCUICCumulativity.v               *)
(*                                                                            *)
(*  Upstream file: [git show metalean:pcuic/theories/PCUICCumulativity.v],    *)
(*  312 lines.  Verdict for each group.                                       *)
(*                                                                            *)
(*  A. [cumulAlgo_gen] and its notations.                                     *)
(*     PORTED, RESHAPED.  One untyped inductive with four constructors        *)
(*     becomes four typed mutually inductive judgements.  Upstream's fourth   *)
(*     constructor [cumul_PI] moves OUT of the algorithmic layer and into the *)
(*     whnf comparison ([cd_PI]), where it belongs: it is a comparison rule,  *)
(*     not a reduction rule.  Upstream had it in the algorithmic layer only   *)
(*     because the comparison was untyped and there was nowhere else to put   *)
(*     it.  Upstream has no eta at all; that is the gap this closes.          *)
(*     [cumulAlgo_gen] is kept as a name for [conv_check].                    *)
(*                                                                            *)
(*  B. [cumul_pb_decls_refl], [conv_decls_refl], [cumul_decls_refl],          *)
(*     [cumul_refl'], [conv_refl'], and the [ContextConversion] section's     *)
(*     [conv_ctx_refl], [cumul_ctx_refl].                                     *)
(*     SURVIVE, WEAKENED.  None can remain a [Reflexive] typeclass instance:  *)
(*     the relations are ternary.  They become plain lemmas conditional on    *)
(*     typing ([conv_whnf_refl], [conv_check_refl]) resp. on [wf_local].  The *)
(*     [All2_fold] / [cumul_pb_decls] combinators themselves need no change:  *)
(*     [PCUICConversion] in Common/EnvironmentTyping.v is already typed on    *)
(*     this branch.  Downstream cost: every [reflexivity] on a conversion     *)
(*     goal now needs a typing derivation, and at the checking layer also a   *)
(*     whnf witness.  Pervasive but mechanical.                               *)
(*                                                                            *)
(*  C. [red_cumul], [red_cumul_inv], [red_cumul_cumul], [red_cumul_cumul_inv],*)
(*     [red_conv], [red_conv_conv], [red_conv_conv_inv].                      *)
(*     SURVIVE, CONDITIONALLY ON SUBJECT REDUCTION, AND CHANGE ROLE.  Each is *)
(*     stated over untyped multi-step [red]; the typed relation needs a       *)
(*     typing witness at every intermediate term, hence [red_typed] here, and *)
(*     recovering upstream's statements is (O1).  The role change is the      *)
(*     bigger point: upstream these seven lemmas ADD reduction on top of a    *)
(*     comparison, whereas [cc_red] and [cnw_red] have reduction BUILT IN, so *)
(*     what is needed is not 'reduce then compare' but 'absorb a reduction    *)
(*     prefix into an existing derivation', (O13).                            *)
(*                                                                            *)
(*  D. [conv_cumul], [conv_cumul2], [conv_cumul_inv], [conv_sym].             *)
(*     SURVIVE, MUCH HARDER.  Upstream all four rest on two one-line facts    *)
(*     about the untyped comparison, [eq_term_leq_term] and its symmetry.     *)
(*     Typed, they are (O6) and (O5).  (O5) additionally SPLITS IN TWO: the   *)
(*     checking layers keep the same-[A] statement, the neutral layers can    *)
(*     only be stated existentially, because they infer a type that mentions  *)
(*     the left-hand side.  See design note, section 7.                       *)
(*                                                                            *)
(*  E. The [napp] / [mkApps] plumbing.                                        *)
(*     - [eq_term_eq_term_napp], [leq_term_leq_term_napp]: DROPPED.  They say *)
(*       a comparison at [napp = 0] is also valid at any [napp].  There is no *)
(*       [napp] index; the spine is collected once, at [cd_Ind] /             *)
(*       [cd_Construct], and [#|args|] is by construction the right count.    *)
(*     - [eq_termp_napp], [eq_termp]: DROPPED.  Abbreviations over            *)
(*       [compare_term_napp]; replaced by the typed judgements.               *)
(*     - [eq_term_eq_termp]: SURVIVES as (O6).                                *)
(*     - [eq_term_App], [leq_term_App] ([isApp f = isApp f']): DROPPED, AND   *)
(*       NOT RECOVERABLE.  They state that the comparison preserves the head  *)
(*       shape, and that is exactly the property one gives up in order to     *)
(*       absorb eta: at type [nat -> nat], [cd_eta_fun] relates a variable to *)
(*       an application.  Every downstream use of these two is a use of       *)
(*       'conversion is syntax-preserving' and has to be rethought.  This is  *)
(*       the most disruptive single item in the file.                         *)
(*     - [eq_term_mkApps], [leq_term_mkApps]: SURVIVE, RESHAPED, AND SPLIT.   *)
(*       Upstream: head related, arguments pairwise related, conclude the     *)
(*       spines related; a three-line induction with no types.  Typed, the    *)
(*       arguments must be compared at the successive domains of the head's   *)
(*       telescope, so the statement is an induction over [typing_spine]      *)
(*       (PCUICSpine.v, which is NOT in pcuic/_RocqProject.in on this branch) *)
(*       with the domain substitutions threaded through.  And it splits in    *)
(*       two along the stratification:                                        *)
(*         * neutral head: iterate [cn_App], in the [conv_ne] layer;          *)
(*         * [tInd] / [tConstruct] head: ONE application of [cd_Ind] /        *)
(*           [cd_Construct] with the full spine, in the [conv_whnf] layer.    *)
(*       In the single-pair draft these two overlapped and the [cn_App]       *)
(*       reading silently downgraded cumulativity of inductives to instance   *)
(*       equality.  The stratification separates them, because [tInd] and     *)
(*       [tConstruct] are not neutral.  This is the concrete place where      *)
(*       application depth, cumulativity of inductives and eta interact, and  *)
(*       it is why the answer to 'extend or wrap [eq_term_upto_univ_napp]?'   *)
(*       is 'neither'.                                                        *)
(*                                                                            *)
(*  F. The commented-out [cumul_alt] and [cumul_App_l].                       *)
(*     [cumul_alt] ('t <= u iff some reducts are related by the comparison')  *)
(*     is no longer a lemma at all: it is DEFINITIONALLY what [cc_red] says,  *)
(*     with the type index normalised too.  That is the clearest single sign  *)
(*     that the stratified presentation is the right shape.  [cumul_App_l] is *)
(*     upstream commented out for want of Pi inversion; here it is [cn_App]   *)
(*     and wants the same inversion, so it stays out.                         *)
(* ========================================================================== *)
