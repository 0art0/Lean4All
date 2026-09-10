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
    relation relates them: [cumul_Construct] and a chain of [cumul_App]s
    on the spine, then [cumul_η_fun] on that one argument.  Eta at a subterm is visible only if the recursive
    call at that subterm knows the subterm's type.

    So the structural layer itself has to be typed.  [eq_term_upto_univ_napp]
    is therefore neither extended nor wrapped.  It is SUPERSEDED as a
    comparison, and kept for two other jobs: it supplies the universe-level
    ingredients [cmp_universe_instance] and [compare_sort], reused verbatim
    here (but not [cmp_global_instance]: inductive cumulativity is ruled out,
    see section 5 below); and it remains the untyped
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
      1 refl          Refl                    -> NO RULE; a theorem (see below)
      6 neutral       Const, App, Case, Proj,
                      Fix, CoFix              -> conv_ne

    [cd_Refl] is NOT a rule of this system, and the reference is the reason.
    logrel-mltt's Conversion.agda has no generic reflexivity rule, and a rule
    that applies at every type and every head would destroy the property that
    makes these judgements an algorithm: syntax-directedness.  It overlaps
    every other rule, so every case analysis on a derivation acquires a branch
    that carries no information, and a checker reading the rules would have to
    try syntactic equality at every node.  Reflexivity is a THEOREM here, and
    it rests on the normalization assumption: normalise the type and the term,
    then recurse on the shape of the weak head normal form.  What that costs is
    recorded at [AlgoReflStatement] in Conversion/PCUICAlgoConvComplete.v.

    An earlier version of this file kept the rule on the grounds that it is
    decidable and that without it "reflexivity would be an induction over
    typing rather than a one-liner".  That is an argument from convenience, and
    it was wrong on the substance too: the rule does not avoid the induction,
    it HIDES it, and specifically it hides reflexivity at a NEUTRAL of function
    type, which no other rule of the system can derive and which needs the same
    measure as [NeutralAtProdStatement].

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
    Left to right (pairwise implies constructor-of-projections) is
    [cumul_Construct] on the rebuilt spine followed by a chain of
    [cumul_App]s, one per argument; since [cumul_Construct] is now bare, the
    chain is where the work is.  Right to left needs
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

    The typed comparison has no use for it, and now has no use for the
    declared variance either.  INDUCTIVE CUMULATIVITY IS RULED OUT: [cd_Ind]
    and [cd_Construct] compare their instances positionwise at [Conv], with
    [cmp_universe_instance (compare_universe Σ Conv)], exactly as [cn_Const]
    does, mirroring [cumul_Ind] and [cumul_Construct] in
    [PCUICCumulativitySpec.v].  It is outside the specification of Lean, which
    this development targets, and it made [cumul_Ind] unsound; section 5 of
    [PCUICCongrRight.v] has the counterexample.  With no variance to consult
    there is nothing left for [napp] to index, so it disappears entirely.

    In the single-pair draft the variance created an overlap: [tApp (tInd i u) a]
    matched both the [tInd] spine rule and the application rule, which were not
    equivalent, since [cmp_global_instance] at napp 0 falls back on instance
    equality while at napp 1 may use variance.  THE STRATIFICATION REMOVED
    THAT OVERLAP already, and ruling out cumulativity makes the two agree
    outright.  [tInd] and [tConstruct] are still not neutral, so they never
    appear as the head of [cn_App], and a [tInd] spine can only be compared by
    [cd_Ind], with its full spine.  The stratification remains motivated by
    the need to walk the head's telescope to type the arguments.

    THIS IS WHERE THE TWO SYSTEMS PART.  [cumul_Ind] and [cumul_Construct] in
    PCUICCumulativitySpec.v have LOST their spines, precisely because the
    spine was the vehicle of inductive cumulativity and nothing else; there
    the arguments are compared by iterated [cumul_App].  Here the spine STAYS,
    for the reason just given: [cn_App] cannot peel arguments off a canonical
    head.  What the algorithmic rules gave up instead is the free list of
    argument types: [conv_spine], just below, walks the head's telescope, so
    the types are computed rather than guessed.

    With cumulativity gone, [pb] no longer survives a congruence at a non-sort
    type anywhere: it is consumed at [tSort] or [tProd], and [cd_Ind] /
    [cd_Construct] ignore it.  In particular lambda bodies are compared at [Conv]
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

    [cumul_Refl] carries a typing of the LEFT side only, and so did the older
    [cumul_Ind].  That suffices declaratively because [cumul_Sym] is a rule,
    so the symmetric statement is one constructor away.  Algorithmically [Sym]
    is not a rule, so proving it by induction requires rebuilding [cd_Ind]
    with the roles swapped, and that needs the right side typed, which no
    premise supplies.  Same for [cd_Construct], [cn_Case], [cn_Fix],
    [cn_CoFix].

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

    ** [conv_spine] is asymmetric, and for the same reason the neutral layers
       are

    [cs_cons] substitutes the LEFT argument into the codomain, so a spine read
    right to left ends at a DIFFERENT, though convertible, type.  A plain swap
       [conv_spine R S Γ T args args' T' -> conv_spine R S Γ T args' args T']
    is therefore not provable, and it is not a matter of the proof: the end
    type of a spine is DETERMINED by the head's type and the list substituted
    into it, so the swapped spine's end type is the one computed from [args'],
    which is [T'] only when the telescope is non dependent.  This is the same
    obstruction the neutral layers meet at [cn_App], and it is why (O5) has to
    carry an alignment premise at [cd_Ind] and [cd_Construct] rather than
    swapping the spine outright.  The old [All3 ... typs] premise avoided it
    only by letting both sides share a list of types that was tied to nothing.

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
     PCUICCumulativitySpec PCUICTyping PCUICReduction
     PCUICContextConversionTyp PCUICNormal.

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
(*  [whne] and [whnf] now live in Conversion/PCUICNormal.v, together with the  *)
(*  deterministic weak head reduction [whred1] they are the normal forms of.   *)
(*  They used to be defined here as a coarse over-approximation, which made    *)
(*  the weak head normal form of a term non-unique and left [cd_ne] of (O4)     *)
(*  waiting on confluence.  The sharp versions are indexed by [Σ] and [Γ],     *)
(*  since whether a [tRel] or a [tConst] is blocked depends on whether it has  *)
(*  a body there.                                                              *)
(* ========================================================================== *)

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
    (* The DETERMINISTIC weak head step, not an arbitrary [red1].  With an
       arbitrary step a term has many weak head normal forms and [cc_red]
       determines nothing; with this one it has at most one, by
       [whred1_det] and [whnf_whred1].  Everything [whred1] does is a [red1]
       step ([whred1_red1]), so the relation only shrinks. *)
    whred1 Σ Γ t v ->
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

(** ** [conv_spine]: comparing an argument spine against the head's type

    [cd_Ind] and [cd_Construct] KEEP their spines, unlike [cumul_Ind] and
    [cumul_Construct] in PCUICCumulativitySpec.v which have just lost theirs.
    The reason is not symmetry with the specification, it is that the
    algorithm compares WEAK HEAD NORMAL FORMS: the head of a canonical spine
    is not neutral, so [cn_App] cannot peel arguments off it and there is no
    other rule that would.

    What the two rules did NOT have to keep is the [All3 ... typs] they used
    to carry.  That premise compared [args] to [args'] at a list of types
    [typs] tied to the inductive's telescope by NO premise at all, so it said
    nothing about the spine; soundness went through only because both sides of
    the goal happened to share [typs].  This relation replaces it and threads
    the head's type instead: starting from the head's type it strips one
    [tProd] per argument, compares the two arguments at the domain, and
    substitutes into the codomain.  The result type is an output, which is why
    [cd_Construct]'s conclusion type is now DETERMINED by the spine rather
    than arbitrary.

    It is parameterised by the comparison relation [R] rather than mentioning
    [conv_check], for the same reason [cumul_mfixpoint], [cumul_predicate] and
    [cumul_branches] are: with the recursive relation appearing only as a
    parameter, Rocq's [Scheme] threads induction hypotheses through the nested
    premise. *)
Inductive conv_spine (R : context -> term -> term -> term -> Type)
                    (S : context -> term -> term -> Type) (Γ : context)
  : term -> list term -> list term -> term -> Type :=
| cs_nil T : conv_spine R S Γ T [] [] T
| cs_cons na A B a a' args args' T s :
    S Γ (tProd na A B) (tSort s) ->
    R Γ a a' A ->
    conv_spine R S Γ (B {0 := a}) args args' T ->
    conv_spine R S Γ (tProd na A B) (a :: args) (a' :: args') T.
Scheme All for conv_spine.

Lemma conv_spine_impl {R R' S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' ->
  (forall Δ t u A, R Δ t u A -> R' Δ t u A) ->
  conv_spine R' S Γ T args args' T'.
Proof.
  intros h hR. induction h; econstructor; eauto.
Defined.

Lemma conv_spine_length {R S Γ T args args' T'} :
  conv_spine R S Γ T args args' T' -> #|args| = #|args'|.
Proof. induction 1; cbn; congruence. Qed.

(** The same implication, but consuming the DEPENDENT lifting
    [conv_spine_all] that [Scheme] hands to the induction principle of
    [conv_whnf].  This is the shape every proof by induction on the
    conversion needs at [cd_Ind] and [cd_Construct]. *)
Lemma conv_spine_all_impl {R S R' Γ T args args' T'}
  {PR : forall Δ t u A, R Δ t u A -> Type}
  {PS : forall Δ t u, S Δ t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall Δ t u A (r : R Δ t u A), PR Δ t u A r -> R' Δ t u A) ->
  conv_spine R' S Γ T args args' T'.
Proof.
  intros hall hR. induction hall; econstructor; eauto.
Defined.

(** Mapping the dependent lifting itself, without collapsing it: what a proof
    needs when it has to hand the per-argument induction hypotheses on to
    something else, as (O5) hands them to the spine swap. *)
Lemma conv_spine_all_dep_impl {R S Γ T args args' T'}
  {PR PR' : forall Δ t u A, R Δ t u A -> Type}
  {PS : forall Δ t u, S Δ t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall Δ t u A (r : R Δ t u A), PR Δ t u A r -> PR' Δ t u A r) ->
  conv_spine_all R PR' S PS Γ T args args' T' h.
Proof.
  intros hall hR. induction hall; econstructor; eauto.
Defined.

(** The same, moving the ambient context as well: what (O12) needs, where the
    spine has to be rebuilt in a converted context. *)
Lemma conv_spine_all_move {R S R' S' Γ Δ T args args' T'}
  {PR : forall Δ0 t u A, R Δ0 t u A -> Type}
  {PS : forall Δ0 t u, S Δ0 t u -> Type}
  {h : conv_spine R S Γ T args args' T'} :
  conv_spine_all R PR S PS Γ T args args' T' h ->
  (forall t u A (r : R Γ t u A), PR Γ t u A r -> R' Δ t u A) ->
  (forall t u, S Γ t u -> S' Δ t u) ->
  conv_spine R' S' Δ T args args' T'.
Proof.
  intros hall hR hS. induction hall; econstructor; eauto.
Defined.

Local Unset Elimination Schemes.

(** ** conv_check: reduce the type and both terms, then dispatch.
    logrel-mltt's [_⊢_[conv↑]_∷_]. *)

Inductive conv_check {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

| cc_red : forall t u A B t' u' s,
    typing Σ Γ A (tSort s) ->
    red_typed typing Σ Γ (tSort s) A B ->  whnf Σ Γ B ->
    red_typed typing Σ Γ B t t' ->         whnf Σ Γ t' ->
    red_typed typing Σ Γ B u u' ->         whnf Σ Γ u' ->
    Σ ;;; Γ ⊢ t' ≤↓[pb] u' : B ->
    Σ ;;; Γ ⊢ t ≤↑[pb] u : A

(** ** conv_whnf: the type and both terms are weak head normal.
    logrel-mltt's [_⊢_[conv↓]_∷_]. *)

with conv_whnf {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* --- NO reflexivity rule; see design note, section 2 ---------------------- *)

(* --- the neutral layer, injected.  logrel-mltt's [ne-ins].  That rule also
       demands [Neutral A]; omitting it enlarges the relation, which is the
       safe direction, and it costs nothing in the easy direction. ---------- *)
(** logrel-mltt's [ne-ins], transcribed:

      [ne-ins : Γ ⊢ k ∷ N -> Γ ⊢ l ∷ N -> Neutral N -> Γ ⊢ k ~ l ↓! M ->
                Γ ⊢ k [conv↓] l ∷ N]

    Note what it does NOT say.  The inferred type [M] of the neutral
    comparison and the type [N] the conclusion is at are related by nothing at
    all: [N] comes from the two typing premises, and the only condition on it
    is that it be NEUTRAL.  An earlier version of this rule here read
    [t ~↓[Conv] u ▹ A -> t ≤↓[pb] u : A], reading the conclusion type off the
    comparison; that is what left type conversion (O4) stuck at this rule.

    ** The two extra [whne] premises on the SUBJECTS

    logrel-mltt does not carry them because it derives them: [ne~↑!] of
    Definition/Conversion/Whnf.agda reads [Neutral k × Neutral l] straight off
    a [~↑] derivation.  That extraction is not available here, and not for a
    superficial reason.  Three of the [conv_ne] rules have subjects PCUIC does
    not consider neutral: [cn_Rel] at a let bound variable, which [wh_rel]
    unfolds; [cn_Const] at a transparent constant, which [wh_delta] unfolds;
    and [cn_CoFix], whose subject is a value rather than a neutral, since a
    cofixpoint is unfolded only when a [tCase] or a [tProj] demands it.
    logrel-mltt has none of the three.

    So neutrality is carried rather than derived, exactly as [cn_App] carries
    its own for the analogous reason.  It is what (O14) consumes: the type of a
    NEUTRAL is unique up to conversion, and without the neutrality that
    principle is false.  Recovering the extraction instead would mean
    constraining [cn_Rel] and [cn_Const] and moving [cn_CoFix] to the whnf
    layer; that is recorded as an option at (O14) rather than taken.  The
    cofixpoint half of it has since been forced for an independent reason:
    [cd_CoFix] above now does the work at the whnf layer, and [cn_CoFix] is
    kept only as an unreachable leftover. *)
| cd_ne : forall t u A M,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    whne Σ Γ A ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : A

(** logrel-mltt keeps a separate judgement for TYPES, whose neutral rule is
    [ne : Γ ⊢ K ~ L ↓! U -> Γ ⊢ K [conv↓] L].  Here types are compared at a
    sort by the same judgement, so that rule appears as a second neutral case:
    [cd_ne] above cannot cover it, since a sort is not neutral.

    ** Why the inferred type is EXISTENTIAL here and pinned in [ne]

    [ne] pins it: the comparison is at [Univ r lU] and so is the conclusion.
    That is sound there because logrel-mltt has one universe per level and
    [U≡A-whnf] of Definition/Typed/Consequences/Equality.agda says a weak head
    normal form equal to [Univ r lU] IS [Univ r lU], syntactically.  PCUIC has
    a lattice of sorts instead, and [cd_Sort] relates [tSort s] to a
    syntactically different [tSort s'], so the pinned form is REFUTED by (O4).

    The counterexample, with [Γ = [f : Nat -> Type0, n : Nat]]: take
    [t = tApp (tRel 1) (tRel 0)] and [u = tApp (tRel 1) (tApp (tLambda _ Nat (tRel 0)) (tRel 0))].
    Both are neutral, [cn_App] compares their arguments at the checking layer,
    which reduces the redex away, and the inferred type is [tSort s0].  So the
    pinned rule gives [t ≤↓[Conv] u : tSort s0].  Both terms also have type
    [tSort s1] for [s0 < s1], so (O4) demands [t ≤↓[Conv] u : tSort s1], and no
    rule produces it: [cd_PI] needs [tSort s1] irrelevant, [cd_ne] needs
    [tSort s1] neutral, and the pinned rule needs the inferred type to be
    [tSort s1], which it is not, the inferred type being the unique weak head
    normal form of the type [cn_App] reads off.  (The counterexample was
    written when a generic reflexivity rule was still present; it ruled that
    rule out by [t] and [u] being distinct terms, and it survives that rule's
    removal unchanged.)

    So this rule takes the shape of [ne-ins] instead, with [Neutral N] replaced
    by "N is a sort", which is the SPLIT the reference forces on any port that
    has a single judgement indexed by a type.  The three neutral rules
    ([cd_ne], [cd_ne_type], [cd_ne_ind]) are then uniform, and one (O14)
    discharges all three. *)
| cd_ne_type : forall t u s M,
    typing Σ Γ t (tSort s) ->
    typing Σ Γ u (tSort s) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : tSort s

(** logrel-mltt's [ℕ-ins], which compares two NEUTRALS at an inductive type.
    It is stated there once, at [ℕ], because that development has exactly one
    inductive type; here it is a rule about an arbitrary applied inductive.
    [cd_ne] cannot cover it, since an applied inductive is a value and not
    neutral, and [cd_Construct] covers only canonical terms, so without this
    rule two neutrals of inductive type could not be compared at all.

    The inferred type is existential for the same reason as in [cd_ne_type],
    and the counterexample is the same one with [list nat] in place of
    [tSort s0]: [cd_Ind] relates [mkApps (tInd i u) args] to a syntactically
    different [mkApps (tInd i u') args'], where [ℕ≡A] leaves logrel-mltt no
    room to differ.  [cd_eta_record] is an escape only at RECORD types. *)
| cd_ne_ind : forall t u i univ args M,
    typing Σ Γ t (mkApps (tInd i univ) args) ->
    typing Σ Γ u (mkApps (tInd i univ) args) ->
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M ->
    Σ ;;; Γ ⊢ t ≤↓[pb] u : mkApps (tInd i univ) args

(* --- proof irrelevance.  Verbatim [cumul_PI].  A checker resolves the
       overlap with every other rule by testing irrelevance of the whnf of the
       type first, before looking at the terms at all.

       This rule STAYS, and the contrast with the removed [cd_Refl] is not a
       judgement call made here: it corresponds to [_⊢_~_↑%_^_] of
       Conversion.agda.  Both rules relate arbitrary terms, but this one is
       GUARDED by a decidable condition on the TYPE, which is the form of
       syntax-directedness this system has, whereas [cd_Refl] was guarded by
       nothing.  A rule may overlap others when a condition on the type says
       when it applies.

       One divergence from the reference, recorded so the two are not read as
       identical in placement: there the irrelevant comparison lives in the
       NEUTRAL family, [~↑%], while this is a rule of [conv_whnf].  That is the
       safe direction, since it relates at least as much, and two non-neutral
       terms of an irrelevant type are related either way. ------------------ *)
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
    whnf Σ Γ t -> whnf Σ Γ u ->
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
    whnf Σ Γ t -> whnf Σ Γ u ->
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
   what [cumul_Prod] does not carry; see design note, section 7.

   The conclusion type is [tSort S] under a universe bound, and NOT the pinned
   [tSort (Sort.sort_of_product s1 s2)], for the reason spelled out at
   [cd_Sort] just above: a syntactically pinned sort index gives the comparison
   at one index and at no other, which refutes (O4).  [cd_Sort] was unpinned
   when that was found; this rule was overlooked, and (O4)'s case analysis on a
   type comparison at a sort walks straight into it.  [cumul_Prod] in the
   specification stays pinned, since the specification has [cumul_Cumul] to
   re-index and the algorithmic system deliberately does not. *)
| cd_Prod : forall na na' a a' b b' s1 s2 S,
    eq_binder_annot na na' ->
    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    lift_typing typing Σ Γ (j_vass_s na' a' s1) ->
    wf_sort Σ (Sort.sort_of_product s1 s2) -> wf_sort Σ S ->
    compare_sort Σ Cumul (Sort.sort_of_product s1 s2) S ->
    Σ ;;; Γ ⊢ a ≤↑[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤↑[pb] b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na a b ≤↓[pb] tProd na' a' b' : tSort S

(* Inductives.  Stated on the collected spine; this is where [napp] used to
   live, and the stratification guarantees this rule and not an iterated
   [cn_App] is what applies.  Mirror typing premise for symmetry.  The
   instances are compared POSITIONWISE at [Conv], not through the
   declaration's variance: inductive cumulativity is ruled out, matching
   [cumul_Ind] in [PCUICCumulativitySpec.v], so [pb] is inert here.

   The spine is compared by [conv_spine] against the declared arity
   [idecl.(ind_type)@[u]], NOT by an [All3] at a free list of types.  The old
   premise left the types unconstrained, which is why (O3) could only close
   this case by handing the same list to the specification's rule; now the
   types are computed from the arity and (O3) is an induction.

   ** Why the conclusion sort is NOT the sort the spine ends at

   The spine ends at [tSort s], the arity's own conclusion, and the rule
   concludes at [tSort S] under [compare_sort Σ Cumul s S].  Pinning [S] to
   [s] would make the rule INCOMPLETE, not merely awkward to reason about:
   the type index of the checking layer is a weak head normal form of the
   subject's type, and [type_Cumul] can have raised that sort, so [list nat]
   is legitimately compared at [Type@{1}] while its arity ends at [Type@{0}].
   Carrying the bound is the move [cd_Sort] already makes for exactly this
   reason, and (O3) closes the gap between the two by [cumul_Cumul] over
   [cumul_Sort], the same way it closes [cd_Sort]. *)
| cd_Ind : forall i u u' s S args args' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤↑[Conv] v : A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    wf_sort Σ s -> wf_sort Σ S ->
    compare_sort Σ Cumul s S ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
    typing Σ Γ (mkApps (tInd i u') args') (tSort S) ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤↓[pb] mkApps (tInd i u') args' : tSort S

(* --- constructors, at an inductive type -----------------------------------
   The spine is walked against [type_of_constructor mdecl cdecl (i, k) u] and
   ends at [T].  The conclusion is still at an arbitrary [A], and the rule
   carries the RE-INDEXING from [T] to [A] itself, which is exactly what
   [cd_CoFix] does with [dtype decl]; read the design note there.  Pinning
   [A := T] would break (O4) and would make the rule incomplete for the same
   reason spelled out at [cd_Ind] just above.  The two typing premises are
   kept, for symmetry and because deriving them is spine inversion. ------- *)
| cd_Construct : forall i k u u' A T s args args' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤↑[Conv] v : A0) (typing Σ) Γ
      (type_of_constructor mdecl cdecl (i, k) u) args args' T ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ T ≤↑[Cumul] A : tSort s ->
    typing Σ Γ (mkApps (tConstruct i k u) args) A ->
    typing Σ Γ (mkApps (tConstruct i k u') args') A ->
    Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args ≤↓[pb] mkApps (tConstruct i k u') args' : A

(* --- cofixpoints, at an arbitrary type ------------------------------------ *)
(** A bare cofixpoint is a VALUE, not a neutral.  [whnf_tCoFix] of
    Conversion/PCUICNormal.v makes it a weak head normal form, [whred1_tCoFix]
    says it never steps, and [whne] has no [tCoFix] rule, deliberately: a
    cofixpoint is unfolded only when a [tCase] or a [tProj] demands it, which
    is [wh_cofix_case] and [wh_cofix_proj] and not a step of the cofixpoint
    itself.  So the congruence has to live HERE, at the whnf layer, and not at
    the neutral layer where [cn_CoFix] puts it: [cc_red] cannot reduce a
    cofixpoint away, and none of [cd_ne], [cd_ne_type], [cd_ne_ind] can take
    it, since all three demand [whne] subjects.  Without this rule two
    DISTINCT cofixpoints with convertible bodies are related by no rule at
    all, while [cumul_CoFix] relates them, so (O8) fails at that rule and (O9)
    fails with it.  See TO_REVIEW.md section 65.

    ** Why the conclusion is at an arbitrary [A] and not at [dtype decl]

    The premises up to [cumul_mfixpoint] are [cn_CoFix]'s own, unchanged.  The
    last two are the point of the design.  [cumul_CoFix] in the specification
    concludes at [decl.(dtype)], so a rule concluding at an arbitrary [A] with
    only two typing premises would NOT map onto it, and (O3) would be left
    needing uniqueness of types.  Instead the rule carries the RE-INDEXING
    itself, algorithmically, exactly the way [cd_Sort] carries
    [compare_sort Σ Cumul (Sort.super s') S] and concludes at [tSort S] rather
    than at the pinned sort; read the design note at [cd_Sort] above, this is
    the same move for the same reason.

    (O3) then closes this case by [cumul_CoFix] followed by [cumul_Cumul],
    using (O3) recursively on the last premise, and no new gap appears.
    (O8)'s [cumul_CoFix] case closes by taking [A := decl.(dtype)] and the last
    premise by reflexivity of the checking layer at [decl.(dtype)], whose
    type-at-a-sort comes from the [on_def_type] premise. *)
| cd_CoFix : forall mfix mfix' idx decl A s,
    nth_error mfix idx = Some decl ->
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
    wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
    cumul_mfixpoint (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) Γ mfix mfix' ->
    typing Σ Γ A (tSort s) ->
    Σ ;;; Γ ⊢ decl.(dtype) ≤↑[Cumul] A : tSort s ->
    Σ ;;; Γ ⊢ tCoFix mfix idx ≤↓[pb] tCoFix mfix' idx : A

(** ** conv_ne: the spine walk on neutrals, INFERRING the type.
    logrel-mltt's [_⊢_~_↑_].  [pb] is inert here and always instantiated at
    [Conv]; it is a parameter only because Rocq requires the members of a
    mutual inductive to share their parameters. *)

with conv_ne {cf : checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) (Γ : context) (pb : conv_pb) : term -> term -> term -> Type :=

(* logrel-mltt's [var-refl], verbatim:

     var-refl : Γ ⊢ var x ∷ A -> x ≡ y -> Γ ⊢ var x ~ var y ↑ A

   The type comes from a TYPING premise and not from [nth_error Γ n].  That is
   the reference's own choice and it is kept deliberately; see the discussion
   at (O14), which records why reading the type off the context is the wrong
   repair for the non-principality it causes.  Two things it buys here.  The
   inferred type does not move under context conversion, so (O12) can be
   stated with the inferred type fixed, and the [cn_Rel] case of (O12) closes
   by [context_cumulativity_typing] alone, a typing premise being closed under
   conversion of its type by [type_Cumul]. *)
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
   is already a whnf and can be read as a [tProd].

   The two [whne] premises keep the rule inside the NEUTRALS.  Without them it
   compares [tApp t a] with [tApp t' a'] whenever the heads are related,
   including when the head is a fixpoint about to fire, and then the
   application is a redex rather than a neutral.  logrel-mltt does not meet
   this: it has no fixpoint node, and its [natrec] takes all its arguments at
   once, so an application there is neutral as soon as its head is.

   It has to be [whne] of the whole application rather than a condition on the
   head alone.  A fixpoint waiting for exactly one more argument does not fire
   on a NEUTRAL argument, so excluding fix-headed heads outright would lose
   those comparisons; and it does not fire on a lambda either, but such a term
   is ill typed and is not neutral, so a condition mentioning only the head
   cannot separate the two.  Both are recorded rather than derived, which
   costs nothing where the rule is used: [cc_red] hands [conv_whnf] weak head
   normal forms, and a weak head normal form whose head is a fixpoint is
   already one of the stuck cases of [whne]. *)
| cn_App : forall t t' a a' na A B s,
    typing Σ Γ (tProd na A B) (tSort s) ->
    Σ ;;; Γ ⊢ t ~↓[Conv] t' ▹ tProd na A B ->
    Σ ;;; Γ ⊢ a ≤↑[Conv] a' : A ->
    whne Σ Γ (tApp t a) -> whne Σ Γ (tApp t' a') ->
    Σ ;;; Γ ⊢ tApp t a ~↑[pb] tApp t' a' ▹ B {0 := a}

(* The FOUR MIRROR premises, at the right-hand predicate [p'], are what
   symmetry (O5) needs and what [cumul_Case] does not carry; the reasoning is
   design note section 7, where [cd_Prod] carries
   [lift_typing typing Σ Γ (j_vass_s na' a' s1)] for exactly this reason, and
   [cd_Ind] and [cd_Construct] carry theirs.  Without them, swapping the two
   sides leaves the rule's typing premises stranded on the wrong predicate and
   [cn_Case] cannot be rebuilt at all.  (O3) discharges them by not using
   them, as it already does for the other three.

   The FOURTH is the SCRUTINEE mirror, and it was missing.  The rule used to
   mirror the return type judgement, [case_side_conditions] and
   [case_branch_typing] at [p'] and stop there, but the scrutinee premise is
   the only one mentioning both the scrutinee and the indices, so nothing tied
   [indices'] to [c'] and the swapped rule's scrutinee premise could not be
   built even with all three induction hypotheses in hand: the induction
   hypothesis at the scrutinee delivers the swapped comparison at whatever
   type IT infers, and identifying that with the [p'] spine is exactly what is
   missing.  [hCaseSym_entails_scrutinee_swap] of Conversion/PCUICSymAudit.v
   derives this premise from the parked [hCaseSym] and a [cn_Case] derivation
   alone, which is the machine checked form of "it is what that hypothesis was
   really assuming"; see TO_REVIEW.md sections 56 and 58.  It is stated in the
   SWAPPED orientation, [c'] against [c], because that is the orientation
   [case_swap_data] and [cn_Case_sym] consume, and because in the forward
   orientation it would say nothing that the forward premise does not already
   say. *)
| cn_Case : forall ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    typing Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p ps mdecl idecl ptm brs ->
    typing Σ (Γ ,,, predctx') p'.(preturn) (tSort ps) ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                         typing Σ Γ ci p' ps mdecl idecl indices' predctx' ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
                       typing Σ Γ ci p' ps mdecl idecl ptm' brs' ->
    cumul_predicate (fun Γ t u A => Σ ;;; Γ ⊢ t ≤↑[Conv] u : A) (compare_universe Σ Conv) Γ p p' pty ps ->
    Σ ;;; Γ ⊢ c ~↓[Conv] c' ▹ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    Σ ;;; Γ ⊢ c' ~↓[Conv] c ▹ (mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices')) ->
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

(** UNREACHABLE, and kept only because removing it is a separate, purely
    subtractive change that would need its unreachability proved first.  Its
    conclusion can only be consumed by [cd_ne], [cd_ne_type] and [cd_ne_ind],
    all three of which demand [whne] subjects, or by [cn_App], whose own
    [whne] premise then fails; and a bare [tCoFix] is NOT [whne], [whne]
    having no [tCoFix] rule.  So this rule covers nothing.  The rule that does
    the work is [cd_CoFix] in [conv_whnf] above; see the note there and
    TO_REVIEW.md section 65. *)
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
    whnf Σ Γ B ->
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

(* ========================================================================== *)
(** * Adapters for the nested premises                                        *)
(*                                                                            *)
(*  [conv_mutrect] hands the induction hypothesis for a nested [All3], [All2]  *)
(*  or [Alli] premise as the parametricity lifting [Scheme All] generates for  *)
(*  it, which is a second structure over the first rather than a hypothesis    *)
(*  per element.  These turn one into the other.                               *)
(* ========================================================================== *)

Lemma All3_all_impl {A B C} {R : A -> B -> C -> Type}
  {PR : forall a b c, R a b c -> Type} {Q : A -> B -> C -> Type}
  {l l' l''} {a : All3 R l l' l''} :
  All3_all A B C R PR l l' l'' a ->
  (forall x y z r, PR x y z r -> Q x y z) ->
  All3 Q l l' l''.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma All2_all_impl {A B} {R : A -> B -> Type}
  {PR : forall a b, R a b -> Type} {Q : A -> B -> Type}
  {l l'} {a : All2 R l l'} :
  All2_all A B R PR l l' a ->
  (forall x y r, PR x y r -> Q x y) ->
  All2 Q l l'.
Proof. intros h H. induction h; constructor; eauto. Qed.

Lemma Alli_all_impl {A} {P : nat -> A -> Type}
  {PP : forall n a, P n a -> Type} {Q : nat -> A -> Type}
  {n l} {a : Alli P n l} :
  Alli_all A P PP n l a ->
  (forall i x r, PP i x r -> Q i x) ->
  Alli Q n l.
Proof. intros h H. induction h; constructor; eauto. Qed.

(** Reflexivity is a THEOREM of this system and not a rule, and it is not
    provable at the level of generality this file works at: the two lemmas
    [conv_whnf_refl] and [conv_check_refl] that used to stand here were the
    generic reflexivity rule and one [cc_red] on top of it, and they went with
    it.  Both were parametric in [typing], and no proof of either can be:
    every remaining rule of [conv_whnf] constrains the SHAPE of the type or of
    the subject, so reflexivity has to case on a weak head normal form, and
    producing one needs normalisation of the concrete [typing].

    What replaces them is [AlgoReflStatement] of
    Conversion/PCUICAlgoConvComplete.v, at the concrete [typing] and under
    [NormalizationIn Σ], together with the derivation of the whnf-layer form
    from it there.  See the design note, section 2. *)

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

  (** (O2) One STRATEGY step is a conversion in the declarative system: the
      workhorse of the easy direction.  Not free: every [whred1] rule has a
      matching [cumulSpec0] rule, but the [cumulSpec0] one carries typing
      premises that [whred1] does not, and concludes at the natural type of the
      redex rather than at an arbitrary [A].

      Stated at [whred1] rather than at [red1], which is what [red_typed] now
      carries.  That is strictly easier: [whred1] has no congruence under a
      binder and none inside a fixpoint's definitions, so the four cases
      ([fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body]) that
      needed subject reduction simply do not arise. *)
  Definition Whred1CumulSpecStatement :=
    forall (Σ : global_env_ext) Γ t u A,
      wf Σ -> Σ ;;; Γ |- t : A -> whred1 Σ Γ t u ->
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
      design note, section 6.

      PROVED, in Conversion/PCUICAlgoConvType.v as [algo_type_conversion],
      under seven named hypotheses and nothing else.  Stating it over the
      ALGORITHMIC comparison of the two types rather than the declarative one
      is what makes it tractable: casing on that comparison hands over the
      shape of both types AND the comparisons of their components, so neither
      logrel-mltt's Consequences/Equality.agda nor Pi injectivity is needed. *)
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
      ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
  (* The residual comparison of the two inferred types is the ALGORITHMIC [≤A]
     and not the declarative [≤S], which is where this statement differs from
     logrel-mltt's [sym~↑], and deliberately.

     Its [sym~↑] returns the declarative [Γ ⊢ A ≡ B], and pays for that in the
     [app-cong] case: the head's symmetric comparison then infers a type only
     DECLARATIVELY equal to [Π F ▹ G], so recovering a product out of it needs
     [Π≡A] of Definition/Typed/Consequences/Equality.agda and then
     [injectivity].  Symmetry.agda imports both.

     With the algorithmic residual, [cn_App] instead cases on
     [tProd na A B ≤A[Conv] C : tSort s] with [conv_check_tProd_inv], which
     hands over the shape of [C] AND the comparisons of its domain and
     codomain in one step.  This is exactly the move that made (O4) free of Pi
     injectivity, and it works here for the same reason.

     What it costs is weak head normalisation of the type of a variable, since
     [cc_red] can only produce a reflexive comparison by exhibiting a weak head
     normal form.  That was the reason recorded for preferring [≤S] here, and
     it no longer bites: Conversion/PCUICWhnfProgress.v, [red_typed_to_whnf],
     produces the [red_typed] sequence from termination, progress and (O1) at
     [whred1], and (O8) has to build [cc_red] derivations anyway. *)

  (** (O6) [Conv] is contained in [Cumul].

      PROVED, in Conversion/PCUICAlgoConvProps.v as [conv_implies_cumul],
      under no hypothesis beyond [cf] and [Σ].  The note below describes what
      the proof is and is kept for that; it is not a statement of work
      outstanding.  Not recording the proof here once cost a round of
      duplicated effort, which is why this paragraph is now first.

      Upstream this is
      [eq_term_leq_term], a one-line [eq_term_upto_univ_impl].  Typed it is a
      mutual induction over [conv_mutrect] plus
      [compare_sort Σ Conv ⊆ compare_sort Σ Cumul].  [cd_Ind] and
      [cd_Construct] cost nothing, since their universe premise is at [Conv]
      whatever [pb] is. *)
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

  (** (O11) [whnf] used to be a coarse over-approximation defined in this file,
      and this statement was a placeholder for sharpening it.  That is DONE:
      Conversion/PCUICNormal.v has the sharp [whnf], the deterministic weak
      head reduction [whred1] it is the normal form of, and the two facts the
      sharpening was for, [whred1_det] and [whnf_whred1].  Together they say a
      term has at most one weak head normal form, which is what [cd_ne] of (O4)
      was waiting on.

      What remains under this number is the other half, PROGRESS: a well typed
      term is either a weak head normal form or it steps.  That is what makes
      [cc_red] constructible, so it is needed for completeness (O8) but NOT for
      (O4), which only needs uniqueness.  It is genuinely hard: the [tCase],
      [tProj] and [tFix] cases need that a well typed scrutinee of inductive
      type is a constructor application or neutral. *)
  Definition WhnfProgressStatement :=
    forall (Σ : global_env_ext) Γ t A,
      wf Σ -> Σ ;;; Γ |- t : A ->
      whnf Σ Γ t + (∑ v, whred1 Σ Γ t v).

  (** (O14) The type of a NEUTRAL is unique up to conversion, together with
      the consequence [cd_ne] asks of soundness (O3).

      ** Where this comes from

      It is logrel-mltt's [neTypeEq], of
      Definition/Typed/Consequences/NeTypeEq.agda:

        neTypeEq : Neutral t -> Γ ⊢ t ∷ A -> Γ ⊢ t ∷ B -> Γ ⊢ A ≡ B

      and it is exactly what discharges [ne-ins] in that development's
      soundness proof, Definition/Conversion/Soundness.agda:

        soundnessConv↓Term (ne-ins t u x x₁) =
          let whnfM , neA , neB = ne~↓! x₁
              X = soundness~↓! x₁
              _ , t∷M , _ = syntacticEqTerm X
              _ , M≡A' = neTypeEq neA t∷M t
          in conv X M≡A'

      Three things to read off that.  The principle is about TYPING, not about
      the algorithmic conversion: nothing in it mentions [~↑] or [~↓].  It is
      restricted to a NEUTRAL subject, the neutrality being supplied by [ne~↓!],
      which is [conv_ne_whnf_neutral] here.  And only the LEFT term's two
      typings are used, so the [u : A] premise this statement used to carry is
      not needed.

      ** A correction, twice over

      This statement first read "the inferred type of a neutral is below every
      type the term has", which is false as stated: [cn_Rel] takes an arbitrary
      typing premise and so infers whatever type the derivation chose, and with
      [Γ = [x : Type0]] it infers [Type1] as readily as [Type0].

      It was then replaced by an unrestricted re-indexing principle, carrying a
      note that logrel-mltt gets this step for free because types there are
      unique.  That note was wrong.  [neTypeEq] is a real theorem there, proved
      by induction on the neutral with inversion of typing, and its application
      case needs Pi injectivity
      ([Definition.Typed.Consequences.Injectivity]) and substitution in a type
      equality.  PCUIC's version needs the same two, which are the standing hard
      lemmas of this branch; it is not free here either, but it is no worse.

      ** Why [cn_Rel] keeps its typing premise

      The tempting repair is to make [cn_Rel] read [lift0 (S n) decl.(decl_type)]
      off [nth_error Γ n], so that the inferred type is principal by
      construction and the original (O14) becomes provable.  It is the wrong
      repair, for two reasons.

      The reference does not do it: [var-refl] takes a typing premise, and
      principality is recovered downstream by [varTypeEq] inside [neTypeEq],
      which inverts the two typing derivations rather than constraining the
      conversion rule.  Principality of a neutral's type is a property of
      TYPING, so it is not something the shape of the [cn_XXX] rules has to
      secure.

      And it would cost (O12).  With the type read off the context, the
      inferred type moves when the context does, so (O12) could only be stated
      existentially at the two neutral layers; then [cd_ne_type] and
      [cd_ne_ind], which pin the inferred type to the conclusion type, would no
      longer be provable from it, and the whole [ne] / [ℕ-ins] shape the
      reference uses at the whnf layer would have to go back to typing premises
      plus carried neutrality.  Nothing is gained for that.

      ** Where the neutrality comes from

      The statement needs [whne Σ Γ t], and [cd_ne] now carries it; see the
      note at that rule.  logrel-mltt derives it instead, by [ne~↑!] of
      Definition/Conversion/Whnf.agda.  That extraction could be recovered here
      at a price: [cn_Rel] would have to exclude a let bound variable and
      [cn_Const] a transparent constant, both of which weak head reduction
      unfolds, and [cn_CoFix] would have to move to the whnf layer, a bare
      cofixpoint being a value rather than a neutral.  Carrying the premise is
      cheaper, and is what [cn_App] already does.  The cofixpoint clause is no
      longer hypothetical: [cd_CoFix] of [conv_whnf] now carries the
      cofixpoint congruence, [cn_CoFix] being unreachable, so nothing here
      depends on a cofixpoint being neutral. *)
  Definition NeTypeEqStatement :=
    forall (Σ : global_env_ext) Γ t A B,
      wf Σ -> whne Σ Γ t ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
      ∑ s, Σ ;;; Γ ⊢ A ≤S[Cumul] B : tSort s.

  (** The consequence, [cd_ne]'s obligation.  The comparison of the two types
      is asked at [Cumul] because that is the side [cumul_Cumul] consumes; the
      statement above is universally quantified in [A] and [B], so instantiating
      it both ways gives the equality when it is wanted. *)
  Definition ConvTypeIndependenceStatement :=
    forall (Σ : global_env_ext) Γ t u M A,
      wf Σ -> whne Σ Γ t ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : M ->
      Σ ;;; Γ |- t : A ->
      Σ ;;; Γ ⊢ t ≤S[Conv] u : A.

  (** (O12) Stability under context conversion, which symmetry at [cd_Prod]
      needs: the codomain premise lives in [Γ ,, vass na a] and the swapped
      rule needs it in [Γ ,, vass na' a']. *)
  (* Restated with the hypotheses the analysis in TO_REVIEW.md section 13
     showed it needs, and which are now all available:

     - the DECORATED context relation [cumul_ctx], because every rule carries
       typing derivations and [context_cumulativity_typing] is what moves
       those; a relation carrying only [conv_check] derivations, as this
       statement used to have, is not strong enough to feed it;
     - [wf_local Σ Δ], for the same reason;
     - [ctx_bodies_eq Δ Γ], because the strategy is context sensitive at
       [wh_rel], which unfolds the body stored at a variable, and [whne_tRel]
       is blocked exactly when there is none.  The intended client, [cd_eta_fun]
       under type conversion, extends by a [vass], so this costs it nothing.

     The third obstruction section 13 recorded, [cn_Rel] reading its type off
     the context, is gone: that rule now takes its type from a typing premise. *)
  Definition ContextConversionStatement :=
    forall (Σ : global_env_ext) Γ Δ pb t u A,
      wf Σ ->
      cumul_ctx Σ Δ Γ ->
      wf_local Σ Δ ->
      ctx_bodies_eq Δ Γ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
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
(*     SURVIVE, WEAKENED, AND THE REFLEXIVITY ONES MOVE.  None can remain a   *)
(*     [Reflexive] typeclass instance: the relations are ternary.  The         *)
(*     [wf_local] ones become plain lemmas conditional on [wf_local].  The     *)
(*     reflexivity ones are not lemmas of this file at all any more: with no   *)
(*     [cd_Refl] rule, reflexivity is [AlgoReflStatement] of                   *)
(*     Conversion/PCUICAlgoConvComplete.v and rests on normalisation.  The     *)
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
(*       [cd_Construct], and its length is forced by [conv_spine] walking    *)
(*       the head's telescope, one [tProd] per argument.                      *)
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
