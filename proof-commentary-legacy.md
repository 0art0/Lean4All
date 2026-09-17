# Archived proof commentary: legacy conversion proofs

Long design explanations and proof-development notes moved out of Rocq comments
on 2026-09-17. The source keeps short explanations of purpose, hypotheses, and
proof invariants. This archive preserves the original wording and formulas from
commit `73ab08c6`; expand an entry to read it.

**Historical material, not a current list of assumptions.** Some entries describe
abandoned definitions, refer to old numbered review sections, or call a result
open that a later module proves. In particular, older discussions of inductive
spines, universe comparison, and irrelevant-case reduction may describe rules
that have since changed. Original line numbers identify the extracted comments
in that commit, not the current files. For the actual assumptions, read the
current definitions and theorem signatures, including their section parameters;
`Print Assumptions` alone does not show those parameters.

The [other commentary archive](proof-commentary.md) covers the remaining modules.
[Development notes](DEVELOPMENT-NOTES.md) record moved statements, and
[deep normalization](deep-normalization.md) gives the normalization overview.

## Modules

- [PCUICNormalLegacy](#pcuicnormallegacy)
- [PCUICAlgoConv](#pcuicalgoconv)
- [PCUICAlgoConvProps](#pcuicalgoconvprops)
- [PCUICAlgoConvCtx](#pcuicalgoconvctx)
- [PCUICOpenStatements](#pcuicopenstatements)
- [PCUICAlgoConvType](#pcuicalgoconvtype)
- [PCUICAlgoConvSubst](#pcuicalgoconvsubst)
- [PCUICAlgoConvRenameIota](#pcuicalgoconvrenameiota)
- [PCUICAlgoConvRename](#pcuicalgoconvrename)
- [PCUICAlgoConvSound](#pcuicalgoconvsound)
- [PCUICSoundnessOf](#pcuicsoundnessof)
- [PCUICConvAssembly](#pcuicconvassembly)
- [PCUICAlgoConvSymFix](#pcuicalgoconvsymfix)
- [PCUICWhnfProgress](#pcuicwhnfprogress)
- [PCUICWhredSR](#pcuicwhredsr)
- [PCUICAlgoConvSym](#pcuicalgoconvsym)
- [PCUICWhnfTypeShape](#pcuicwhnftypeshape)
- [PCUICAlgoConvEta](#pcuicalgoconveta)
- [PCUICAlgoConvComplete](#pcuicalgoconvcomplete)
- [PCUICAlgoConvTrans](#pcuicalgoconvtrans)
- [PCUICAlgoConvLegacyIncomplete](#pcuicalgoconvlegacyincomplete)
- [PCUICSymAudit](#pcuicsymaudit)
- [PCUICNoBlock](#pcuicnoblock)
- [PCUICNormalBridge](#pcuicnormalbridge)
- [PCUICSubstAudit](#pcuicsubstaudit)

## PCUICNormalLegacy

[Current source](pcuic/theories/Conversion/Legacy/PCUICNormalLegacy.v)

<details>
<summary>Original line 2: Weak-head normal forms and reduction used by the legacy conversion proofs</summary>

```text
(** LEGACY PRESENTATION. The metatheory below concerns the former strategy,
    which treats every case on a neutral scrutinee as neutral and restricts
    irrelevant iota to constructor scrutinees. It does not establish properties
    of the corrected mutual presentation in PCUICNormal.v. Kept explicitly
    separate while that presentation's metatheory is developed. In particular,
    arbitrary-renaming stability below does not carry over to deep-normal-form
    disequality tests. *)
(** * Weak head normal forms and a DETERMINISTIC weak head reduction.

    Upstream's [PCUICNormal.v] and [safechecker/PCUICSafeReduce.v] are not on
    this branch.  This file is the part of them the typed conversion needs.

    ** Why a strategy rather than confluence

    The algorithmic conversion of [Conversion/Legacy/PCUICAlgoConv.v] reduces the type
    and both terms to weak head normal form before comparing them ([cc_red]).
    For that to determine anything, a term must have at most ONE weak head
    normal form.  There are two ways to get that:

    - confluence of [red1], which on this branch means local confluence plus
      Newman's lemma over the normalization assumption of [PCUICSN.v], i.e. a
      critical-pair analysis over all thirty rules of [red1];
    - fixing a strategy, so that reduction is deterministic and uniqueness is
      immediate.  This is what [logrel-mltt] does and what this file does.

    [whred1] is a SUB-RELATION of [red1]: everything it does is a legitimate
    reduction ([whred1_red1]), it never reduces under a binder, and from any
    term at most one step is possible ([whred1_det]).  A [whnf] does not step
    at all ([whnf_whred1]), so a term has at most one weak head normal form.

    ** How [whred1] restricts [red_iota_irrel]

    [red_iota_irrel], the rule that computes a match whose SCRUTINEE has an
    irrelevant type, IS a strategy step here, in a restricted form:
    [wh_iota_irrel] fires only on a CONSTRUCTOR spine.

    The rule cannot be taken verbatim: [red_iota_irrel] applies to an
    arbitrary scrutinee, so as stated it overlaps with the [wh_case]
    congruence and with [wh_cofix_case], and no deterministic relation can
    contain it.  Nor can it be dropped, and that is worth spelling out,
    because the tempting argument for dropping it is WRONG.  The argument says
    that proof irrelevance is not a reduction in the operational sense, the
    algorithmic conversion handling it at the comparison layer in [cd_PI].
    But [cd_PI] asks that the type OF THE COMPARISON be irrelevant, whereas
    [cumul_iota_irrel] asks that the type of the SCRUTINEE be irrelevant and
    says nothing about the type of the match.  Where the scrutinee is
    irrelevant and the [tCase] itself is RELEVANT, [cd_PI] does not apply at
    all and the match genuinely has to compute: it projects the fields of the
    single constructor out of the scrutinee, which is sound precisely because
    a proposition has one constructor, so no case analysis is performed.
    Without the rule, a well typed [tCase] on a constructor spine of
    irrelevant type would be neither reducible ([wh_iota] asks for a RELEVANT
    scrutinee type) nor a normal form.

    So the restriction is about determinism only, and it is the least one that
    buys it.  Firing at a constructor spine is disjoint from [wh_case] because
    a constructor spine does not step, from [wh_cofix_case] by the head, and
    from [wh_iota] by the operational selector, which is [Some Relevant] there
    and not here.  Restricting instead to a
    scrutinee in weak head normal form would NOT do: a neutral scrutinee of
    irrelevant type makes the match itself neutral by [whne_tCase], and the
    rule would then apply to a normal form.

    The rule does NOT ask that the [tCase]'s own type be relevant.  It is
    sound without it, [red_iota_irrel] carrying no such premise, and it must
    not ask for it: what the rule is here for is that a well typed match on a
    constructor spine of irrelevant type always steps, whatever the relevance
    of the match.

    [wh_proj] needs no companion: unlike [wh_iota] it carries no relevance
    premise, so a well typed projection on a constructor spine fires whether
    the record's type is relevant or not, and there is no unclassified shape
    at [tProj].

    ** How determinism is arranged

    Every redex rule requires its head to be a VALUE, and every congruence rule
    requires its head to STEP.  Since a value never steps, the two are
    disjoint and no rule needs a negative side condition, with one exception:
    [whne_tApp] excludes a fix-headed function, because a fix application is
    covered by [whne_tFixApp] alone.  Without that exclusion a fix awaiting its
    last argument would be neutral while the application that supplies a
    constructor for that argument reduces. *)
```

</details>

<details>
<summary>Original line 199: Relevance uniqueness connects semantic typing certificates to operational selectors</summary>

```text
(** Uniqueness of the relevance of a term: it cannot have both a relevant and
    an irrelevant type.  It is a hypothesis wherever it is needed, since the
    files that need it are upstream of the one that proves it.

    PROVED, in PCUICRelevanceUnique.v as [relevance_exclusive_of_agree], from
    UNIQUENESS OF TYPES ([PCUICNormalComplete.DeepTypeAgree], which the deep
    layer already assumes for comparison completeness) and from the
    injectivity of the type constructors.  Uniqueness of types puts the two
    types at one sort, and injectivity says the relevance of the sort a type
    inhabits does not depend on the derivation.  So this is not an
    independent assumption, and since uniqueness of types is itself proved,
    in PCUICTypeJoin.v, it is [relevance_exclusive_closed] there: the global
    residues, Property 1 and the let-free restriction on declared arities.

    Determinism, the no step theorem and weak head uniqueness do NOT use it:
    the rules select on [inductive_relevance] and [fix_relevance], which
    are functions of the case info and of the fixpoint's declaration, so the
    rules that could overlap are separated by a syntactic disjointness rather
    than by a semantic one.  What still uses it is COMPLETENESS, which has to
    read the operational selector off the semantic certificate the
    declarative rules carry, and that is the direction relevance uniqueness is
    genuinely needed in. *)
```

</details>

<details>
<summary>Original line 225: Read a declaration&#x27;s relevance as a semantic certificate for an applied inductive</summary>

```text
(** The SEMANTIC reading of the operational selector: an applied inductive
    whose declaration announces [Relevant] is a relevant type.  The rules of
    this file now read relevance where PCUICNormal.v reads it, off the
    declaration, so this is the one statement that has to turn that reading
    back into the [is_relevant] certificate.

    It is needed in exactly one place, [whred1_red1], because [red1]'s
    [red_iota_rel] asks for the certificate and a raw strategy step has
    nothing but its own premises to hand.  Every other consumer of [wh_iota]
    is working inside a typing derivation and gets the certificate from the
    typed parameter and index spine of [type_Case], through
    [PCUICNormalCaseRelevance.case_inductive_relevance], at the indices IT
    chose rather than at the ones the rule chose.  Carrying the certificate in
    the rule instead was what forced [relevance_indices_independent] on (O2).

    This says nothing about reduction: it says that the sort of an applied
    inductive has the relevance its declaration announces.

    PROVED, in PCUICInjectivity.v as [ind_relevance_certificate_of_inj], from
    the injectivity of the type constructors and validity, and from nothing
    else; section 11 of that file's header explains the route. *)
```

</details>

<details>
<summary>Original line 252: Connect the recursive argument&#x27;s semantic relevance to the selector computed from the fixpoint&#x27;s declared telescope</summary>

```text
(** The converse reading, at the FIXPOINT: from the semantic certificate the
    declarative [cumul_fix] carries to the operational selector [wh_fix] now
    asks for.  This direction is the harder one, and it is where the
    coincidence of the two presentations really costs something: the rule's
    [Targ] is any type the recursive argument was assigned, while the selector
    reads the inductive off the fixpoint's DECLARED telescope, so the two
    agree only once the relevance of a type is known to be independent of
    which type the argument was given.  That independence is the relevance
    uniqueness this branch parks; [relevance_exclusive] is half of it.

    PROVED, in PCUICInjectivity.v as [fix_relevance_certificate_closed], from
    [relevance_exclusive] and the file's global residues: the
    argument's declared type is an applied inductive and is a type at the sort
    its declaration announces, so an irrelevant declaration would make the
    argument inhabit an irrelevant type as well as the relevant one the rule
    gave it.  The dependence on [relevance_exclusive] is not an artefact: it
    is what the statement says.  [fix_arg_ind_type], which the argument
    needs, is itself proved there, in section 17. *)
```

</details>

<details>
<summary>Original line 278: Weak-head reduction follows eliminations and leaves binder bodies and fixpoint definitions untouched</summary>

```text
(* ========================================================================== *)
(** * The deterministic weak head reduction                                   *)
(*                                                                            *)
(*  A sub-relation of [red1].  The redex rules are exactly [red1]'s, minus     *)
(*  [red_iota_irrel] (see the header) and minus every congruence that would    *)
(*  reduce under a binder or inside a fixpoint's definitions.  The three       *)
(*  congruences that remain walk the spine of an elimination.                  *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 308: Pin the scrutinee typing to the inductive application determined by the predicate</summary>

```text
(* The typing premise is PINNED to the inductive application the predicate
   determines, exactly as [cumul_iota_rel] pins it, and not taken at a type
   [T] of the rule's own choosing.  Nothing is lost: in a well typed [tCase]
   the scrutinee HAS this type, by [type_Case].

   Relevance is read the way [PCUICNormal.dn_iota] reads it, off the
   inductive's declaration, so it is a function of [ci] alone.  That is what
   keeps this rule disjoint from [wh_iota_irrel], which does not constrain the
   scrutinee's shape.  The semantic certificate
   [cumul_iota_rel] wants is NOT carried here: it is rebuilt where the rule is
   consumed, from the typed parameter and index spine of [type_Case], by
   [PCUICNormalCaseRelevance.case_inductive_relevance].  Carrying it here
   instead was what forced [relevance_indices_independent] on (O2), since the
   rule pinned it at the indices IT chose and [cumul_iota_rel] wants it at the
   ones the typing derivation chose. *)
```

</details>

<details>
<summary>Original line 334: Irrelevant singleton elimination is guarded by deep comparison of the return and branch types</summary>

```text
(* SINGLETON ELIMINATION at an irrelevant scrutinee, in the shape
   [PCUICNormal.dn_iota_irrel] gives it: all the side conditions the rule used
   to carry as separate premises are the fields of [irrelevant_case_data], and
   the guard is the DEEP NORMAL FORM test rather than a declarative conversion
   between the return type and the branch type.

   Two things change with it, and both are deliberate.  The scrutinee is no
   longer required to be a CONSTRUCTOR SPINE: the reduct projects out of [c]
   whatever [c] is, which is what makes the rule the operational test of the
   POPL 27 artifact rather than an iota step.  And the guard is decidable,
   where the conversion premise it replaces was not.  See deep-normalization.md
   and Conversion/Legacy/PCUICNormalBridge.v, which measured this as the difference
   between the two presentations. *)
```

</details>

<details>
<summary>Original line 1191: Transport the deep-test witnesses with [deep_type_ctx]</summary>

```text
(** [wh_iota_irrel] and [whne_tCase_irrel] guard on two [deep_type]
    derivations under the branch context, so moving them is exactly what
    [context_cumulativity_typing] is for the typing premises of the other
    rules.  [PCUICNormal.deep_type_ctx] is that move, and it is PROVED, so
    nothing is assumed here. *)

(** The two go together, because the fourth stuck-fixpoint case of [whne]
    carries a [whnf] premise.  They need the decorated relation, because that
    case also carries a typing derivation. *)
```

</details>

## PCUICAlgoConv

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConv.v)

<details>
<summary>Original line 3: Type-directed algorithmic conversion using [PCUICNormalLegacy]</summary>

```text
(** This algorithmic metatheory still uses PCUICNormalLegacy. The new hybrid
    judgments using PCUICNormal are in PCUICAlgoConvHybrid, with their first
    soundness and completeness proofs in separate Hybrid* modules.
    See deep-normalization.md for their assumptions and migration status. *)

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
          | otherwise         -> compare_term Σ Σ Conv t u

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

    A single mutual pair kept in bijection with [cumulSpec0]'s constructors is
    not deterministic, and determinism is the whole point of an algorithmic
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

    There is NO generic reflexivity rule: logrel-mltt's Conversion.agda has
    none, and a rule applying at every type and every head would overlap every
    other rule and so destroy the property that makes these judgements an
    algorithm, syntax-directedness.  Reflexivity is a THEOREM here, resting on
    the normalization assumption (normalise the type and the term, then recurse
    on the shape of the weak head normal form); it is [AlgoReflStatement] of
    Conversion/Legacy/PCUICOpenStatements.v, whose hard branch is reflexivity at a
    NEUTRAL of function type and needs the measure of
    [NeutralAtProdStatement].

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

    [whnf] and [whne] come from Conversion/Legacy/PCUICNormalLegacy.v, where they are the
    normal forms of the deterministic weak head reduction [whred1] and are
    indexed by [Σ] and [Γ], since whether a [tRel] or a [tConst] is blocked
    depends on whether it has a body there.  What a decision procedure still
    needs of them is PROGRESS, (O11).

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
    this development targets, and it made [cumul_Ind] unsound;
    [PCUICCongrRight.v] has the counterexample.  With no variance to consult
    there is nothing left for [napp] to index, so it disappears entirely.

    Variance would also create an overlap: [tApp (tInd i u) a] matches both the
    [tInd] spine rule and the application rule, which are not equivalent, since
    [cmp_global_instance] at napp 0 falls back on instance equality while at
    napp 1 may use variance.  The stratification removes that overlap, and
    ruling out cumulativity makes the two agree outright.  [tInd] and
    [tConstruct] are not neutral, so they never appear as the head of [cn_App],
    and a [tInd] spine can only be compared by [cd_Ind], with its full spine.
    What motivates the stratification instead is the need to walk the head's
    telescope to type the arguments.

    THIS IS WHERE THE TWO SYSTEMS PART.  [cumul_Ind] and [cumul_Construct] in
    PCUICCumulativitySpec.v carry NO spine, the spine having been the vehicle
    of inductive cumulativity and nothing else; there the arguments are
    compared by iterated [cumul_App].  Here the spine STAYS, for the reason
    just given: [cn_App] cannot peel arguments off a canonical head.  What the
    algorithmic rules gave up instead is the free list of argument types: [conv_spine], just below, walks the head's telescope, so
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

        t ≤↑[pb] u : A  ->  A ≤↑[Conv] B : tSort s  ->  t ≤↑[pb] u : B ,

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

    [cumul_Refl] carries a typing of the LEFT side only.  That suffices
    declaratively because [cumul_Sym] is a rule, so the symmetric statement is
    one constructor away.  Algorithmically [Sym]
    is not a rule, so proving it by induction requires rebuilding [cd_Ind]
    with the roles swapped, and that needs the right side typed, which no
    premise supplies.  Same for [cd_Construct], [cn_Case], [cn_Fix],
    [cn_CoFix].

    The stratification settles this.  Two observations.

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
    swapping the spine outright.  An [All3] premise at a FREE list of types
    dodges the obstruction only by tying that list to nothing, which is why
    [conv_spine] threads the head's telescope instead.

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
```

</details>

<details>
<summary>Original line 360: Typed reduction records a typing witness at every intermediate term, including the endpoint</summary>

```text
(* ========================================================================== *)
(** * Weak head normal forms                                                  *)
(*                                                                            *)
(*  [whne] and [whnf] live in Conversion/Legacy/PCUICNormalLegacy.v, together with the      *)
(*  deterministic weak head reduction [whred1] they are the normal forms of.   *)
(*  They are indexed by [Σ] and [Γ], since whether a [tRel] or a [tConst] is   *)
(*  blocked depends on whether it has a body there.  A term therefore has at   *)
(*  most one weak head normal form, by [whred1_det] and [whnf_whred1], which   *)
(*  is what [cd_ne] of (O4) needs.                                             *)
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
```

</details>

<details>
<summary>Original line 413: Compare argument spines against the head&#x27;s declared type, threading the residual type through each application</summary>

```text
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
```

</details>

<details>
<summary>Original line 537: Inject neutral comparison at a separately supplied neutral type</summary>

```text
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
    is that it be NEUTRAL.  Reading the conclusion type off the comparison
    instead, as [t ~↓[Conv] u ▹ A -> t ≤↓[pb] u : A], leaves type conversion
    (O4) stuck at this rule.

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
    cofixpoint half is forced anyway: [cd_CoFix] below does that work at the
    whnf layer, [cn_CoFix] being unreachable. *)
```

</details>

<details>
<summary>Original line 582: Neutral types are compared at a sort by a separate rule</summary>

```text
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
    normal form of the type [cn_App] reads off.

    So this rule takes the shape of [ne-ins] instead, with [Neutral N] replaced
    by "N is a sort", which is the SPLIT the reference forces on any port that
    has a single judgement indexed by a type.  The three neutral rules
    ([cd_ne], [cd_ne_type], [cd_ne_ind]) are then uniform, and one (O14)
    discharges all three. *)
```

</details>

<details>
<summary>Original line 619: Compare neutral terms at applied inductive types</summary>

```text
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
```

</details>

<details>
<summary>Original line 638: Proof irrelevance compares arbitrary terms at an irrelevant type</summary>

```text
(* --- proof irrelevance.  Verbatim [cumul_PI].  A checker resolves the
       overlap with every other rule by testing irrelevance of the whnf of the
       type first, before looking at the terms at all.

       That it overlaps is not a defect, and keeping it is not a judgement
       call made here: it corresponds to [_⊢_~_↑%_^_] of Conversion.agda.  It
       relates arbitrary terms, but is GUARDED by a decidable condition on the
       TYPE, which is the form of syntax-directedness this system has.  A rule
       may overlap others when a condition on the type says when it applies.

       One divergence from the reference, recorded so the two are not read as
       identical in placement: there the irrelevant comparison lives in the
       NEUTRAL family, [~↑%], while this is a rule of [conv_whnf].  That is the
       safe direction, since it relates at least as much, and two non-neutral
       terms of an irrelevant type are related either way. ------------------ *)
```

</details>

<details>
<summary>Original line 670: Record eta compares projections pairwise at their declared result types</summary>

```text
(* --- eta for records, PAIRWISE on projections.  See design note, section 3;
       this is the one rule that is not a transcription of the declarative
       one, and (O10) is its equivalence with [cumul_η_record].  Each
       projection is compared at its own type, the one [cumul_Proj] and
       [type_Proj] give it, which is what makes the recursion descend. ----- *)
```

</details>

<details>
<summary>Original line 690: Keep the conclusion sort independent of the right subject&#x27;s syntax</summary>

```text
(* --- type formers, at a sort ---------------------------------------------- *)
(* The conclusion type is taken from the two typing premises, the way
   [cd_Construct] takes its [A], and NOT written [tSort (Sort.super s')].
   Written that way the type index is syntactically pinned to the RIGHT-hand
   sort, while [compare_sort] is a semantic comparison, so two
   [Conv]-comparable sorts would have their comparison at one type index and at
   no other, which REFUTES (O4) and (O5).  A typing premise would not do:
   [cumul_Sort] in the specification is pinned the same way, so deriving the
   conclusion at [tSort S] from
   [typing Σ Γ (tSort s') (tSort S)] would need inversion on typing.  The
   universe equality is the same content, stated so that (O3) closes by
   [cumul_Sort] followed by [cumul_Cumul].  Equality is preserved by
   [Sort.super], so the same equality follows for [s]. *)
```

</details>

<details>
<summary>Original line 710: Mirror the right domain&#x27;s binder judgment for symmetry</summary>

```text
(* The mirror premise [lift_typing ... na' a' s1] is what symmetry needs and
   what [cumul_Prod] does not carry; see design note, section 7.

   The conclusion type is [tSort S] under a universe equality, and NOT the pinned
   [tSort (Sort.sort_of_product s1 s2)], for the reason spelled out at
   [cd_Sort] just above: a syntactically pinned sort index gives the comparison
   at one index and at no other, which refutes (O4), and (O4)'s case analysis
   on a type comparison at a sort walks straight into this rule.  [cumul_Prod]
   in the specification stays pinned, since the specification has [cumul_Cumul]
   to
   re-index and the algorithmic system deliberately does not. *)
```

</details>

<details>
<summary>Original line 731: Compare inductive instances pointwise at [Conv] and arguments against the declared arity</summary>

```text
(* Inductives.  Stated on the collected spine, which is what [napp] would have
   indexed; the stratification guarantees this rule and not an iterated
   [cn_App] is what applies.  Mirror typing premise for symmetry.  The
   instances are compared POSITIONWISE at [Conv], not through the
   declaration's variance: inductive cumulativity is ruled out, matching
   [cumul_Ind] in [PCUICCumulativitySpec.v], so [pb] is inert here.

   The spine is compared by [conv_spine] against the declared arity
   [idecl.(ind_type)@[u]], NOT by an [All3] at a free list of types.  A free
   list leaves the argument types unconstrained, and (O3) can then close this
   case only by handing the same list to the specification's rule; computed
   from the arity, they make (O3) an induction.

   ** Why the conclusion sort is NOT the sort the spine ends at

   The spine ends at [tSort s], the arity's own conclusion, and the rule
   concludes at [tSort S] under [compare_sort Σ Conv s S].  Pinning [S] to
   [s] would make the rule INCOMPLETE, not merely awkward to reason about:
   the type index of the checking layer is a weak head normal form of the
   subject's type, and [type_Cumul] can replace that sort by a semantically
   equal but syntactically different universe expression.
   Carrying the equality is the move [cd_Sort] already makes for exactly this
   reason, and (O3) closes the gap between the two by [cumul_Cumul] over
   [cumul_Sort], the same way it closes [cd_Sort]. *)
```

</details>

<details>
<summary>Original line 769: Compare constructor arguments along the declared telescope, then reindex its result type to the expected type</summary>

```text
(* --- constructors, at an inductive type -----------------------------------
   The spine is walked against [type_of_constructor mdecl cdecl (i, k) u] and
   ends at [T].  The conclusion is still at an arbitrary [A], and the rule
   carries the RE-INDEXING from [T] to [A] itself, which is exactly what
   [cd_CoFix] does with [dtype decl]; read the design note there.  Pinning
   [A := T] would break (O4) and would make the rule incomplete for the same
   reason spelled out at [cd_Ind] just above.  The two typing premises are
   kept, for symmetry and because deriving them is spine inversion. ------- *)
```

</details>

<details>
<summary>Original line 791: Compare cofixpoints at the weak-head layer: they are values and unfold only under case or projection</summary>

```text
(* --- cofixpoints, at an arbitrary type ------------------------------------ *)
(** A bare cofixpoint is a VALUE, not a neutral.  [whnf_tCoFix] of
    Conversion/Legacy/PCUICNormalLegacy.v makes it a weak head normal form, [whred1_tCoFix]
    says it never steps, and [whne] has no [tCoFix] rule, deliberately: a
    cofixpoint is unfolded only when a [tCase] or a [tProj] demands it, which
    is [wh_cofix_case] and [wh_cofix_proj] and not a step of the cofixpoint
    itself.  So the congruence has to live HERE, at the whnf layer, and not at
    the neutral layer where [cn_CoFix] puts it: [cc_red] cannot reduce a
    cofixpoint away, and none of [cd_ne], [cd_ne_type], [cd_ne_ind] can take
    it, since all three demand [whne] subjects.  Without this rule two
    DISTINCT cofixpoints with convertible bodies are related by no rule at
    all, while [cumul_CoFix] relates them, so (O8) fails at that rule and (O9)
    fails with it.

    ** Why the conclusion is at an arbitrary [A] and not at [dtype decl]

    The premises up to [cumul_mfixpoint] are [cn_CoFix]'s own, unchanged.  The
    last two are the point of the design.  [cumul_CoFix] in the specification
    concludes at [decl.(dtype)], so a rule concluding at an arbitrary [A] with
    only two typing premises would NOT map onto it, and (O3) would be left
    needing uniqueness of types.  Instead the rule carries the RE-INDEXING
    itself, algorithmically, exactly the way [cd_Sort] carries
    [compare_sort Σ Conv (Sort.super s') S] and concludes at [tSort S] rather
    than at the pinned sort; read the design note at [cd_Sort] above, this is
    the same move for the same reason.

    (O3) then closes this case by [cumul_CoFix] followed by [cumul_Cumul],
    using (O3) recursively on the last premise, and no new gap appears.
    (O8)'s [cumul_CoFix] case closes by taking [A := decl.(dtype)] and the last
    premise by reflexivity of the checking layer at [decl.(dtype)], whose
    type-at-a-sort comes from the [on_def_type] premise. *)
```

</details>

<details>
<summary>Original line 869: Require neutrality of each whole application</summary>

```text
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
```

</details>

<details>
<summary>Original line 895: Mirror the right predicate&#x27;s typing, side conditions, branches, and scrutinee data so the rule can be rebuilt af…</summary>

```text
(* The FOUR MIRROR premises, at the right-hand predicate [p'], are what
   symmetry (O5) needs and what [cumul_Case] does not carry; the reasoning is
   design note section 7, where [cd_Prod] carries
   [lift_typing typing Σ Γ (j_vass_s na' a' s1)] for exactly this reason, and
   [cd_Ind] and [cd_Construct] carry theirs.  Without them, swapping the two
   sides leaves the rule's typing premises stranded on the wrong predicate and
   [cn_Case] cannot be rebuilt at all.  (O3) discharges them by not using
   them, as it already does for the other three.

   The FOURTH is the SCRUTINEE mirror, and mirroring only the return type
   judgement, [case_side_conditions] and [case_branch_typing] at [p'], is NOT
   enough: the scrutinee premise is the only one mentioning both the scrutinee
   and the indices, so without it nothing ties [indices'] to [c'] and the
   swapped rule's scrutinee premise cannot be built even with all three
   induction hypotheses in hand, the induction hypothesis at the scrutinee
   delivering the swapped comparison at whatever type IT infers rather than at
   the [p'] spine.  [hCaseSym_entails_scrutinee_swap] of
   Conversion/Legacy/PCUICSymAudit.v derives this premise from a symmetry hypothesis
   stated at the motive of [cn_Case], [CaseSymStatement] of that file, and a
   [cn_Case] derivation alone, which is the machine checked form of what such
   a hypothesis would really be assuming.  It is stated in the SWAPPED
   orientation, [c'] against [c], because that is the orientation
   [case_swap_data] and [cn_Case_sym] consume, and because in the forward
   orientation it would say nothing that the forward premise does not already
   say. *)
```

</details>

<details>
<summary>Original line 977: This neutral cofixpoint rule cannot supply a comparison with neutral subjects: a bare cofixpoint is a value</summary>

```text
(** UNREACHABLE, and kept only because removing it is a separate, purely
    subtractive change that would need its unreachability proved first.  Its
    conclusion can only be consumed by [cd_ne], [cd_ne_type] and [cd_ne_ind],
    all three of which demand [whne] subjects, or by [cn_App], whose own
    [whne] premise then fails; and a bare [tCoFix] is NOT [whne], [whne]
    having no [tCoFix] rule.  So this rule covers nothing.  The rule that does
    the work is [cd_CoFix] in [conv_whnf] above; see the note there. *)
```

</details>

<details>
<summary>Original line 1025: The generated mutual eliminator generalizes the context and comparison mode and supplies hypotheses under nested…</summary>

```text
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
```

</details>

<details>
<summary>Original line 1196: Type conversion is an admissibility property</summary>

```text
(** (O4) Admissibility of type conversion.  Deliberately not a rule; see
      design note, section 6.

      PROVED, in Conversion/Legacy/PCUICAlgoConvType.v as [algo_type_conversion],
      under seven named hypotheses and nothing else.  Stating it over the
      ALGORITHMIC comparison of the two types rather than the declarative one
      is what makes it tractable: casing on that comparison hands over the
      shape of both types AND the comparisons of their components, so neither
      logrel-mltt's Consequences/Equality.agda nor Pi injectivity is needed. *)
```

</details>

<details>
<summary>Original line 1213: Checking symmetry preserves the expected type</summary>

```text
(** (O5) Symmetry at [Conv].  Not a [Symmetric] instance: the relations are
      ternary.  Two shapes, and the difference is the point of design note
      section 7: at the checking layers the type is given, so symmetry holds
      at the same [A]; at the neutral layers the type is INFERRED and mentions
      the left side, so it can only be stated existentially.  This is the
      shape of logrel-mltt's [sym~↑] in Symmetry.agda. *)
```

</details>

<details>
<summary>Original line 1230: Neutral symmetry returns an algorithmic comparison of inferred types</summary>

```text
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
     normal form.  That is affordable: Conversion/Legacy/PCUICWhnfProgress.v,
     [red_typed_to_whnf], produces the [red_typed] sequence from termination,
     progress and (O1) at [whred1], and (O8) has to build [cc_red] derivations
     anyway. *)

  (** (O6) Compatibility between the legacy [Conv] and [Cumul] tags.

      PROVED, in Conversion/Legacy/PCUICAlgoConvProps.v as [conv_implies_cumul],
      under no hypothesis beyond [cf] and [Σ].  The paragraph below says what
      the proof is, not what is outstanding.  Upstream this is
      [eq_term_leq_term], a one-line [eq_term_upto_univ_impl].  Typed it is a
      mutual induction over [conv_mutrect] plus
      the common equality test on sorts. [cd_Ind] and
      [cd_Construct] cost nothing, since their universe premise is at [Conv]
      whatever [pb] is. *)
```

</details>

<details>
<summary>Original line 1267: Typed comparison contains syntactic equality on well-typed terms</summary>

```text
(** (O7) The typed comparison contains untyped equality on well-typed terms.
      This is the precise sense in which this development extends
      [compare_term] of PCUICEquality.v.  The converse is FALSE:
      [cd_eta_fun], [cd_eta_record] and [cd_PI] all relate terms with
      different head constructors. *)
```

</details>

<details>
<summary>Original line 1294: Soundness of pairwise record eta: projection comparisons imply declarative conversion of the reconstructed records</summary>

```text
(** (O10) Pairwise record eta agrees with [cumul_η_record].  This is the
      obligation created by the change in design note section 3, and it is the
      only place where the algorithmic rule is not a transcription of the
      declarative one.  Stated in the direction the easy direction needs;
      the converse is what the hard direction will need. *)
```

</details>

<details>
<summary>Original line 1315: Typed progress supplies a weak-head form or a step</summary>

```text
(** (O11) PROGRESS: a well typed term is either a weak head normal form or
      it steps.  It is what makes [cc_red] constructible, so it is needed for
      completeness (O8) but NOT for (O4), which needs only UNIQUENESS of weak
      head normal forms, and that half is available from [whred1_det] and
      [whnf_whred1] of Conversion/Legacy/PCUICNormalLegacy.v.  Progress is genuinely hard:
      the [tCase], [tProj] and [tFix] cases need that a well typed scrutinee of
      inductive type is a constructor application or neutral. *)
```

</details>

<details>
<summary>Original line 1327: Neutral type uniqueness relates the inferred and expected types of a neutral subject</summary>

```text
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
      typings are used, so no premise about [u] is needed.

      ** Two looser shapes, neither available

      "The inferred type of a neutral is below every type the term has" is
      REFUTABLE: [cn_Rel] takes an arbitrary typing premise and so infers
      whatever type the derivation chose, and with [Γ = [x : Type0]] it infers
      [Type1] as readily as [Type0].  That is why the statement is restricted
      to a neutral subject and to two typings of the SAME term.

      Nor is an unrestricted re-indexing principle free on the ground that
      types in logrel-mltt are unique.  [neTypeEq] is a real theorem there,
      proved by induction on the neutral with inversion of typing, and its
      application case needs Pi injectivity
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
      cheaper, and is what [cn_App] already does.  The cofixpoint clause costs
      nothing in any case: [cd_CoFix] of [conv_whnf] carries the cofixpoint
      congruence, [cn_CoFix] being unreachable, so nothing here depends on a
      cofixpoint being neutral. *)
```

</details>

<details>
<summary>Original line 1421: Context transport requires decorated context conversion and a well-formed target to move typing premises</summary>

```text
(** (O12) Stability under context conversion, which symmetry at [cd_Prod]
      needs: the codomain premise lives in [Γ ,, vass na a] and the swapped
      rule needs it in [Γ ,, vass na' a']. *)
  (* Each hypothesis earns its place:

     - the DECORATED context relation [cumul_ctx], because every rule carries
       typing derivations and [context_cumulativity_typing] is what moves
       those; a relation carrying only [conv_check] derivations is not strong
       enough to feed it;
     - [wf_local Σ Δ], for the same reason;
     - [ctx_bodies_eq Δ Γ], because the strategy is context sensitive at
       [wh_rel], which unfolds the body stored at a variable, and [whne_tRel]
       is blocked exactly when there is none.  The intended client, [cd_eta_fun]
       under type conversion, extends by a [vass], so this costs it nothing.

     [cn_Rel] takes its inferred type from a typing premise and not off the
     context, so that type does not move when the context does and the neutral
     layers need no existential here.  PROVED, in
     Conversion/Legacy/PCUICAlgoConvCtx.v. *)
```

</details>

<details>
<summary>Original line 1449: Absorb a typed reduction prefix into [cc_red]</summary>

```text
(** (O13) Reduction absorbed into [cc_red]: a [red_typed] prefix on either
      side can be merged into the derivation's own reduction sequence.  Easy
      in substance, but the type index of [red_typed] has to be realigned (the
      prefix reduces at [A], the derivation at the whnf [B] of [A]), which is
      (O2) iterated along the type reduction and NOT subject reduction, what
      moves being the type of a fixed term.  PROVED, conditionally on (O2), in
      Conversion/Legacy/PCUICAlgoConvProps.v as [conv_check_red_l]. *)
```

</details>

<details>
<summary>Original line 1465: The upstream port inventory and design history are archived in [proof-commentary-legacy.md].</summary>

```text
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
(*     reflexivity ones are not lemmas of this file: reflexivity is not a      *)
(*     rule, so it is [AlgoReflStatement] of                                   *)
(*     Conversion/Legacy/PCUICOpenStatements.v and rests on normalisation.  The       *)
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
(*       Unstratified, these two overlap and the [cn_App] reading silently    *)
(*       downgrades cumulativity of inductives to instance equality.  The     *)
(*       stratification separates them, because [tInd] and                    *)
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
```

</details>

## PCUICAlgoConvProps

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvProps.v)

<details>
<summary>Original line 69: The comparison mode is inert at the two neutral layers, so their mutual clauses need no condition on it.</summary>

```text
(** The mutual statement.  At the two neutral layers [pb] is inert (design
      note, section 5), so no side condition is needed there at all. *)
```

</details>

<details>
<summary>Original line 153: Absorb a reduction prefix after reindexing it from the original type to its weak-head form</summary>

```text
(* ========================================================================== *)
(** * (O13)  Absorbing a reduction prefix into a [conv_check] derivation      *)
(*                                                                            *)
(*  Proved, CONDITIONALLY ON (O2).  The residual is exactly one thing and it   *)
(*  is not subject reduction: [cc_red] reduces the type [A] to a whnf [B] and  *)
(*  runs the two term reductions at the index [B], while the prefix to be      *)
(*  absorbed is indexed at [A].  Re-indexing a [red_typed] from [A] to [B] is  *)
(*  [type_Cumul] at each of its typing witnesses, whose conversion premise is  *)
(*  [Σ ;;; Γ ⊢ A ≤s[Conv] B : tSort s].  That is (O2) iterated along the      *)
(*  type reduction, and nothing else: the typing of [B] at [tSort s] and the   *)
(*  typing of every intermediate term are already carried by the two           *)
(*  [red_typed] sequences.  Subject reduction is neither sufficient nor needed *)
(*  here, since what has to move is the TYPE of a fixed term, not the term.    *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 672: Neutral comparison preserves neutrality</summary>

```text
(* ---------------------------------------------------------------------- *)
  (** ** A weak head normal form convertible to a neutral type is neutral     *)
  (*                                                                          *)
  (*  This is what (O4) needs at [cd_ne], and with [cd_ne] in its [ne-ins]     *)
  (*  shape it is all it needs: to move the conclusion of [cd_ne] from [A] to  *)
  (*  a convertible [C] one re-types both sides at [C], which is [type_Cumul]  *)
  (*  over (O3), and exhibits [whne Σ Γ C], which is this lemma.  The inferred *)
  (*  type of the comparison is untouched, because [ne-ins] does not relate it *)
  (*  to the conclusion type at all.  What [cd_ne] asks of (O3) in exchange is *)
  (*  principality of the inferred type of a neutral, which is (O14).          *)
  (* ---------------------------------------------------------------------- *)

  (** [conv_ne] PRESERVES neutrality.  Not "relates neutrals": [cn_Fix]
      compares two bare fixpoints, which are neutral, but [cn_CoFix] compares
      two cofixpoints, which are values, so the right statement is the
      implication and the cofixpoint case is discharged by the hypothesis
      being impossible.

      This is what O4 needs at [cd_ne], and it is what the two [whne] premises
      of [cn_App] were added for. *)
  (** [whne_tCase] now records a typing of the scrutinee, as
      [PCUICNormal.dn_whne_case] does, so the RIGHT scrutinee has to be typed
      here; [cn_Case]'s mirrored premise [c' ~W c] infers a type for it, and
      turning that into a typing is [conv_ne_whnf_subject_typed], which is
      where (O2) enters.  Nothing else in this proof needs it. *)
```

</details>

<details>
<summary>Original line 934: Shape inversions used by algorithmic type conversion: products and inductive types expose component comparisons,…</summary>

```text
(* ========================================================================== *)
(** * (O4)  Admissibility of type conversion: the ingredients                 *)
(*                                                                            *)
(*  (O4) itself is PROVED in Conversion/Legacy/PCUICAlgoConvType.v, as         *)
(*  [algo_type_conversion].  What this file contributes are the inversion      *)
(*  lemmas that proof consumes, rule by rule.                                  *)
(*                                                                            *)
(*    - [cd_eta_fun]: a whnf convertible to [tProd na A B] must itself be a    *)
(*      product with convertible domain and codomain, i.e. INJECTIVITY OF Pi.  *)
(*      [conv_whnf_tProd_inv] and [conv_check_tProd_inv] below.  In the        *)
(*      declarative relation this is what logrel-mltt gets from the logical    *)
(*      relation (Definition/Typed/Consequences/Injectivity.agda); in the      *)
(*      ALGORITHMIC relation it is inversion, because that relation is syntax  *)
(*      directed.  That is the point of having one.                            *)
(*    - [cd_eta_record], [cd_Ind], [cd_Construct]: the same for applied        *)
(*      inductive types, [conv_whnf_mkApps_tInd_inv] below.                    *)
(*    - [cd_ne], [cd_ne_type]: the conclusion type has to move to a            *)
(*      convertible one.  In logrel-mltt's [ne-ins] shape that is re-typing    *)
(*      both sides by [type_Cumul] over (O3) and exhibiting neutrality of the  *)
(*      new type, which is [conv_whnf_neutral_type_inv] below; the inferred    *)
(*      type of the comparison is untouched.  What the rule asks of (O3) in    *)
(*      exchange is (O14), principality of the inferred type of a neutral.     *)
(*    - [cd_PI], [cd_Ind], [cd_Construct], [cd_eta_*]: their typing premises   *)
(*      have to be re-typed at the new type index by [type_Cumul], whose       *)
(*      conversion premise is DECLARATIVE, so (O3) is needed to turn the       *)
(*      algorithmic hypothesis [A ≤A[Conv] B] into a [cumulSpec0] one.        *)
(*                                                                            *)
(*  The sort case is [conv_whnf_tSort_conv] below, and it is also the          *)
(*  evidence that [cd_Sort]'s universe bound does what it was put there for:   *)
(*  written with the type index syntactically pinned to                        *)
(*  [tSort (Sort.super s')], that rule REFUTES (O4), since [compare_sort] is   *)
(*  a SEMANTIC comparison ([eq_sort] is                                        *)
(*  [forall v, satisfies v φ -> val v u = val v u']) and two sorts could       *)
(*  then be [Conv]-comparable at one type index and at no other.               *)
(*                                                                            *)
(*  Beyond these, [cd_eta_fun] needs (O12) to move its body premise from       *)
(*  [Γ ,, vass na A] to [Γ ,, vass na' A'].                                    *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 1026: Sort symmetry transports the semantic universe bound</summary>

```text
(* ========================================================================== *)
(** * (O5)  Symmetry: the sort case, and two shapes that do not work          *)
(*                                                                            *)
(*  (O5) proper is Conversion/Legacy/PCUICAlgoConvSym.v.  Two shapes of the    *)
(*  statement are ruled out, and both are worth keeping on record.             *)
(*                                                                            *)
(*  (a) A [cd_Sort] whose type index is syntactically pinned forces the two    *)
(*      [Sort.super]s to be syntactically equal, so it has no symmetry at all. *)
(*      With the universe bound [compare_sort Σ Conv (Sort.super s') S] in    *)
(*      its place, symmetry at [Conv] recovers the bound for [s] from the      *)
(*      bound for [s'] by [leq_sort_super] and transitivity;                   *)
(*      [conv_whnf_tSort_sym] below is that argument, discharged.              *)
(*                                                                            *)
(*  (b) A same-type statement at the NEUTRAL layers is not even well formed:   *)
(*      [cn_App], [cn_Proj] and [cn_Case] infer a type mentioning the LEFT     *)
(*      hand side, [cn_App] concluding at [B {0 := a}].  So the existential    *)
(*      shape of [ConvNeSymStatement] is not a defect.  Its residual           *)
(*      comparison of the two inferred types is the ALGORITHMIC [≤A], which    *)
(*      commits it to exhibiting a weak head normal form of the type of a      *)
(*      variable even at [cn_Rel], where the two types coincide; why that is   *)
(*      paid rather than using the declarative [≤S], as logrel-mltt's [sym~↑]  *)
(*      does, is at (O5) in PCUICAlgoConv.v.                                   *)
(*                                                                            *)
(*  What (O5) needs beyond the sort case is the checking layer:                *)
(*  [cd_eta_fun] and [cd_eta_record] compare under a binder and at a           *)
(*  projection, and swapping their two sides needs the mirror typing premises  *)
(*  to be available on the other side, which for [cd_Prod] is what its second  *)
(*  [lift_typing] premise is there for.  [cd_ne] needs the neutral half,       *)
(*  hence the existential, hence (O4) to bring the two inferred types          *)
(*  together.  So (O5) is downstream of (O4) and not independently blocked.    *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 1092: Context transport preserves stored bodies to keep variable reduction unchanged</summary>

```text
(* ========================================================================== *)
(** * (O12)  Stability under context conversion: what it costs                *)
(*                                                                            *)
(*  PROVED in Conversion/Legacy/PCUICAlgoConvCtx.v.  Two of the three hypotheses      *)
(*  [ContextConversionStatement] carries are forced, and a third shape of the  *)
(*  neutral layers is RULED OUT.                                               *)
(*                                                                            *)
(*  1. The typing premises.  Every rule carries typing derivations, and        *)
(*     moving those to the second context is                                   *)
(*     [PCUICContextConversionTyp.context_cumulativity_typing], which takes    *)
(*     the DECORATED relation [cumul_ctx_pb] at [cumul_typed], i.e. a          *)
(*     [cumulSpec0] conversion plus a typing of the right-hand side.  A        *)
(*     relation carrying only [conv_check] derivations is not strong enough to *)
(*     feed it; turning a [conv_check] into a [cumulSpec0] is (O3).            *)
(*                                                                            *)
(*  2. The reduction premises.  [cc_red] and [cnw_red] carry [red_typed]       *)
(*     sequences, and weak head reduction is context sensitive through         *)
(*     [wh_rel], which unfolds the BODY stored at a variable.  Under a context *)
(*     relation whose [vdef] declarations have merely convertible bodies, a    *)
(*     step at one context is not a step at the other, and realigning the two  *)
(*     sequences is confluence.  So the relation must preserve [decl_body] on  *)
(*     the nose, which is [ctx_bodies_eq].  That costs the intended client     *)
(*     nothing: symmetry at [cd_Prod] extends by a [vass].                     *)
(*                                                                            *)
(*  3. Reading [cn_Rel]'s inferred type off the context, as                    *)
(*     [lift0 (S n) decl.(decl_type)], is RULED OUT.  The inferred type would  *)
(*     then move with the context, and [conv_ne] has no rule that converts an  *)
(*     inferred type, so the neutral half could only be stated existentially,  *)
(*     exactly as (O5) is, and [cn_App] would again need a whnf convertible    *)
(*     to [tProd na A B] to be a product, i.e. injectivity of Pi.  The rule    *)
(*     takes a typing premise instead, as logrel-mltt's [var-refl] does, and   *)
(*     a typing premise is closed under conversion of its type by              *)
(*     [type_Cumul], so the [cn_Rel] case closes by                            *)
(*     [context_cumulativity_typing] alone; [conv_ne_tRel_inv] above is that   *)
(*     premise read back off the rule.  What the choice costs is (O14).        *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * (O14) from the neutral type uniqueness principle                        *)
(*                                                                            *)
(*  [cn_Rel] takes its inferred type from a typing premise rather than off     *)
(*  the context, and the price of that choice is the obligation below.  It is  *)
(*  the same obligation logrel-mltt pays: its [ne-ins] case of soundness       *)
(*  converts the type of the neutral comparison to the type of the conclusion  *)
(*  by [neTypeEq], a lemma about TYPING rather than about the algorithmic      *)
(*  conversion.  The reasons for the choice are at (O14) in PCUICAlgoConv.v.   *)
(* ========================================================================== *)

(*  The [cumul_typing_gaps] hypothesis is what [PCUICCumulTyping.v] makes      *)
(*  explicit: [cumulSpec0_typing] holds for a well-formed environment modulo   *)
(*  the obligations that branch cannot discharge, and the statement being      *)
(*  proved here quantifies over every environment, so the hypothesis does too. *)
```

</details>

## PCUICAlgoConvCtx

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvCtx.v)

<details>
<summary>Original line 2: Algorithmic conversion under context conversion</summary>

```text
(** * (O12) The algorithmic conversion is stable under context conversion.

    This is the last named ingredient of (O4): moving the body premise of
    [cd_eta_fun] from [Γ ,, vass na A] to [Γ ,, vass na' A'] when type
    conversion rebuilds that rule at a convertible product.

    ** The hypotheses, and why each is there

    - [cumul_ctx Σ Δ Γ], the DECORATED relation of
      Typing/PCUICContextConversionTyp.v.  Every rule of the four judgements
      carries typing derivations, and [context_cumulativity_typing], which is
      what moves those, consumes the decorated relation and nothing weaker.
    - [wf_local Σ Δ], for the same reason.
    - [ctx_bodies_eq Δ Γ], because the strategy is context sensitive at
      [wh_rel], which unfolds the body stored at a variable, and [whne_tRel]
      is blocked exactly when there is none.  The types may move, which is
      what the client needs; only the bodies are pinned.  [cd_eta_fun] extends
      by a [vass], so this costs it nothing. *)
```

</details>

## PCUICOpenStatements

[Current source](pcuic/theories/Conversion/Legacy/PCUICOpenStatements.v)

<details>
<summary>Original line 2: Named dependencies of the legacy conversion metatheory</summary>

```text
(** * The open statements of the conversion development, in one place.

    Every hypothesis the development still parks is named here, once, and the
    files that are not closed take the ones they use as a [Context] each.  The
    point of the exercise is that the SURFACE is readable: this file is the
    whole of what the conversion results rest on, beyond [guard_checking] and
    [guard_checking_correct], which are inherited from upstream.

    Nothing here is proved and nothing here is admitted: these are [Type]s.  A
    file that assumes one of them proves a CONDITIONAL theorem, which is what
    a section [Context] compiles to once the section closes.

    ** How to read the table

    Each statement is classified as exactly one of six kinds.

    - [RESTATEMENT]: proved elsewhere in the tree, assumed here only because
      the [Require] graph runs the wrong way, or to avoid inheriting another
      file's whole context.  Not debt.  The note at the statement says where
      it is proved.
    - [DISCHARGED]: no file assumes it.  Each consumer applies the theorem
      that proves it, paying that theorem's own hypotheses instead.  The
      statement is kept because the discharging [Let] still names it, so the
      type the consumer obtains is visibly the one this file states.  These
      count for nothing in the open surface.
    - [REDUCTION]: genuinely open, and strictly smaller than what it serves.
      This is the honest debt, and each one carries on the spot the refutation
      that was tried against it.
    - [PLACEHOLDER]: its conclusion IS the served goal restricted to a case,
      so it reduces nothing.  There are exactly two, [CaseTransStatement] and
      [CaseNeutralStatement].
    - [REFUTED]: not assumed by anything that is used; kept because a machine
      checked refutation is attached to it.  There is exactly one,
      [NoBlockStatement].
    - [INJECTIVITY]: PROVED in PCUICInjectivity.v from [TypeCtorInjStatement],
      the injectivity and no-confusion of the TYPE CONSTRUCTORS, which is
      Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
      Conversion Checker?" (FSCD 2025).  These are not debt of their own any
      more: they are one debt, named once, and the row for
      [TypeCtorInjStatement] in the second table below lists them.  They stay
      [Context]s in their consumers only because PCUICInjectivity.v is
      downstream of all of them.

    ** What is NOT here, and why

    Statements already carried by a named [Definition] elsewhere are left
    where they are, since they are already references rather than inline
    blocks: the nine of PCUICOpenStatementsCore.v, which is the upstream half
    of this file and holds what the TYPING layer assumes, [IndParamsStatement] and
    [validity_global] (PCUICValidityFull.v, PCUICValidity.v), the five
    progress residues of Conversion/Legacy/PCUICNoBlock.v, [whred1_subject_reduction]
    (Conversion/Legacy/PCUICWhnfProgress.v), [no_sort_at_sProp]
    (Conversion/PCUICSortRelevance.v), [relevance_exclusive]
    (Conversion/Legacy/PCUICNormalLegacy.v), [beta_obligation],
    [relevance_indices_independent], [iota_irrel_indices_independent],
    [ind_spine_inversion], [record_eta_typing] and [record_eta_ctor_spine]
    (Conversion/Legacy/PCUICAlgoConvSound.v), [ctor_param_telescope] and
    [record_proj_telescope] (PCUICRecordEta.v), [telescope_chain_app]
    (PCUICIndSpine.v), [ind_telescope_chain_ind] (PCUICConstructSpine.v), the
    three [_stmt]s of PCUICIotaTyping.v, [TypeCtorInjStatement]
    (PCUICInjectivity.v), and the (O1) to (O15) statements of
    Conversion/Legacy/PCUICAlgoConv.v.

    [TypeCtorInjStatement] is also in the second category below, its text
    mentioning [type_ctor_agree] of the file that states it; and no file
    assumes it yet, so it counts for nothing in the open surface as it stands.
    It is listed because it SUBSUMES one entry of the table:
    [whnf_type_shape_of_inj] of PCUICInjectivity.v derives
    [WhnfTypeShapeStatement] from it, and because
    [no_prod_chain_to_sort_of_inj] of the same file PROVES
    [no_prod_chain_to_sort], the lambda residue, from it together with (O2),
    [WhnfOfStatement], [SpecTypedStatement] and [relevance_exclusive], and
    [arity_reach_not_sort_of_inj] PROVES [arity_reach_not_sort], the other
    residue, from the same inputs with [cumul_typing_gaps] in place of
    [SpecTypedStatement] and WITHOUT [telescope_chain_app].  A third,
    [telescope_chain_app_of_inj], PROVES
    [PCUICIndSpine.telescope_chain_app] itself, from those inputs alone: so
    without (O8) at a sort index, without (O3) at either checking layer,
    without [no_sort_at_sProp] and without [letin_sort_inv], which
    [telescope_sorted] replaces for the telescopes this statement is about.
    Through [PCUICValidityFull.ind_params_of_telescope_chain] that also gives
    [IndParamsStatement].  A fourth, [sort_chain_leq_of_inj], PROVES
    [sort_chain_leq], and a fifth, [ind_telescope_chain_ind_of_inj], PROVES
    [PCUICConstructSpine.ind_telescope_chain_ind], the third member of the
    family the first two belong to.  Section 13 adds
    [chain_rigid_not_tProd] and [chain_tProd_inj] of PCUICTelescopeChain.v,
    which Conversion/PCUICChainProdInj.v proves from (O8), (O3) at both
    checking layers and [no_sort_at_sProp], and which cost none of those here.
    PCUICRelevanceUnique.v adds two more, [chain_sorts_statement] of
    Conversion/PCUICSortRelevance.v and [chain_sorts_unique] of
    Conversion/PCUICTypeShape.v, both from [sort_chain_leq_of_inj] and
    nothing else; with UNIQUENESS OF TYPES on top, which the deep layer
    already assumes as [PCUICNormalComplete.DeepTypeAgree], the same file
    PROVES [RelSortUniqueStatement] below and [relevance_exclusive] of
    Conversion/Legacy/PCUICNormalLegacy.v, so neither of those is an independent
    assumption any more.

    Section 11 of that file adds four more: [no_type_former_at_prod] and
    [no_sort_at_sProp] (the [hSort] of five files) are PROVED,
    the PAIR [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] of
    Conversion/PCUICTypeShape.v is proved (the first at once from
    [arity_reach_not_sort], the second from [telescope_chain_app] through
    [PCUICRecordEta.ind_arity_upto_tProd_inv_of_telescope]), so the route that
    file takes to (O4)'s [hConstr] is closed as well as the [arity_reach] one,
    and three of the four instances of
    [no_junk_at_ind] that Conversion/Legacy/PCUICNoBlock.v uses are proved, and the
    fourth in section 8b of that file, so the REPAIRED statement
    [no_junk_at_whnf_ind] is proved outright.  [no_junk_at_ind] as written is
    FALSE, its guard reading the HEAD of the subject and so holding of a beta
    redex; section 11d of PCUICInjectivity.v records the refutation and the
    one-premise repair, [whnf Σ Γ t].

    It does NOT give [SpecImpliesAlgoTypeStatement], and the reason is
    recorded at section 10 of that file: Property 1 is the head dispatch of
    the [conv_whnf] step and nothing else, and the three branches it dispatches
    to need three further things, a termination measure for [cd_Prod], (O8)
    for TERMS at [cd_Ind]'s argument spine, and completeness of neutral
    comparison at [cd_ne_type].  The [cd_Sort] branch is closed there, as
    [cd_Sort_of_inj].

    Nine more could not be moved here, because their TEXT mentions a
    definition local to the file that assumes them, so lifting the statement
    would mean lifting that definition too, which is a change to the file
    structure and not a refactoring of statements.  They are named where they
    stand instead, and the table lists them with the rest:

      - [CaseSpineStatement], in PCUICValidityCase.v, over that file's own
        local copy of [spine_subst];
      - [ProjTypeStatement] and [IndParamsStatement], in PCUICValidityProj.v,
        over [projection_context_gen] of that file;
      - [CaseRightScrutLeftStatement], [CaseRightPreturnStatement],
        [CaseRightScrutStatement], [CaseRightSideStatement],
        [CaseRightBranchesStatement] and [CaseRightCumulStatement], in
        PCUICCongrRight.v, over [case_right_premises] of that file.

    ** Where this file sits

    After Conversion/Legacy/PCUICAlgoConv.v, whose four judgements most of these
    statements are phrased over, and after PCUICCumulTyping.v and
    PCUICValidity.v, whose records two of them mention.  It requires no file
    that assumes anything, so every consumer can require it. *)

(* ========================================================================== *)
(** * The table                                                               *)
(* ========================================================================== *)

(*  statement                      kind         consumers                     *)
(*  ------------------------------ ------------ ----------------------------- *)
(*  AlgoTypeConversionAtStatement  DISCHARGED   none; AlgoConvComplete,       *)
(*                                              AlgoConvSym, AlgoConvSymFix   *)
(*                                              and AlgoConvEta each apply    *)
(*                                              [conv_type_conv]              *)
(*  WhnfOfStatement                DISCHARGED   none; AlgoConvComplete and    *)
(*                                              AlgoConvEta derive it from    *)
(*                                              the five progress residues    *)
(*  SpecTypedStatement             DISCHARGED   none; AlgoConvComplete        *)
(*                                              derives it from [gaps]        *)
(*  ValidSortStatement             DISCHARGED   none; AlgoConvComplete and    *)
(*                                              AlgoConvEta derive it from    *)
(*                                              [gv]                          *)
(*  NeutralAtProdStatement         DISCHARGED   none; AlgoConvEta PROVES it   *)
(*                                              and AlgoConvComplete applies  *)
(*                                              it                            *)
(*                                                                            *)
(*  ConvCheckSymAtStatement        DISCHARGED   none; the three lemmas that   *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvSym, after            *)
(*                                              [conv_check_sym]              *)
(*  ConvWhnfTransStatement         DISCHARGED   none; the two lemmas that     *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvTrans, after          *)
(*                                              [conv_whnf_trans]             *)
(*  CoFixTyStatement               DISCHARGED   none; the five files that     *)
(*                                              assumed it take               *)
(*                                              [arity_reach_not_sort]        *)
(*                                              instead                       *)
(*  ReflTyStatement                DISCHARGED   none; the audit lemmas that   *)
(*                                              assumed it moved into         *)
(*                                              AlgoConvSym, after            *)
(*                                              [algo_refl]                   *)
(*  NoCtorAtSortStatement          DISCHARGED   none; the five files that     *)
(*                                              assumed it take               *)
(*                                              [arity_reach_not_sort]        *)
(*                                              instead                       *)
(*  AlgoImpliesSpecCheckStatement  DISCHARGED   none; the six files           *)
(*                                              that assumed it apply         *)
(*                                              [algo_impl_spec_check_of] of  *)
(*                                              Conversion/Legacy/PCUICSoundnessOf.v *)
(*  AlgoImpliesSpecWhnfStatement   DISCHARGED   none; the six files           *)
(*                                              that assumed it apply         *)
(*                                              [algo_impl_spec_whnf_of] of   *)
(*                                              the same file                 *)
(*                                                                            *)
(*  WhnfTypeShapeStatement         DISCHARGED    none; derived as a Let in    *)
(*                                              AlgoConvComplete and in       *)
(*                                              AlgoConvEta, from             *)
(*                                              arity_reach_not_sort and      *)
(*                                              no_prod_chain_to_sort         *)
(*                                                                            *)
(*  AlgoReflStatement              REDUCTION    AlgoConvComplete (hRefl),     *)
(*                                              AlgoConvSym (hRefl)           *)
(*  ConvCheckSubstLetStatement     REDUCTION    AlgoConvComplete (hLetSubst)  *)
(*  ConstBodyInstanceStatement     REDUCTION    AlgoConvComplete (hInst)      *)
(*  EtaRecordConverseStatement     REDUCTION    AlgoConvComplete (hEtaRec)    *)
(*  NeutralIndTypeStatement        REDUCTION    AlgoConvComplete (hNeInd)     *)
(*  ProjIrrelevantStatement        REDUCTION    AlgoConvComplete (hProjIrrel) *)
(*  ProjTypeRedStatement           REDUCTION    AlgoConvComplete (hProjTyRed) *)
(*  ProjStepStatement              REDUCTION    AlgoConvComplete (hProjStep)  *)
(*  CaseStepStatement              REDUCTION    AlgoConvComplete (hCaseStep)  *)
(*  CaseMixedStatement             REDUCTION    AlgoConvComplete (hCaseMix)   *)
(*  SpecImpliesAlgoTypeStatement   REDUCTION    AlgoConvSubst (hO8Ty),        *)
(*                                              AlgoConvSym (hO8Ty)           *)
(*  SpecImpliesAlgoAtStatement     REDUCTION    AlgoConvSubst (hO8)           *)
(*  CompleteAStatement             REDUCTION    PCUICSymAudit (hCompleteA)    *)
(*  CoFixSymReindexStatement       REDUCTION    AlgoConvSym                   *)
(*                                              (hCoFixSymReindex)            *)
(*  SymProjTyStatement             REDUCTION    AlgoConvSym (hProjTy)         *)
(*  ConstSymStatement              REDUCTION    AlgoConvSym (hConstSym)       *)
(*  CaseTyStatement                REDUCTION    AlgoConvSym (hCaseTy)         *)
(*  CaseCtxStatement               REDUCTION    AlgoConvSym (hCaseCtx)        *)
(*  IndSpineSwapStatement          REDUCTION    AlgoConvSym (hIndSpineSwap)   *)
(*  CtorSpineSwapStatement         REDUCTION    AlgoConvSym (hCtorSpineSwap)  *)
(*  ProdTransStatement             REDUCTION    AlgoConvTrans (hProdTrans)    *)
(*  IndSpineTransStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hIndSpineTrans)              *)
(*  CtorSpineTransStatement        REDUCTION    AlgoConvTrans                 *)
(*                                              (hCtorSpineTrans)             *)
(*  ConstructMidStatement          REDUCTION    AlgoConvTrans (hConstructMid) *)
(*  CoFixMidStatement              REDUCTION    AlgoConvTrans (hCoFixMid)     *)
(*  EtaProjsMoveStatement          REDUCTION    AlgoConvTrans (hEtaProjsMove) *)
(*  NeEtaRecordStatement           REDUCTION    AlgoConvTrans (hNeEtaRecord)  *)
(*  AppArgStatement                REDUCTION    AlgoConvTrans (hAppArg)       *)
(*  MfixSortAlignStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hMfixSortAlign)              *)
(*  MfixBodyAlignStatement         REDUCTION    AlgoConvTrans                 *)
(*                                              (hMfixBodyAlign)              *)
(*  RelSortUniqueStatement         REDUCTION    AlgoConvComplete (hRelUniq),  *)
(*                                              AlgoConvEta (hRelUniq),       *)
(*                                              AlgoConvSym (hRelUniq),       *)
(*                                              AlgoConvSymFix (hRelUniq),    *)
(*                                              AlgoConvType (hRelUniq)       *)
(*  ConstructReindexStatement      REDUCTION    (hConstructReindex) in        *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  CoFixReindexStatement          REDUCTION    (hCoFixReindex) in            *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  ProjIndicesStatement           REDUCTION    (hProjIndices) in             *)
(*                                              AlgoConvComplete,             *)
(*                                              AlgoConvEta, AlgoConvSym,     *)
(*                                              AlgoConvSymFix, AlgoConvType  *)
(*  IrrelFiresStatement            REDUCTION    PCUICConstructSpine           *)
(*                                              (hIrrelFires)                 *)
(*  (IndParamsEnvStatement is defined in PCUICValidityProj.v, beside the      *)
(*   statement it lifts, since PCUICValidityFull.v needs it upstream of this  *)
(*   file; PCUICConvAssembly takes it as [vgp].)                              *)
(*  ConstructReindexEnvStatement   REDUCTION    PCUICConvAssembly             *)
(*                                              (hConstructReindex)           *)
(*  CoFixReindexEnvStatement       REDUCTION    PCUICConvAssembly             *)
(*                                              (hCoFixReindex)               *)
(*  RelSortUniqueEnvStatement      REDUCTION    PCUICConvAssembly (hRelUniq)  *)
(*  ProjIndicesEnvStatement        REDUCTION    PCUICConvAssembly             *)
(*                                              (hProjIndices)                *)
(*                                                                            *)
(*                                                                            *)
(*  CaseNeutralStatement           PLACEHOLDER  AlgoConvComplete (hCaseNe)    *)
(*  CaseTransStatement             PLACEHOLDER  AlgoConvTrans (hCaseTrans)    *)
(*                                                                            *)
(*                                                                            *)
(*  NoBlockStatement               REFUTED      PCUICNoBlock (hNoBlock)       *)
(*                                                                            *)
(*                                                                            *)
(*  Kinds of the fifty six statements held here: 40 REDUCTION, 2              *)
(*  PLACEHOLDER, 1 REFUTED and 13 DISCHARGED, the last of which are assumed   *)
(*  by nothing and count for nothing.  Nine more are stated in the file that  *)
(*  assumes them and are listed just below.                                   *)
(*                                                                            *)
(*  Stated in the file that assumes them, for the reason given above.  The    *)
(*  first is not assumed by anything in this development; it is the ONE       *)
(*  assumption the twelve [INJECTIVITY] entries below it rest on, and it is   *)
(*  listed first because it is where their debt now sits.                     *)
(*                                                                            *)
(*  TypeCtorInjStatement           ASSUMPTION   PCUICInjectivity.v.  Property *)
(*                                              1 of Meven Lennon-Bertrand's  *)
(*                                              "What Does It Take to Certify *)
(*                                              a Conversion Checker?" (FSCD  *)
(*                                              2025), transported to a typed *)
(*                                              and oriented conversion and   *)
(*                                              to general inductive types:   *)
(*                                              two weak head normal TYPES    *)
(*                                              related at a sort index agree *)
(*                                              on their head, in one of the  *)
(*                                              four ways                     *)
(*                                              [WhnfTypeShapeStatement]      *)
(*                                              allows.  Assumed by nothing   *)
(*                                              yet.  PROVED from it there:   *)
(*                                              [WhnfTypeShapeStatement],     *)
(*                                              [no_prod_chain_to_sort],      *)
(*                                              [no_lambda_at_sort],          *)
(*                                              [arity_reach_not_sort] (hence *)
(*                                              [no_ctor_spine_type_at_sort], *)
(*                                              (O4)'s [hConstr],             *)
(*                                              [no_cofix_at_sort]),          *)
(*                                              [telescope_chain_app] and     *)
(*                                              [IndParamsStatement],         *)
(*                                              [ind_arity_upto_not_sort] and *)
(*                                              [ind_arity_upto_tProd_inv],   *)
(*                                              [ind_telescope_chain_ind],    *)
(*                                              [chain_rigid_not_tProd] and   *)
(*                                              [chain_tProd_inj],            *)
(*                                              [sort_chain_leq],             *)
(*                                              [no_sort_at_sProp],           *)
(*                                              [no_type_former_at_prod], and *)
(*                                              the REPAIR of                 *)
(*                                              [no_junk_at_ind], which is    *)
(*                                              false as stated.  It does NOT *)
(*                                              give (O8) at types; section   *)
(*                                              10 of that file names the     *)
(*                                              three things that needs       *)
(*                                              beside it.                    *)
(*                                                                            *)
(*  CaseSpineStatement             DISCHARGED   PCUICValidityCase,            *)
(*                                              PCUICValidityFull; PROVED as  *)
(*                                              [case_predicate_spine_subst]  *)
(*                                              of PCUICCasePredicate.v       *)
(*  ProjTypeStatement              DISCHARGED   PCUICValidityProj,            *)
(*                                              PCUICValidityFull; PROVED as  *)
(*                                              [projection_type_valid] of    *)
(*                                              PCUICProjTypeValid.v          *)
(*  ValidityProjStatement         DISCHARGED   PCUICRecordEta; PROVED as      *)
(*                                              [validity_proj_of_telescopes],*)
(*                                              from the two telescope facts  *)
(*                                              (O10) already assumes.  It    *)
(*                                              was assumed by eight files of *)
(*                                              Conversion/ and is assumed by *)
(*                                              none.                         *)
(*  IndParamsStatement             PCUICValidityProj.v; the parameter subslet,*)
(*                                 which Conversion/Legacy/PCUICAlgoConvSym.v needs  *)
(*                                 at [cd_eta_record], and NOTHING else now   *)
(*  telescope_chain_app            PCUICIndSpine.v; what validity costs, and  *)
(*                                 the same fact as                           *)
(*                                 [ind_arity_upto_tProd_inv] and             *)
(*                                 [ind_telescope_chain_ind] at other         *)
(*                                 codomains.  REDUCED, in                    *)
(*                                 PCUICTelescopeChain.v, to three facts      *)
(*                                 about the conversion relation alone:       *)
(*                                 [chain_tProd_inj],                         *)
(*                                 [chain_rigid_not_tProd] and                *)
(*                                 [letin_sort_inv] (the last PROVED there    *)
(*                                 as [letin_sort_inv_of]).  PROVED in        *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [telescope_chain_app_of_inj], by a route   *)
(*                                 that uses none of those three; and the     *)
(*                                 first two are themselves PROVED there,     *)
(*                                 sections 13, without (O8) or (O3)          *)
(*                                              PCUICValidityFull; validity   *)
(*                                              itself is a THEOREM now       *)
(*  CaseRightScrutLeftStatement    REDUCTION    PCUICCongrRight               *)
(*  CaseRightPreturnStatement      REDUCTION    PCUICCongrRight               *)
(*  CaseRightScrutStatement        REDUCTION    PCUICCongrRight               *)
(*  CaseRightSideStatement         REDUCTION    PCUICCongrRight               *)
(*  CaseRightBranchesStatement     REDUCTION    PCUICCongrRight               *)
(*  CaseRightCumulStatement        REDUCTION    PCUICCongrRight               *)
(*                                                                            *)
```

</details>

<details>
<summary>Original line 384: Checking-layer soundness, exposed separately for consumers that do not need the full mutual theorem</summary>

```text
(* ========================================================================== *)
(*  PART TWO OF THE CENSUS: assumptions that live in OTHER files              *)
(*                                                                            *)
(*  The table above lists the statements this file HOLDS.  It is not the whole*)
(*  census, and reading it as one would understate the assumption set by      *)
(*  twenty one entries.  Those twenty one are already single-sourced, each    *)
(*  being a named [Definition] or [Record] in the file that introduces it; but*)
(*  they ARE assumed, by a [Context] somewhere, and a census that omits them  *)
(*  is misleading.  They are listed here with where they are defined, so that *)
(*  this file answers the question "what does the development assume"         *)
(*  completely.                                                               *)
(*                                                                            *)
(*  The ten statements of PCUICOpenStatementsCore.v dominate the list.  That  *)
(*  file exists only because build order forbids PCUICCumulTyping.v from      *)
(*  requiring THIS one: it sits in the Conversion/ layer and mentions the     *)
(*  four judgements, so it is far downstream of the typing files.  The three  *)
(*  records [cumul_typing_gaps] (eight fields), [whred_sr_gaps] (eleven) and *)
(*  [IndParamsStatement] (three) are bundles of named statements and state nothing *)
(*  of their own; there are exactly three such records and a grep for top-    *)
(*  level [Record] finds them all.  Nor does any theorem state one: every     *)
(*  [*EnvStatement] below is the LIFT of its at-one-environment counterpart,  *)
(*  and the theorems that prove or consume one take it by NAME.               *)
(*                                                                            *)
(*  statement                      defined in                                 *)
(*  ------------------------------ ------------------------------------------ *)
(*  FixRhsStatement                PCUICOpenStatementsCore.v       (G2b)      *)
(*  CoFixCaseRhsStatement          PCUICOpenStatementsCore.v       (G2c)      *)
(*  CoFixProjRhsStatement          PCUICOpenStatementsCore.v       (G2d)      *)
(*  (G2a), (G2a') and (G2e), that is IotaRhsStatement,                        *)
(*  IotaIrrelRhsStatement and ProjRhsStatement, are assumed by NOTHING:       *)
(*  PCUICIotaTyping.v proves them from the three constructor spine facts      *)
(*  below, which is what [cumul_typing_gaps] carries instead.                 *)
(*  (G4), ConvSubst0Statement, is assumed by NOTHING: it is a THEOREM,       *)
(*  [conv_subst0_statement] of Typing/PCUICSubstCongr.v, the substitution at  *)
(*  one hole being a beta redex.                                             *)
(*  ConvSubstProjStatement         PCUICOpenStatementsCore.v       (G5);      *)
(*                                 REDUCED to IndParamsStatement alone by     *)
(*                                 [conv_subst_proj_of_ind_params] of         *)
(*                                 Typing/PCUICSubstCongr.v, so it adds no    *)
(*                                 open statement of its own.                 *)
(*  CaseRightStatement             PCUICOpenStatementsCore.v       (G8)       *)
(*  BetaRhsStatement               PCUICOpenStatementsCore.v       (G9)       *)
(*  ValidityProjStatement is assumed by NOTHING: it is a THEOREM,             *)
(*  [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope       *)
(*  facts (O10) already assumes.                                              *)
(*  IndParamsStatement             PCUICValidityProj.v; the parameter subslet, *)
(*                                 for [cd_eta_record] alone                  *)
(*  Whred1CumulSpecAtStatement     Conversion/Legacy/PCUICAlgoConv.v   (O2 at one Σ) *)
(*  relevance_exclusive            Conversion/Legacy/PCUICNormalLegacy.v; PROVED in  *)
(*                                 PCUICRelevanceUnique.v as                  *)
(*                                 [relevance_exclusive_of_agree], from       *)
(*                                 uniqueness of types                        *)
(*                                 ([PCUICNormalComplete.DeepTypeAgree])      *)
(*                                 and [TypeCtorInjStatement]                 *)
(*  whred1_subject_reduction       Conversion/Legacy/PCUICWhnfProgress.v  (= O1);    *)
(*                                 DERIVED, not assumed, in AlgoConvComplete, *)
(*                                 AlgoConvEta and AlgoConvSym, by            *)
(*                                 [whred1_sr_from_named_debt] from the four  *)
(*                                 hypotheses those files already take.  Only *)
(*                                 PCUICNoBlock.v still assumes it, and there *)
(*                                 deriving it would mean adding four         *)
(*                                 hypotheses to remove one.                  *)
(*  Whred1CumulSpecStatement       Conversion/Legacy/PCUICAlgoConv.v      (= O2)     *)
(*  NeTypeEqStatement              Conversion/Legacy/PCUICAlgoConv.v      (= O14)    *)
(*  ConvTypeIndependenceStatement  Conversion/Legacy/PCUICAlgoConv.v          *)
(*  NeTypeEqAlgoStatement          Conversion/Legacy/PCUICAlgoConvEta.v       *)
(*  no_type_former_at_prod         Conversion/Legacy/PCUICNoBlock.v; PROVED in       *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [no_type_former_at_prod_of_inj]            *)
(*  no_sort_at_sProp               Conversion/PCUICSortRelevance.v; PROVED in *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [no_sort_at_sProp_of_inj]                  *)
(*  arity_reach_not_sort           PCUICRecordEta.v; PROVED in                *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [arity_reach_not_sort_of_inj], from        *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [relevance_exclusive]   *)
(*                                 and [cumul_typing_gaps], and WITHOUT       *)
(*                                 [telescope_chain_app]                      *)
(*  ctor_param_telescope           PCUICRecordEta.v                           *)
(*  beta_obligation                Conversion/Legacy/PCUICAlgoConvSound.v     *)
(*  ind_spine_inversion            Conversion/Legacy/PCUICAlgoConvSound.v     *)
(*  record_eta_ctor_spine          Conversion/Legacy/PCUICAlgoConvSound.v     *)
(*  telescope_chain_app            PCUICIndSpine.v                            *)
(*  ind_telescope_chain_ind        PCUICConstructSpine.v; PROVED in           *)
(*                                 PCUICInjectivity.v as                      *)
(*                                 [ind_telescope_chain_ind_of_inj], not      *)
(*                                 through [telescope_chain_app] but as       *)
(*                                 section 11's shape propagation carrying    *)
(*                                 the inductive's name and the spine length  *)
(*  branch_spine_subst_stmt        PCUICIotaTyping.v; fields of               *)
(*  iota_irrel_rhs_stmt            PCUICIotaTyping.v; [cumul_typing_gaps],    *)
(*  proj_arg_typing_stmt           PCUICIotaTyping.v; which applies the three *)
(*                                 lemmas that turn them into (G2a), (G2a')   *)
(*                                 and (G2e).  The record carries the SPINE   *)
(*                                 facts, so each is paid for once.           *)
(*  no_prod_chain_to_sort          Conversion/Legacy/PCUICWhnfTypeShape.v (the one   *)
(*                                 residue [whnf_type_shape] still rests on); *)
(*                                 PROVED in PCUICInjectivity.v as            *)
(*                                 [no_prod_chain_to_sort_of_inj], from       *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [SpecTypedStatement]    *)
(*                                 and [relevance_exclusive]                  *)
(*  AlgoReflNeStatement            HELD HERE, assumed by nothing; taken as an *)
(*                                 explicit parameter by the [cn_App],        *)
(*                                 [cn_Case] and [cn_Proj] branch lemmas of   *)
(*                                 AlgoConvComplete                           *)
(*  sort_chain_leq                 Conversion/Legacy/PCUICWhnfTypeShape.v (the whole *)
(*                                 cost of reflexivity's [cd_Sort] AND        *)
(*                                 [cd_Prod] branches, consumed by            *)
(*                                 AlgoConvComplete as [hSortChain]).         *)
(*                                 PROVED in PCUICInjectivity.v as            *)
(*                                 [sort_chain_leq_of_inj], from              *)
(*                                 [TypeCtorInjStatement], (O2),              *)
(*                                 [WhnfOfStatement], [relevance_exclusive]   *)
(*                                 and [cumul_typing_gaps]                    *)
(*                                                                            *)
(*  How this list was produced, so it can be reproduced rather than trusted:  *)
(*  every name bound by a [Context] anywhere in pcuic/theories was collected  *)
(*  mechanically, and those not appearing in the table above were looked up.  *)
(*  Do the same after changing anything, since the table above is maintained  *)
(*  by hand.  Watch in particular for a consumer that assumes a statement     *)
(*  INLINE, in unfolded form, rather than by name: such a one is invisible to *)
(*  a search for the statement's name.                                        *)
(* ========================================================================== *)


(* ========================================================================== *)
(** * RESTATEMENT: proved elsewhere; not debt *)
(* ========================================================================== *)

(** (O3), which is where the [cumulSpec0] derivations come from, at the two
    checking layers.  Both are projections of [algo_impl_spec_all]. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICConvAssembly.v proves
    it, as [assembled_O3A], but cannot serve it: it requires
    Conversion/Legacy/PCUICAlgoConvType.v and hence Conversion/Legacy/PCUICAlgoConvSubst.v.
    Conversion/Legacy/PCUICSoundnessOf.v exists for that reason and sits before all
    six consumers, none of which is in its [Require] closure, so each applies
    [algo_impl_spec_check_of] and takes that definition's eight hypotheses
    instead. *)
(** Proved as [algo_impl_spec_check_of] of Conversion/Legacy/PCUICSoundnessOf.v,
    which reads the first projection off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v (O3). *)
```

</details>

<details>
<summary>Original line 532: Weak-head comparison soundness, supplied by [PCUICSoundnessOf.algo_impl_spec_whnf_of] as a projection of the mut…</summary>

```text
(** (O3) at the whnf layer, a projection of [algo_impl_spec_all].  Same input
    as (O4)'s [hO3D], and used for the same thing. *)
(** [DISCHARGED]. Assumed by nothing.  The six files that assumed it apply
    [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, for the reason
    given at the checking layer just above: the two are the first and second
    projection of one induction and are discharged together, at the same
    price. *)
(** Proved as [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v,
    which reads the second projection off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v (O3). *)
```

</details>

<details>
<summary>Original line 547: Algorithmic type conversion at a fixed environment, supplied by [PCUICAlgoConvType.conv_type_conv].</summary>

```text
(** (O4), proved in Conversion/Legacy/PCUICAlgoConvType.v. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvType.v comes
    before all four consumers, and none of them is in its [Require] closure,
    so each applies [conv_type_conv] and takes that theorem's eleven
    hypotheses instead. *)
(** Proved as [conv_type_conv] of Conversion/Legacy/PCUICAlgoConvType.v at a fixed
    environment, and as [algo_type_conversion] uniformly in it (O4). *)
```

</details>

<details>
<summary>Original line 560: Typed weak-head normalization in the form consumed by [cc_red]</summary>

```text
(** Weak head normalisation, in the form [cc_red] consumes.  NOT a gap: it is
    [red_typed_to_whnf_whnf] of Conversion/Legacy/PCUICNoBlock.v, proved there from
    [NormalizationIn] and that file's five progress residues, and [whnf_of] of
    Conversion/Legacy/PCUICAlgoConvSym.v is one line over the same five. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvComplete.v
    takes the five progress residues and applies [red_typed_to_whnf_whnf]
    itself. *)
(** Proved as [red_typed_to_whnf_whnf] of Conversion/Legacy/PCUICNoBlock.v, and as
    [whnf_of] of Conversion/Legacy/PCUICAlgoConvSym.v. *)
```

</details>

<details>
<summary>Original line 573: Both subjects of declarative conversion are typed at its index</summary>

```text
(** Well-typedness of both sides of a specification conversion.  NOT a gap:
    this is [cumulSpec0_typing] of PCUICCumulTyping.v, which is proved and
    ends in [Qed], modulo the [cumul_typing_gaps] record its clients supply.
    Restated here so that this file does not take that record. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvComplete.v
    takes [cumul_typing_gaps] and applies [cumulSpec0_typing] itself. *)
(** Proved as [cumulSpec0_typing] of PCUICCumulTyping.v, modulo
    [cumul_typing_gaps]. *)
```

</details>

<details>
<summary>Original line 587: Sorting validity, supplied by [PCUICValidityFull.validity_sort_full].</summary>

```text
(** Validity.  A THEOREM of this branch. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvComplete.v
    applies [validity_sort_full] of PCUICValidityFull.v itself. *)
(** Proved as [validity_full] of PCUICValidityFull.v, under no hypothesis. *)
```

</details>

<details>
<summary>Original line 595: Checking-layer symmetry, proved in [PCUICAlgoConvSym]</summary>

```text
(** The one hypothesis that is NOT a section hypothesis of
    Conversion/Legacy/PCUICAlgoConvSym.v: symmetry at the checking layer, which is
    that file's own conclusion [conv_check_sym].

    It is here only because the two motives below are stated on the bare
    derivation, with the induction hypothesis of the mutual induction
    discarded.  That induction hypothesis is precisely the [All2] that
    [cumul_mfixpoint_swap] consumes, so a [cn_Fix] case kept inside the
    induction of PCUICAlgoConvSym.v needs no such assumption; see the header. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvSym.v proves
    it and requires Conversion/Legacy/PCUICAlgoConvSymFix.v, so the edge cannot be
    reversed; it did not have to be.  The three lemmas that assumed it in
    SymFix, [fix_swap_data_of_sym], [hFixSym] and [hCoFixSym], were used by
    NOTHING, in that file or out of it, so they moved into Sym after
    [conv_check_sym] and take the theorem in place of the hypothesis. *)
(** Proved as [conv_check_sym] of Conversion/Legacy/PCUICAlgoConvSym.v (O5). *)
```

</details>

<details>
<summary>Original line 616: Weak-head transitivity, supplied by [PCUICAlgoConvTrans.conv_whnf_trans] under its section dependencies.</summary>

```text
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvTrans.v proves
    it and requires Conversion/Legacy/PCUICAlgoConvComplete.v, so the edge cannot be
    reversed and does not have to be: [conv_check_trans] and [complete_Trans]
    live in Trans, after [conv_whnf_trans], and goal 1 of (O8),
    [cumul_Trans], is CLOSED there rather than conditionally closed. *)
(** Proved as [conv_whnf_trans] of Conversion/Legacy/PCUICAlgoConvTrans.v. *)
```

</details>

<details>
<summary>Original line 629: Classification of weak-head normal types</summary>

```text
(** The four shapes of a weak head normal TYPE.  [whnf] has eight rules; the
    four this rules out ([tLambda], a constructor spine, a cofixpoint spine
    and a primitive) are not types, so the statement is inversion of typing at
    a sort and nothing about conversion.  It is the same species as
    [no_type_former_at_prod] and [no_junk_at_ind], which this development
    already parks. *)
(** [DISCHARGED]. Assumed by nothing.  AlgoConvComplete and AlgoConvEta bind
    [hShape] as a [Let], from [arity_reach_not_sort] and
    [no_prod_chain_to_sort]. *)
(** Proved as [whnf_type_shape] of Conversion/Legacy/PCUICWhnfTypeShape.v, down to
    the lambda residue. *)
```

</details>

<details>
<summary>Original line 647: Exclude a bare cofixpoint from inhabiting a sort</summary>

```text
(** The COFIXPOINT analogue of [hConstr]: a bare cofixpoint is not a type.
    It rules out [cd_CoFix] as an explanation of a comparison whose type index
    is a sort, exactly as [hConstr] rules out [cd_Construct].

    NOT a new global assumption: PCUICRecordEta.v derives it from
    [arity_reach_not_sort], the single residue [hConstr] already reduces to,
    and Conversion/Legacy/PCUICConvAssembly.v supplies both from that one hypothesis.
    It is a [Context] here only because the derivation lives in a file that
    depends on this one.  The argument is short: only [type_CoFix] and
    [type_Cumul] can conclude at a bare [tCoFix], so the type is [dtype decl]
    up to a chain of sort-indexed conversions, and [wf_cofixpoint] forces
    [dtype decl] to be a telescope over an applied inductive, which is
    [arity_reach].

    Refutation attempted and failed, as it must: a witness would be a
    cofixpoint whose type is a sort, and [wf_cofixpoint] pins that type's
    conclusion to a coinductive spine. *)
(** [DISCHARGED]. Assumed by nothing.  PCUICRecordEta.v proves it as
    [no_cofix_at_sort_from_reach] and depends on none of its five consumers,
    so each of them requires that file and takes [arity_reach_not_sort], the
    ONE residue, in place of this statement and of [NoCtorAtSortStatement]
    together. *)
(** Derived in PCUICRecordEta.v from [arity_reach_not_sort]; also assembled in
    Conversion/Legacy/PCUICConvAssembly.v. *)
```

</details>

<details>
<summary>Original line 675: Checking reflexivity specialized to types</summary>

```text
(** Reflexivity of the checking layer at a type, [algo_refl] of
    Conversion/Legacy/PCUICAlgoConvSym.v, taken as data here so that this file does
    not inherit that file's [hNoBlock], which is refutable.  It is not
    symmetry. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvSym.v proves
    it as [algo_refl] and requires Conversion/Legacy/PCUICSymAudit.v, so the edge
    cannot be reversed and does not have to be: the monomorphic audit lemmas
    live in Sym, after [algo_refl].  What that audit rests on is [hRefl] and
    [vg], and nothing else. *)
(** Proved as [algo_refl] of Conversion/Legacy/PCUICAlgoConvSym.v, at a type. *)
```

</details>

<details>
<summary>Original line 689: Eta-expand neutral comparisons at product types</summary>

```text
(** The product shape, which is eta.  PROVED, in
    Conversion/Legacy/PCUICAlgoConvEta.v; what follows is what that proof costs.  Eta
    expanding a neutral at a function type produces a comparison at the
    codomain whose subjects are one application longer, and the recursion
    terminates on the remaining arity of the type rather than on either
    derivation, so it needs a measure this file does not have.  Every piece of
    the conclusion is tied to a premise (the
    two subjects to their typings and their neutrality, the type to both
    typings), so the shape of refutation that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    does not apply: the only such variable is the inferred type [M], and it
    occurs in the [~W] premise.

    ** Where the measure comes from

    [NormalizationIn] on this branch is [Acc (cored Σ Γ)] on well typed terms,
    that is STRONG normalisation of [red1], so a measure exists in principle:
    the number of products in a normal form of the type.  What is missing is a
    way to speak of THE normal form.  The development has a deterministic WEAK
    HEAD strategy and deliberately no confluence, so a term has one weak head
    normal form but no canonical full normal form, and the natural measure is
    not definable without either confluence or a deterministic full reduction.
    This appears to be the only place in the development where one of those
    two is actually needed; everywhere else, [whred1_det] and [whnf_unique]
    are enough, transitivity included.  Note the contrast with the [cumul_Ind]
    case at a product type, where the number of eta steps is the remaining
    arity of the inductive, a natural number read off the declaration, so no
    such measure is needed there. *)
(** [DISCHARGED]. Assumed by nothing.  Conversion/Legacy/PCUICAlgoConvEta.v PROVES
    it as [neutral_at_prod], and Conversion/Legacy/PCUICAlgoConvComplete.v comes
    AFTER that file and applies the theorem.  The three lemmas Eta needs from
    Complete live in Conversion/Legacy/PCUICAlgoConvProps.v, so that this edge can
    run this way. *)
(** PROVED as [neutral_at_prod] of Conversion/Legacy/PCUICAlgoConvEta.v. *)
```

</details>

<details>
<summary>Original line 732: Exclude constructor spines from sort types using [PCUICRecordEta.no_constructor_at_sort_from_reach].</summary>

```text
(** The two facts that say a SORT and a CONSTRUCTOR SPINE cannot both be the
    type index of a comparison of two types.  Each rules out one rule of
    [conv_whnf] as an explanation of [A ≤D[Cumul] B : tSort S]. *)
(** [DISCHARGED]. Assumed by nothing.  PCUICRecordEta.v proves it as
    [no_constructor_at_sort_from_reach] from [arity_reach_not_sort], which is
    what its five consumers take instead. *)
(** Obtained in PCUICRecordEta.v from [arity_reach_not_sort], and also
    assembled in Conversion/Legacy/PCUICConvAssembly.v. *)
```

</details>

<details>
<summary>Original line 745: Checking reflexivity requires normalization followed by recursive comparison of the resulting forms</summary>

```text
(* ========================================================================== *)
(** * REDUCTION: genuinely open, strictly smaller than what it serves *)
(* ========================================================================== *)

(** Reflexivity of the checking layer.  This is the shape the owner asked for,
    and it is the ONE hypothesis this file parks in place of the removed rule.

    ** The recursion it stands for, and its measure

    Given [Σ ;;; Γ |- t : A]: normalise [A] to a weak head normal form [B]
    with [hWhnfOf], retype [t] at [B] with [retype_along_red], normalise [t]
    to a weak head normal form [t'], and case on the shapes of [B] and [t'].
    Every branch that closes does so by a rule of [conv_whnf] whose premises
    compare STRICT SUBTERMS of [t'] (and, at [cd_Prod], [cd_eta_fun] and
    [cd_CoFix], in an EXTENDED context), recursively at the checking layer.

    So the recursion is not structural in [t]: the subterms are subterms of
    [t'], the weak head normal form, and [t'] is not a subterm of [t].  The
    measure is the LEXICOGRAPHIC pair

        (the ordinal height of [Acc (cored Σ Γ) t],  size t)

    ordered lexicographically, which is well founded because

      - the first component exists on every well typed term: that is exactly
        [normΣ : NormalizationIn Σ], which on this branch is
        [Acc (cored Σ Γ) t] for well typed [t];
      - normalising [t] to [t'] either leaves [t] alone or takes at least one
        [whred1] step, and [whred1_red1] makes that a [red1] step, hence a
        [cored] step, so the first component strictly decreases and the second
        may do anything;
      - passing from [t'] to a strict subterm [s] leaves the first component
        no larger, since [red1] is a congruence, so a reduction sequence out
        of [s] lifts to one out of [t'] of the same length, and it makes the
        second component strictly smaller;
      - extending the context is harmless for the same reason: [red1] under a
        binder is a [red1] of the whole term, so the height of a subterm in
        [Γ ,, d] is bounded by the height of the term in [Γ].

    Nothing in the argument needs confluence, and nothing needs a canonical
    FULL normal form; contrast [NeutralAtProdStatement] of section 5, whose
    natural measure is the number of products in a normal form of the TYPE,
    which this development cannot speak of.

    ** Why it is parked here rather than proved

    Not for want of the measure: for want of INVERSION OF TYPING at a weak
    head normal form.  Every branch of the case analysis has to read the
    premises of its rule off the typing derivation of [t'] at [B], and this
    branch has no inversion principles beyond [inversion_Sort_wf] and
    [inversion_Prod_codom] of PCUICValidity.v.  Concretely:

      - [B] a sort, [t'] an applied inductive: [cd_Ind] wants
        [declared_inductive], [consistent_instance_ext] and a TYPE FOR EVERY
        ARGUMENT, which is inversion at an inductive spine, i.e. a
        [typing_spine] this build does not have (PCUICSpine.v is not in
        pcuic/_RocqProject.in);
      - [B] an applied inductive, [t'] a constructor spine: [cd_Construct],
        the same at [declared_constructor];
      - [t'] a cofixpoint: [cd_CoFix] wants the guard, the two [All]s and
        [wf_cofixpoint], which is inversion at [tCoFix];
      - [t'] NEUTRAL: the [cd_ne] family, which wants reflexivity of the
        NEUTRAL judgement, [AlgoReflNeStatement] below, a second mutual
        induction structural on the [whne] derivation.  FIVE of its seven
        cases are discharged in Conversion/Legacy/PCUICAlgoConvComplete.v:
        [refl_at_tRel] ([cn_Rel]), [refl_ne_const], [refl_ne_fix],
        [refl_ne_cofix] and [refl_ne_proj].  Two are not, and each wants one
        specific thing beyond the recursion:

          - [cn_Case] wants the scrutinee's [~W] premise in BOTH directions
            and reflexivity of [cumul_predicate] and [cumul_branches], so it
            is the largest of the seven and not blocked on anything the others
            are not.

    Five branches are NOT of that species and they are settled below.

      - [B] a sort, [t'] a SORT: [refl_at_sort], whose whole cost is
        [sort_chain_leq] of Conversion/Legacy/PCUICWhnfTypeShape.v.  The four side
        conditions of [cd_Sort] come from the typing derivation
        ([typing_wf_local], [typing_sort_wf] twice and [typing_wf_sort]), the
        [Conv] comparison is [compare_sort_refl], and the universe bound is
        the chain statement applied to [typing_sort_type].
      - [B] a sort, [t'] a PRODUCT: [refl_at_prod], and it costs NOTHING the
        sort branch did not.  [cd_Prod] mirrors [type_Prod] premise for
        premise, so [prod_type] carries them at the base of its chain and
        [prod_type_chain] hands them back together with a [sort_chain] from
        [Sort.sort_of_product s1 s2]; the bound is [sort_chain_leq] again, at a
        different base sort, which is why that statement is stated over an
        arbitrary sort rather than over [Sort.super].  The two comparison
        premises are the recursion at the domain and at the codomain.
      - [t'] a VARIABLE, at ANY type: [refl_at_tRel], free, [cn_Rel] taking
        its inferred type from a typing premise.
      - [B] a product, [t'] a LAMBDA is FREE: [refl_eta_lambda].
      - [B] a product, [t'] NOT a lambda is the residue, and it is NOT
        [NeutralAtProdStatement] alone; see [refl_at_prod_neutral] and the
        note above it.  Its NEUTRAL half is now unconditional, since
        [NeutralAtProdStatement] is discharged: what is left of that branch is
        a weak head normal form of function type that is an applied inductive,
        an applied constructor or an applied cofixpoint with a spine short of
        its declared arity.

    ** Refutation attempted

    Every variable of the statement occurs in the premise [Σ ;;; Γ |- t : A],
    so the shape that refuted [hProjTy], [hProjTypes] and five other
    statements of this development, a variable universally quantified that
    occurs only in the conclusion, does not apply: there is no such
    variable.  Nor is the statement vacuous or too strong: it
    is [cumul_Refl] of [cumulSpec0] read algorithmically, it is provable in
    logrel-mltt (Properties.agda's [refl~], [reflConv↑] and [reflConv↓], by
    exactly the recursion described above), and the branch lemmas below
    exhibit five of its cases discharged. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hRefl), AlgoConvSym (hRefl).   *)
(** Reflexivity of the checking layer; eleven cases of (O8) go through it. *)
```

</details>

<details>
<summary>Original line 879: Substitute convertible definition bodies into a comparison under a [vdef] binder</summary>

```text
(** The substitution congruence at a LET binding, and the ONE thing goal 12 is
    missing.  Everything else about [cumul_LetIn] is discharged below: both
    subjects zeta step and so does the conclusion type, and the two lemmas
    above absorb all three steps.  What is left is that the induction
    hypothesis compares [u] and [u'] in [Γ ,, vdef na t ty] while the goal
    compares [u {0 := t}] with [u' {0 := t'}] in [Γ].

    NOT proved, and not provable by induction on the algorithmic derivation.
    Conversion/Legacy/PCUICAlgoConvSubst.v settles that in its header: weak head
    normal forms are not stable under substitution, so every rule of
    [conv_whnf] carrying a normal form premise is unreplayable, and the two
    neutral judgements are not even stable AS STATEMENTS.  That file obtains
    the algorithmic congruence only by routing through the declarative one and
    back, and the way back is (O8), which is what this file is proving.  Its
    declarative counterpart, [cumulSpec0_subst0], is proved there outright, so
    this statement is a consequence of (O9) and not an independent axiom.

    Tied to the rule's data, as rule 2 of this development demands: each of
    [Γ], [na], [t], [t'], [ty], [codom], [u] and [u'] occurs in a premise, so
    the refutation that caught [hProjTy] and [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, has nothing
    to attack.  Two instantiations were tried against it and neither refutes
    it: at [t' := t] and [u' := u] the conclusion is reflexivity at
    [u {0 := t}], which [complete_Refl] proves; at [u := tRel 0],
    [u' := tRel 0] and [codom := lift0 1 ty] the conclusion is the premise
    [Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty] back again.  The conclusion is also well
    typed on the right, which is the other way a statement of this shape goes
    wrong: [u'] is typed at [codom] in [Γ ,, vdef na t ty] and [t'] is only
    CONVERTIBLE to [t], but conversion of contexts types [u'] in
    [Γ ,, vdef na t' ty] as well, so [u' {0 := t'}] is typed at
    [codom {0 := t'}], which is convertible to the index above. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hLetSubst). *)
(** The substitution congruence at a [vdef] binder; goal 12. *)
```

</details>

<details>
<summary>Original line 922: Compare two instances of a transparent constant body</summary>

```text
(** The residue of the TRANSPARENT half of [cumul_Const]: two instantiations
    of the same constant body are convertible when the two instances are
    positionwise equal.  This is congruence of the algorithm under universe
    instance substitution, and it is not derivable from the rules here: the
    two bodies are arbitrary terms differing only in their instances, and no
    rule of [conv_whnf] relates two such terms without descending into them.

    Every variable of the conclusion is pinned by a premise: [body] by
    [cst_body], [decl] and [c] by [declared_constant], both instances by their
    consistency premises and by [cmp_universe_instance], and the type by the
    typing premise.  The refutation shape that caught [hProjTy] and
    [hProjTypes], a variable quantified but occurring only in the conclusion,
    therefore has nothing to attack.  At [u' := u] it degenerates to
    reflexivity at [body@[u]], which [complete_Refl] proves. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hConstBody). *)
(** Congruence under universe instance substitution; goal 8, transparent
    half. *)
```

</details>

<details>
<summary>Original line 950: The converse of record-eta soundness: recover comparisons of projections from a comparison of reconstructed records</summary>

```text
(** ** 5c. Record eta, goal 29

    The residue here is the CONVERSE of (O10).  (O10) says the pairwise
    comparison of projections implies the specification's single comparison of
    two rebuilt records, and its comment in PCUICAlgoConv.v says in as many
    words: "Stated in the direction the easy direction needs; the converse is
    what the hard direction will need."  This is the hard direction, so what is
    needed is the converse, and it is stated here rather than assumed silently.

    It carries the normalisation, and it has to.  [cd_eta_record] demands both
    subjects be weak head normal forms, and the peeling of section 5b does not
    help: the two rebuilt records are CONSTRUCTOR SPINES, which are already
    weak head normal and never step, so no strategy step relates the record
    built over [t] to the one built over the normal form of [t].  Moving
    between them is a congruence, not a reduction, which is why the statement
    takes the two reductions as premises and returns the [Alli] at the normal
    forms.

    Every variable of the conclusion is pinned by a premise: [args] and [univ]
    by the two typings, [idecl] and [mdecl] by [declared_projection], and [t']
    and [u'] by the two [red_typed] premises.  The refutation shape that caught
    [hProjTy] and [hProjTypes] therefore has nothing to attack.  The length
    equation is returned rather than assumed because it is not available at
    this rule: [cumul_η_record] does not carry it, while [cd_eta_record] needs
    it, and it is a fact about the inductive's arity, not about conversion. *)
(** [REDUCTION]. Consumed by AlgoConvComplete (hEtaRec). *)
(** The converse of (O10); goal 29. *)
```

</details>

<details>
<summary>Original line 1003: Recover the inductive head and spine length of a neutral comparison&#x27;s inferred type, together with its typing</summary>

```text
(** The inferred type of a neutral comparison whose left subject has an
    applied inductive type is again an applied inductive of the SAME
    inductive, with a spine of the same length, and is itself a type of that
    subject.  This is what [cd_ne_ind] does not say: it leaves [M]
    existential, and (O14), [NeTypeEqStatement] of
    Conversion/Legacy/PCUICAlgoConv.v, is the principle it belongs to.

    ** The refutation this shape dodges

    The statement one would rather have is the RETARGETING,
    [t ~W[Conv] u ▹ M -> Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
     t ~W[Conv] u ▹ mkApps (tInd i univ) args], and that one is FALSE.  Take a
    record [R] with one parameter and a fixpoint [mfix] whose [dtype] is
    [R (2+2)], at an index [idx] with [nth_error mfix idx = Some decl]; a bare
    fixpoint is neutral, [whne_tFix_bare], and [tFix mfix idx] has type [R 4]
    by [type_Cumul].  [cn_Fix] PINS the inferred type to [decl.(dtype)], and
    [cnw_red] can only weak head reduce it, while [R (2+2)] is an applied
    inductive and so already a normal form: no reduction takes it to [R 4].
    So every premise of the retargeting holds and its conclusion is
    underivable.  Keeping the inferred type EXISTENTIAL and asking only for
    its shape is what survives that counterexample, which satisfies this
    statement with [M := R (2+2)]: same inductive, same spine length, and a
    type of the subject.

    Every variable of the conclusion is pinned by a premise ([M] by the [~W]
    premise, [i], [univ] and [args] by the typing premise), so the shape that
    caught [hProjTy] and [hProjTypes], a variable quantified but occurring
    only in the conclusion, has nothing to attack either. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
```

</details>

<details>
<summary>Original line 1043: Require projection result types of irrelevant records to be irrelevant</summary>

```text
(** The type of a projection out of an IRRELEVANT record is itself
    irrelevant.  This is the [cd_PI] branch, and it is the one branch of the
    case that is not about conversion at all: nothing in
    [declared_projection] constrains the sort of a field relative to the sort
    of the record, so this is a property of the well formedness of the
    inductive DECLARATION, and it is parked as such rather than derived.  It
    holds in the theory this development targets, where a structure in an
    irrelevant sort eliminates only into irrelevant sorts, so a record with a
    relevant field admits no projection; PCUIC's [declared_projection] does
    not record that restriction.

    Nothing about conversion appears in it, so the irrelevance refutation
    that killed "two neutrals are related only by a neutral comparison" has
    no purchase, and every variable of the conclusion is pinned by a premise:
    [c] by its typing, [mdecl], [idecl] and [pdecl] by [declared_projection],
    [u] and [args] by the typing of [c].  With [complete_PI] it closes the
    branch outright. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14; about the declaration only. *)
```

</details>

<details>
<summary>Original line 1071: Relate projection result types before and after weak-head reduction of the scrutinee</summary>

```text
(** The type of a projection is stable, up to [Cumul], under weak head
    reduction of the SCRUTINEE.  Three of the six branches need it, because
    the conclusion type of [cumul_Proj] is built from the scrutinee [c] while
    every rule of [conv_whnf] that applies speaks of its normal form [cn].

    This is NOT the refutable "a comparison may be taken at any type index":
    the two types here are tied to each other by the reduction [c ⇝w* cn]
    that is a premise, and are not two types that happen to share a subject.
    (That refutation, for the record, is at [Cumul]:
    [tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2] holds by [cd_Sort],
    whose bound is [super Type1 <= Type2], while the same comparison at
    [tSort Type1] would need [super Type1 <= Type1].)  At [cn = c] it
    degenerates to reflexivity at the projection type, which [complete_Refl]
    proves from the sort typing premise.

    It is parked rather than proved for the reason
    Conversion/Legacy/PCUICAlgoConvSubst.v records at [ConvCheckSubstLetStatement]:
    it is a substitution congruence, here along a reduction of one of the
    substituted terms, and the algorithmic relation admits none, weak head
    normal forms not being stable under substitution.  [hO2] and
    [red_typed_cumulSpec0] give the corresponding SPECIFICATION comparison at
    once; turning that into an algorithmic one is (O8), which is what this
    file is proving. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
```

</details>

<details>
<summary>Original line 1107: Compare projection reducts at the projection&#x27;s result type</summary>

```text
(** When the two normal forms make both projections REDEXES, the two
    contracta are comparable at the projection's type.  This is the
    [cd_Construct] and [cd_CoFix] branches at once: those are the only two
    shapes a weak head normal scrutinee can have that let [tProj] step, by
    [wh_proj] and by [wh_cofix_proj] respectively, [wh_proj_c] being ruled
    out by the scrutinee being normal.

    Neither branch is free.  At [cd_Construct] the two contracta are the two
    projected FIELDS, and the rule's [All3] compares the two spines at a list
    [typs] that the rule constrains in no way at all, so nothing ties the
    field comparison to the projection's type; recovering it means knowing
    that a well typed constructor spine has its arguments at the
    constructor's own argument types, which is the constructor spine analysis
    of PCUICConstructSpine.v and not conversion.  At [cd_CoFix] the two
    contracta are [tProj p (mkApps fn args)] for the two unfoldings, so the
    branch is a CORECURSIVE step: it reduces the case to itself at a larger
    term, and closing it needs the guarded coinduction this file does not
    have.

    The conclusion is pinned to the projection's OWN type and not asked at an
    arbitrary common type of the two contracta, which is what keeps the
    irrelevance refutation away: at an arbitrary type the statement would say
    that a comparison holding at one type holds at any other the two subjects
    have, and [cd_PI] refutes that.  Every variable of the conclusion is
    pinned by a premise: [arg] and [arg'] by the two step premises, [cn] and
    [cn'] by the [conv_whnf] premise and their typings, [u] and [args] by
    those typings, [pdecl] by [declared_projection]. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Proj], goal 14. *)
```

</details>

<details>
<summary>Original line 1149: Compare case reducts at the case&#x27;s result type</summary>

```text
(** Both case terms are redexes.  A weak head normal scrutinee that is not
    neutral leaves [wh_case] blocked, so the step is [wh_iota], [wh_iota_irrel]
    or [wh_cofix_case], and the statement says the two contracta are
    comparable at the case's own type.

    Neither of the two ways it arises is free.  At [wh_iota] the contracta are
    the two [iota_red]s, and relating them means relating the branch bodies at
    the branch type, which [cumul_branches] gives at the type list [typs] that
    the rule constrains in no way at all, and instantiating the branch context
    with the constructor's arguments, which is the constructor spine analysis
    of PCUICConstructSpine.v and not conversion.  At [wh_cofix_case] the
    contracta are two case terms again, on the two unfoldings, so the branch
    is a CORECURSIVE step and closing it needs the guarded coinduction this
    file does not have.  [wh_iota_irrel] is goal 21's own rule, which section
    6 already records as the one reduction rule that is not a strategy step.

    Every variable of the conclusion is pinned: [v] and [v'] by the two step
    premises, and the type by the same premises that pin it in
    [CaseNeutralStatement]. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Case], goal 15. *)
```

</details>

<details>
<summary>Original line 1196: Handle a case comparison where one side is normal and the other reduces</summary>

```text
(** One case term is normal and the other steps.  [conv_whnf_ind_mixed] above
    confines this to two rules, and its conclusion is a premise here so that
    whoever discharges the statement starts from that confinement rather than
    re-deriving it.

    Under [cd_PI] the scrutinee type is irrelevant, one scrutinee is neutral
    and the other is a constructor or cofixpoint spine, and this is goal 21's
    obstruction in another guise: [wh_iota_irrel] fires on the spine and
    nothing fires on the neutral, so the two sides are related only if the
    case's own type is irrelevant too, which does not follow (a record in an
    irrelevant sort may still eliminate into a relevant one).  Under
    [cd_eta_record] the scrutinee type is a record, the two scrutinees are
    related projectionwise, and again one side reduces while the other does
    not.

    Every variable of the conclusion is pinned by a premise, exactly as in
    [CaseNeutralStatement], and the conclusion is at the specification rule's
    own type for the same reason. *)
(** [REDUCTION]. Consumed by AlgoConvComplete. *)
(** From [cumul_Case], goal 15; confined to proof irrelevance and record
    eta. *)
```

</details>

<details>
<summary>Original line 1249: Completeness restricted to types compared at a sort</summary>

```text
(** (O8), the hard direction, [SpecImpliesAlgoStatement] of PCUICAlgoConv.v at
    this [Σ].  It is NOT discharged anywhere on this branch and is explicitly
    out of scope there; it is assumed here because, as the header argues, no
    weaker bridge can do the job.  Every algorithmic statement below rests on
    it, and nothing above does.

    Split in two on purpose.  [hO8Ty] is (O8) restricted to comparisons of two
    TYPES, at a sort.  That restricted form is all the clients need, since what
    they have to move is a type index, and it is the only form
    [conv_check_subst0_sort] below uses; the unrestricted [hO8] is used only
    where the conclusion sits at an arbitrary type.  Keeping them apart says
    precisely how much of the hard direction each result costs. *)
(** [REDUCTION]. Consumed by AlgoConvSubst (hO8Ty), AlgoConvSym (hO8Ty). *)
(** (O8) restricted to two types compared at a sort. *)
```

</details>

<details>
<summary>Original line 1295: After swapping cofixpoint blocks, compose the reversed declared-type comparison with the original reindexing to …</summary>

```text
(** The [cd_CoFix] residue of (O5), and it is the SAME transitivity that
    [hCoFixReindex] of Conversion/Legacy/PCUICAlgoConvType.v is, composed on the
    other side.

    [cd_CoFix] concludes at an arbitrary [A] and carries its own re-indexing,
    [dtype decl ≤A[Cumul] A], where [decl] is the declaration at [idx] in the
    LEFT mfixpoint.  Swapping the two sides makes the left mfixpoint [mfix']
    and the declaration [d'], so the swapped rule wants
    [dtype d' ≤A[Cumul] A], and what the induction supplies is the backward
    comparison [dtype d' ≤A[Conv] dtype decl] carried by [cumul_mfixpoint].
    Composing the two is transitivity, at two different sort indices.

    Nothing else in the rule has to move: every other premise is carried
    twice, once at [mfix] and once at [mfix'], and [cumul_mfixpoint] is
    swapped by [cumul_mfixpoint_swap] of Conversion/Legacy/PCUICAlgoConvSymFix.v,
    which [cn_CoFix] already uses.

    Refutation attempted: every variable occurs in a premise, [d'] and [sx]
    included, and the conclusion is at the rule's own [tSort s] rather than at
    an existential sort, so there is no variable free to vary in the
    conclusion alone.  The pattern that refuted [hProjTypes] does not apply. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hCoFixSymReindex). *)
(** The [cd_CoFix] residue of (O5). *)
```

</details>

<details>
<summary>Original line 1328: Compare the result types inferred by the two orientations of [cn_Proj]</summary>

```text
(** The residual at [cn_Proj], which infers a [subst0] over the scrutinee and
    the parameters while its swap infers one over the other scrutinee and the
    other parameters.

    [declared_projection] is what TIES the projection body to the
    environment, and that premise is what keeps the statement standing.
    Leaving the body universally quantified instead, occurring in the
    conclusion alone, is REFUTABLE, by [proj_ty_refutes] of
    Conversion/Legacy/PCUICSubstAudit.v: choosing [pd.(proj_type)] to be a de Bruijn
    index past the head of the substitution makes the conclusion compare a
    term that is not closed in its own context, which [cc_red]'s typing
    premise contradicts through [subject_closed], and
    [proj_ty_refutes_from_data] shows the two premises of that weaker shape
    are jointly satisfiable at [cn_Proj], so the refutation is not vacuous.
    With [declared_projection] in hand the projection type is not the
    auditor's to choose: [on_projection] places it in the projection context,
    so it is closed there, and the de Bruijn index the refutation needs does
    not exist.

    What is left is [ProjTySafeStatement] of Conversion/Legacy/PCUICSubstAudit.v, and
    [proj_ty_safe_of_O15] shows THAT is (O15) of
    Conversion/Legacy/PCUICAlgoConvSubst.v followed by [hO8Ty] and nothing else.  Two
    things separate the two statements: the passage from the two spine
    comparisons to the two
    [subslet]s, which is [projection_subslet] of PCUICValidityProj.v over
    [IndParamsStatement]; and the two universe instances, which
    [ProjTySafeStatement] deliberately keeps equal and whose general case is
    Typing/PCUICUnivInstanceCongr.v, the second of the two gaps the (O15) note
    lists. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hProjTy). *)
(** The [cn_Proj] residue of (O5).  It also produces the SWAPPED projection
    type at that sort, because [cn_Proj] carries the typing of its inferred
    type and the swap is at a new scrutinee, a new parameter spine and a new
    universe instance.  That is not extra debt: it is what validity gives once
    the substitution is known to be one. *)
```

</details>

<details>
<summary>Original line 1380: Constant symmetry must compare the declared type at two universe instances</summary>

```text
(** One inference rule whose swap is parked whole, stated as exactly the motive
    at that head former.  [cn_Const] infers [decl.(cst_type)@[u]] and its swap
    infers [decl.(cst_type)@[u']], so the residual is a UNIVERSE INSTANCE
    congruence for the ALGORITHMIC relation.  Typing/PCUICUnivInstanceCongr.v
    has it for the specification only, and lifting it means building a
    [cc_red], hence normalising [cst_type@[u]].

    Parking it at the motive is sound HERE and nowhere else on this list:
    [cn_Const] has no conversion premise, so its case binds no induction
    hypothesis and none is discarded.  [cn_Const_swap] of
    Conversion/Legacy/PCUICSymAudit.v proves the [~N] half unconditionally, and
    [hConstSym] is proved EQUIVALENT there to [const_univ_congr], a statement
    mentioning no symmetry; so the real debt at this rule is completeness of
    the checking layer, not symmetry.

    [cn_Fix], [cn_CoFix] and [cn_Case] must NOT be parked here in the same
    way: stating them at the motive on the bare derivation discards the
    induction hypothesis, so discharging them at that type would prove
    symmetry from symmetry.  They are closed inside the induction instead, by
    [cn_Fix_sym] and [cn_CoFix_sym] of Conversion/Legacy/PCUICAlgoConvSymFix.v and by
    [cn_Case_sym] of Conversion/Legacy/PCUICSymAudit.v, none of which assumes any
    symmetry. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hConstSym), PCUICSymAudit. *)
(** The [cn_Const] residue of (O5). *)
```

</details>

<details>
<summary>Original line 1411: Case symmetry uses the swapped predicate, scrutinee, and branch induction hypotheses</summary>

```text
(** The two residues of the [cn_Case] case, both stated over a [cn_Case]
    DERIVATION so that every piece of the conclusion is tied to the rule's own
    data, and neither mentioning symmetry.

    Parking a single [hCaseSym] here, at the motive, would be circular:
    [hCaseSym_entails_predicate_swap], [hCaseSym_entails_branches_swap] and
    [hCaseSym_entails_scrutinee_swap] of Conversion/Legacy/PCUICSymAudit.v derive the
    three swapped sub-comparisons from such a hypothesis and a [cn_Case]
    derivation alone, while the call site has [IHp], [IHc] and [IHbrs] in hand
    and would be dropping all three.

    What is left once the case is closed from those three induction hypotheses
    by [cn_Case_sym] is:

    - [hCaseTy], the comparison of the two INFERRED types, which is the same
      kind of residual as at [cn_App] and [cn_Proj]: the inferred type mentions
      the left predicate, the indices and the scrutinee, and the swap infers
      the primed one;
    - [hCaseCtx], the two context moves, which are congruence of
      [inst_case_context] under the predicate's own parameter and instance
      comparisons, transported to the relation (O12) consumes.  Both are
      structural and neither is about symmetry. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hCaseTy). *)
(** The first [cn_Case] residue of (O5). *)
```

</details>

<details>
<summary>Original line 1471: Reverse a telescope-guided spine comparison using the per-argument swapped comparisons</summary>

```text
(** ** Swapping the spine of [cd_Ind] and of [cd_Construct]

    These two are the price of tying the spine's argument types to the head's
    telescope.  A rule whose two sides merely shared a list of argument types
    [typs] that no premise related to the declaration could swap that list in
    one line with [All3_swap], and that line was free only because the list was
    free.  With the types read off the telescope, reading a spine backwards is
    not a syntactic operation:

      - [cs_cons] substitutes the LEFT argument into the codomain, so the
        swapped spine walks the telescope substituted with [args'] instead of
        with [args], and every intermediate domain moves;
      - the head type itself moves, from [idecl.(ind_type)@[u]] to
        [idecl.(ind_type)@[u']].

    Both moves are conversions, so what is really needed is stability of
    [conv_spine] under conversion of the type it is read against, which is
    (O4) for the spine plus injectivity of [tProd].  Neither can be used here:
    Conversion/Legacy/PCUICAlgoConvType.v, where (O4) lives, depends on this file.
    This is the same obstruction the NEUTRAL layers meet, which is why (O5) is
    stated existentially there; see the design note in
    Conversion/Legacy/PCUICAlgoConv.v, section 7.

    Both are given the per-argument swapped comparisons as DATA, in the
    [conv_spine_all] shape the induction actually produces, exactly as
    [fix_swap_data] and [case_swap_data] take theirs.  So neither of them
    assumes symmetry: they assume only that a spine whose arguments are known
    to compare both ways can be read backwards.

    Refutation attempted.  The shape refuted seven times in this development
    is a variable quantified universally and occurring only in the conclusion.
    There is none here: both conclusions are EXISTENTIAL in the type the
    swapped spine ends at, and every universally quantified variable occurs in
    a premise.  Asking instead for the swapped spine to end at the SAME type
    is refutable outright, since the end type of a spine is computed from the
    head's type and the arguments substituted into it, so it differs as soon
    as the telescope is dependent. *)
(** [REDUCTION]. Consumed by AlgoConvSym (hIndSpineSwap). *)
(** Reading [cd_Ind]'s spine backwards. *)
```

</details>

<details>
<summary>Original line 1552: Product transitivity aligns the right comparison&#x27;s sorts and codomain context with the left comparison</summary>

```text
(** [cd_Prod] against [cd_Prod].  The two derivations agree on the type index
    [tSort S] and on the middle product, and nothing else: the left one takes
    its domain comparison at [tSort s1] and its codomain comparison in
    [Γ ,, vass na a] at [tSort s2], the right one at its own [tSort s1'] and
    in [Γ ,, vass na' a'] at [tSort s2'].  Composing them therefore needs
    (O12), [ContextConversionStatement] of PCUICAlgoConv.v, to move the right
    codomain comparison to the left binder, and a re-indexing of both
    comparisons at the left derivation's sorts.

    That re-indexing is NOT the general principle "a comparison can be taken
    at any type index", which is REFUTABLE: with [pb = Cumul],
    [tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2] holds by [cd_Sort],
    whose bound is [Sort.super Type1 ≤ Type2], while the same comparison at
    [tSort Type1] would need [Sort.super Type1 ≤ Type1], and no other rule
    produces it ([cd_PI] needs [tSort Type1] irrelevant, [cd_ne_type] needs
    [tSort Type0] neutral).  What is
    true, and what this hypothesis asserts, is the re-indexing along the sorts
    the OTHER derivation's own premises make the middle product's domain and
    codomain inhabit; that is why the statement is over the two derivations
    rather than over one comparison and a free sort. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hProdTrans). *)
(** [cd_Prod] against [cd_Prod]. *)
```

</details>

<details>
<summary>Original line 1581: Compose spine comparisons after aligning their universe instances and substituted intermediate domains</summary>

```text
(** [cd_Ind] against [cd_Ind], and [cd_Construct] against [cd_Construct].

    The spine is a [conv_spine] walking the head's own type, so there is no
    free list of argument types to align, and what these two statements ask is
    sharper than such an alignment: the two spines are read against
    [idecl.(ind_type)@[u]] and [idecl.(ind_type)@[u']], and the second one
    substitutes [args'] where the first substitutes [args], so their
    intermediate domains differ by exactly the conversions the two derivations
    themselves establish.  Re-reading the second at the first's types is
    therefore stability of [conv_spine] under conversion of the type it walks,
    which is (O4) for the spine plus injectivity of [tProd]; neither is
    available here, since Conversion/Legacy/PCUICAlgoConvType.v depends on this file
    through Conversion/Legacy/PCUICAlgoConvComplete.v.  So these are not provable
    here; they say what is actually missing instead of hiding it behind a free
    list of types.

    Both take the per-argument induction hypotheses as DATA, in the
    [conv_spine_all] shape the induction produces, so neither assumes
    transitivity of the argument comparisons: those compose by themselves.

    Refutation tried, the pattern being a variable quantified universally and
    occurring only in the conclusion.  There is none: every variable of either
    statement occurs in a premise, and the conclusion is at the FIRST spine's
    end type rather than at a fresh one, which is the whole content.  The
    [Cumul] mismatch of two sort indices that refutes re-indexing in general
    does not apply either: every comparison here is at [Conv], both rules
    comparing their instances and their arguments at [Conv] because inductive
    cumulativity is out of scope for this development. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hIndSpineTrans). *)
(** [cd_Ind] against [cd_Ind]. *)
```

</details>

<details>
<summary>Original line 1652: Transitivity for eta comparisons with a constructor spine in the middle</summary>

```text
(** The four pairs [cd_Construct]'s unrestricted type index creates:
    [cd_eta_fun] against [cd_Construct] and [cd_eta_record] against
    [cd_Construct], in both orders.  In all four the MIDDLE term is a
    constructor spine, at a product type or at a record type, and the
    composite has to be built by the eta rule, whose premises the constructor
    rule does not carry: at a product it needs the two eta expansions
    compared, at a record it needs the projections compared.

    This is transitivity restricted to a constructor spine in the middle.  It
    does NOT entail the theorem, which needs every other pair as well, and it
    is not assumed anywhere else in this file.  The alternative repair,
    restricting [cd_Construct]'s type index to an applied inductive, is
    REFUTED: a partially applied constructor such as [@cons nat] is a weak
    head normal form of product type, so [cd_Construct] at a [tProd] index has
    both its typing premises and the restricted rule would lose those
    comparisons.  Partially applied spines are reached through [cd_eta_fun]
    instead, which is exactly why this overlap exists. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hConstructMid). *)
(** Transitivity restricted to a constructor spine in the middle. *)
```

</details>

<details>
<summary>Original line 1678: Transitivity for eta comparisons with a bare cofixpoint in the middle</summary>

```text
(** The same four pairs for [cd_CoFix], and for the same reason: that rule too
    concludes at an ARBITRARY type index, read off its two re-indexing
    premises, so it overlaps [cd_eta_fun] at a product type and
    [cd_eta_record] at a record type, in both orders.  The middle term is a
    bare cofixpoint, and the composite has to be built by the eta rule, whose
    premises [cd_CoFix] does not carry.

    Restricting the index is not an option here either, and less so than at
    [cd_Construct]: [cumul_CoFix] in the specification concludes at
    [dtype decl], which is an arbitrary type, and pinning the algorithmic rule
    to it is what refutes (O4); see the design note at [cd_CoFix].

    This is transitivity restricted to a bare cofixpoint in the middle.  It
    does NOT entail the theorem, and it is not assumed anywhere else in this
    file.  [cd_CoFix] against [cd_CoFix] does NOT use it: that pair composes
    by [cumul_mfixpoint_compose] and the LEFT rule's own re-indexing premise,
    with no residue.

    Refutation attempted: every variable occurs in a premise, and the middle
    term is pinned to a [tCoFix], so this is not transitivity in disguise. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hCoFixMid). *)
(** Transitivity restricted to a bare cofixpoint in the middle. *)
```

</details>

<details>
<summary>Original line 1707: Move the right record-eta projection comparisons to the type indices used by the left derivation</summary>

```text
(** [cd_eta_record] on the LEFT, against anything.  Its [Alli] premise
    compares the projections of [t] and [u] at the type index
    [subst0 (t :: List.rev args) ...], which mentions the LEFT term, so the
    induction hypotheses it carries can only consume a comparison of the
    projections of [u] with those of [v] AT THAT SAME INDEX.  This hypothesis
    supplies it, from the two derivations and the typing of [t].

    Two things it is not.  It is not the refutable shape with a FREE
    projection body: the body is tied to the environment by
    [declared_projection], so the de Bruijn index reading past the head of the
    substitution, which refutes that shape, does not exist ([on_projection]
    places the body in the projection context).  And it is not transitivity:
    it asserts nothing about [t], whose projections are then related to [v]'s
    by the rule's own induction hypotheses. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hEtaProjsMove). *)
(** [cd_eta_record] on the left, against anything. *)
```

</details>

<details>
<summary>Original line 1737: Compose neutral comparison at a record type with record eta</summary>

```text
(** [cd_ne_ind] against [cd_eta_record]: two neutrals compared at a record
    type, then an eta expansion.  The composite can only be [cd_eta_record],
    since [v] need not be neutral, so it needs the projections of [t] compared
    with those of [v]; and the LEFT derivation's only premise is the neutral
    comparison [t ~W u], whose induction hypothesis lives at the neutral layer
    and says nothing about projections.  So there is no induction hypothesis
    to discard here, which is what separates this from a hypothesis stated at
    the motive of a rule that does bind some.

    The refutation tried is a scoping one, as at [hEtaProjsMove]: choose a
    projection body reading past the head of the substitution.  It does not
    apply, for the same reason, [declared_projection] being a premise. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hNeEtaRecord). *)
(** [cd_ne_ind] against [cd_eta_record]. *)
```

</details>

<details>
<summary>Original line 1761: Align argument comparisons when composing two neutral applications</summary>

```text
(** [cn_App] against [cn_App].  The induction hypothesis at the head delivers
    the composite head comparison at the LEFT product [tProd na A B], so the
    rule can be rebuilt as soon as the right derivation's argument comparison,
    which is taken at ITS domain [A1], is read at [A].  Both products are
    inferred types of the same middle head [t'], which is what ties [A] to
    [A1]: PCUIC's subtyping is INVARIANT in the domain of a product, so two
    types of one neutral that are both products have convertible domains, and
    that is (O14), [NeTypeEqStatement] of PCUICAlgoConv.v, in the form this
    rule meets it.

    The refutation tried is the [Cumul] one recorded at [hProdTrans]: it does
    not apply, both comparisons being at [Conv] ([cn_App] compares its
    arguments at [Conv] and nothing else), and the free-variable pattern does
    not occur, [A] and [A1] both being pinned by the two head premises. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hAppArg). *)
(** [cn_App] against [cn_App]. *)
```

</details>

<details>
<summary>Original line 1784: Align fixpoint declaration-type comparisons at the left derivation&#x27;s sort</summary>

```text
(** The [dtype] alignment.  The right derivation's comparison of the two
    types is read at the sort the LEFT derivation's own existential picked.
    Stated over the two comparisons, so [Γ], [B], [C] and [s] are all pinned
    by a premise and only [A] and [s'] are not, each of them occurring in a
    premise alone.

    The refutation tried is the [Cumul] one recorded at [hProdTrans], a
    comparison of two sorts whose bound holds at one index and fails at
    another.  It does not apply: both [cumul_mfixpoint] clauses are at [Conv],
    where [cd_Sort] forces the two sorts equal and the index only has to bound
    their successor, and the first premise already types [B] at [tSort s].
    The free-variable pattern does not occur either, [s] being pinned by the
    first premise rather than universally quantified. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hMfixSortAlign). *)
(** The [dtype] alignment of [cn_Fix] and [cn_CoFix]. *)
```

</details>

<details>
<summary>Original line 1806: Move fixpoint body comparisons to the left block&#x27;s context and declared type</summary>

```text
(** The [dbody] alignment: the right derivation's body comparison is read in
    the LEFT fixpoint context at the LEFT type.  Both moves are the ones
    Conversion/Legacy/PCUICAlgoConvSymFix.v performs in the other direction, in
    [conv_check_move_body]: the context move is (O12), fed with the
    [cumul_ctx] that [cumul_ctx_fix_context] builds out of the WHOLE
    [cumul_mfixpoint] premise, and the type move is (O4) at the weakened
    [dtype] comparison, both fixpoint contexts having the same length.  The
    first premise is that whole premise, and it is what makes the context move
    stateable at all: one pair of declarations does not relate the two
    contexts.

    The refutation tried is again the [Cumul] one of [hProdTrans].  It does
    not apply, every comparison here being at [Conv].  Every variable of the
    conclusion occurs in a premise: [Γ], [mfix], [d] and [d'] in the third,
    [d''] in the fourth; [mfix'] and [s] occur in premises alone. *)
(** [REDUCTION]. Consumed by AlgoConvTrans (hMfixBodyAlign). *)
(** The [dbody] alignment of [cn_Fix] and [cn_CoFix]. *)
```

</details>

<details>
<summary>Original line 1835: Sort relevance is independent of the sorting derivation</summary>

```text
(** [REDUCTION]. Consumed by AlgoConvType (hRelUniq). *)
(** The relevance of the sort a type inhabits does not depend on the
    derivation.  PROVED in PCUICRelevanceUnique.v as
    [rel_sort_unique_of_agree], from uniqueness of types
    ([PCUICNormalComplete.DeepTypeAgree]) and [TypeCtorInjStatement]. *)
```

</details>

<details>
<summary>Original line 1846: Compose a constructor spine&#x27;s result-type comparison with conversion of the expected type</summary>

```text
(** The [cd_Construct] residue of (O4), and it is the SAME statement as
    [hCoFixReindex] just below, at the other rule that carries its own
    re-indexing.

    [cd_Construct] walks its spine against [type_of_constructor] with
    [conv_spine], which
    ends at a type [T] the telescope computes rather than at the conclusion
    type; pinning the conclusion to [T] would make the rule incomplete for the
    reason recorded at [cd_Ind] in Conversion/Legacy/PCUICAlgoConv.v, so the rule
    carries [T ≤A[Cumul] A] instead, exactly as [cd_CoFix] carries
    [dtype decl ≤A[Cumul] A].  (O4) then has to compose that premise with the
    type comparison it is given, and composing two conversions IS transitivity
    of the algorithmic relation at a sort index.

    Same status as [hCoFixReindex]: proved at the whnf layer as
    [conv_whnf_trans] of Conversion/Legacy/PCUICAlgoConvTrans.v, which cannot be
    imported here without closing a cycle through
    Conversion/Legacy/PCUICAlgoConvComplete.v.

    Refutation attempted, the pattern being a variable quantified in the
    conclusion only.  There is none: [T] occurs in the second premise, [A] in
    all three, [s] in the first two, [B] and [S] in the third, and the
    conclusion is stated at [tSort S] rather than at an existential sort so
    that the typing of [B] the case needs is the one the last premise already
    supplies through [conv_whnf_type_typed]. *)
(** [REDUCTION]. Consumed by AlgoConvType (hConstructReindex). *)
(** The [cd_Construct] residue of (O4). *)
```

</details>

<details>
<summary>Original line 1881: Compose a cofixpoint&#x27;s declared-type comparison with conversion of the expected type</summary>

```text
(** The [cd_CoFix] residue of (O4), and it is TRANSITIVITY of the type
    comparison, restricted to the one place the rule needs it.

    [cd_CoFix] carries its own re-indexing, [dtype decl ≤A[Cumul] A], the way
    [cd_Sort] carries [compare_sort Σ Cumul (Sort.super s') S]; see the design
    note at that rule.  (O4) has to rebuild the rule at [B], so it has to
    compose that premise with the type comparison [A ≤D[Cumul] B] it is given.
    At [cd_Sort] and [cd_Prod] the same step is [etransitivity] on
    [compare_sort] and costs nothing.  Here the re-indexing is a full
    conversion, so composing it IS transitivity of the algorithmic relation at
    a sort index.

    That statement is proved, at the whnf layer, as [conv_whnf_trans] of
    Conversion/Legacy/PCUICAlgoConvTrans.v.  It cannot be imported here:
    PCUICAlgoConvTrans.v goes through Conversion/Legacy/PCUICAlgoConvComplete.v,
    which needs (O4), so importing it would close a cycle.  So it is parked,
    in the shape the case meets, and every variable it quantifies over occurs
    in one of its premises.

    Refutation attempted: the pattern that killed [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, does not
    occur.  The only candidate is [S], and it occurs in the last premise; the
    conclusion is at [tSort S] rather than at an existential sort precisely so
    that the typing of [B] the case needs is the one the last premise already
    gives, through [conv_whnf_type_typed]. *)
(** [REDUCTION]. Consumed by AlgoConvType (hCoFixReindex). *)
(** The [cd_CoFix] residue of (O4). *)
```

</details>

<details>
<summary>Original line 1918: Compare projection type indices when the record parameters and universe instance change</summary>

```text
(** The [cd_eta_record] residue, and it is a comparison of two TYPE INDICES
    and nothing about projections.

    The shape to avoid here moves a projection comparison from
    [subst0 (t :: rev args) pd.(proj_type)@[univ]] to the same with [args'] and
    [univ'] with NOTHING relating the two spines or the two instances.  That
    shape is REFUTABLE, by [proj_types_refutes] of
    Conversion/Legacy/PCUICSubstAudit.v: with [pd.(proj_type)] chosen as a de Bruijn
    index reading past the head of the substitution, the conclusion compares a
    term that is not closed in its own context, which [cc_red]'s typing
    premise contradicts through [subject_closed].  It is also too weak to be
    worth having, since applied to the RAW [Alli] premise it drops [IHa].

    What is assumed instead is the residue that is left once the case is
    closed from [IHa] by [alli_proj_types_move] of that file: for the two
    spines and the two instances that [cd_Ind] ACTUALLY relates, the projection
    types substituted over them compare.  Every piece of the conclusion is
    tied to a premise: [args] to [args'] by the [All3], [univ] to [univ'] by
    [cmp_universe_instance], the projection bodies to the declaration, and [t]
    by its typing.  So the [subject_closed] test does not apply.

    This is (O15), [SubstListCongruenceStatement] of
    Conversion/Legacy/PCUICAlgoConvSubst.v, followed by (O8) restricted to types, at
    the substitution [t :: List.rev args] over the projection context, whose
    [subslet] is what [declared_projection] and the spine typing supply.  It is
    stated here in the shape the case meets rather than derived, because the
    passage from the spine typing to that [subslet] is the parameter subslet
    of PCUICIndSpine.v, which is carried separately. *)
(** [REDUCTION]. Consumed by AlgoConvType (hProjIndices). *)
(** The [cd_eta_record] residue of (O4). *)
```

</details>

<details>
<summary>Original line 2002: Environment-uniform cofixpoint reindexing</summary>

```text
(** The [cd_CoFix] residue of (O4), [hCoFixReindex] of
    Conversion/Legacy/PCUICAlgoConvType.v.  It is transitivity of the algorithmic
    type comparison at the one place [cd_CoFix]'s re-indexing premise needs
    it, and it is parked rather than assembled because the file that proves
    transitivity, Conversion/Legacy/PCUICAlgoConvTrans.v, goes through (O4) itself.
    See the comment at the hypothesis. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hCoFixReindex). *)
(** The environment-quantified [CoFixReindexStatement]. *)
```

</details>

<details>
<summary>Original line 2013: Environment-uniform uniqueness of the relevance of a type&#x27;s sorting derivation, used when assembling algorithmic…</summary>

```text
(** (O4)'s side conditions other than (O3) and the retyping bundle.

    - [relevance_exclusive] (Conversion/Legacy/PCUICNormalLegacy.v): a term is not both
      relevant and irrelevant.  PROVED in PCUICRelevanceUnique.v, from
      uniqueness of types and injectivity of the type constructors;
    - [no_sort_at_sProp] (Conversion/PCUICSortRelevance.v): a sort is never
      typed at [sProp];
    - [arity_reach_not_sort] (PCUICRecordEta.v, section 4): the one residue
      that "a constructor spine is not a type" reduces to.  (O4)'s [hConstr]
      is obtained from it by [no_constructor_at_sort_from_reach], so [hConstr]
      is not assumed;
    - [hRelUniq]: the relevance of the sort a type is typed at does not depend
      on which sorting derivation is used;
    - [hProjIndices]: the [cd_eta_record] residue of (O4), a comparison of the
      two TYPE INDICES, for the two parameter spines and the two universe
      instances that [cd_Ind] relates.  The looser shape that moves a
      projection comparison with nothing relating the two spines is refutable,
      in Conversion/Legacy/PCUICSubstAudit.v. *)
(** [REDUCTION]. Consumed by PCUICConvAssembly (hRelUniq). *)
(** The environment-quantified [RelSortUniqueStatement]. *)
```

</details>

<details>
<summary>Original line 2041: Placeholder for completeness of case comparison with neutral scrutinees</summary>

```text
(* ========================================================================== *)
(** * PLACEHOLDER: its conclusion IS the served goal restricted to a case *)
(* ========================================================================== *)

(** The branch [cn_Case] was written for: two NEUTRAL scrutinees, comparable
    at the scrutinee type, make the two case terms comparable.  It is parked
    whole, because [cn_Case] wants five things this case does not have, and
    each of the five is a known open item rather than a step of the argument.

    - The FOUR MIRROR premises, the return type judgement, the side
      conditions and the branch typing at the right hand predicate [p'].
      [cumul_Case] carries them only at [p].  They are inversion of the
      typing of [tCase ci p' c' brs'], which this file has (from
      [hSpecTyped]) but at the LEFT hand type [mkApps ptm (indices ++ [c])],
      so the inversion has to peel a [type_Cumul] first; the design note at
      [cn_Case] in Conversion/Legacy/PCUICAlgoConv.v records why the rule carries
      them.
    - The SWAPPED scrutinee premise, [c' ~W[Conv] c] at the [p'] spine.  This
      is the fourth mirror, and it is exactly what
      [hCaseSym_entails_scrutinee_swap] of Conversion/Legacy/PCUICSymAudit.v derives
      from a [cn_Case] hypothesis stated at the motive.  It is symmetry, (O5),
      and not something the induction hypothesis at the scrutinee supplies.
    - The forward scrutinee premise at the RIGHT type.  The induction
      hypothesis gives a checking comparison, and the neutral one it yields
      through [cd_ne_ind] infers a type of its own that the rule leaves
      existential; [cn_Case] pins the type to [p]'s own instance and
      parameters.  This is the same obstruction [NeutralIndTypeStatement] of
      section 5d isolates, and the same refutation applies to the naive
      repair of retargeting a neutral comparison to another type.

    Every variable of the conclusion is pinned by a premise: [cn] and [cn']
    by their typings and by the [conv_whnf] premise, [c] by the two typings
    of the case terms, [p'], [brs'] and [typs] by [cumul_predicate] and
    [cumul_branches], [indices] by the side conditions.  The conclusion is at
    the specification rule's OWN type and not at an arbitrary common type of
    the two case terms, which is what keeps the irrelevance refutation away:
    at an arbitrary type the statement would say that a comparison holding at
    one type holds at any other the two subjects have, and [cd_PI] refutes
    that. *)
(** [PLACEHOLDER]. Consumed by AlgoConvComplete. *)
(** Its conclusion IS goal 15's neutral branch; it reduces nothing. *)
```

</details>

<details>
<summary>Original line 2107: Placeholder for transitivity of neutral case comparison</summary>

```text
(** [cn_Case] against [cn_Case].  The rule carries seven typing premises at
    two predicates, a [cumul_predicate], a [cumul_branches] and TWO scrutinee
    comparisons, the forward one and the mirror one.  Composing two of them
    needs the predicate's return comparison
    moved between [Γ ,,, inst_case_predicate_context p] and the primed
    context, each branch body moved between its two branch contexts, and the
    mirror scrutinee premise rebuilt in the composite orientation, which is
    the one direction the induction hypotheses do not run in: the left
    derivation's mirror premise composes on the WRONG side.  That is the same
    obstruction (O5) meets at this rule, where it is [cn_Case_sym] of
    Conversion/Legacy/PCUICSymAudit.v plus [hCaseTy] and [hCaseCtx].

    Parked over the two DERIVATIONS, so that every piece of the conclusion is
    tied to the rule's own data, and with the right-hand side left as an
    arbitrary [v] so that no shape has to be guessed at the call site.

    ** Why this one is NOT replaceable by alignments, unlike [hMfixSortAlign]
       and [hMfixBodyAlign]

    The attempt was made and it fails.  The rule has eleven premises, and the
    composite needs all eleven, with the third predicate [p''] and the third
    branch list [brs''] read off the right derivation.  Seven of them cost
    nothing new:

    - [declared_inductive] is the left derivation's, the right one's being the
      same declaration by [decl_ind_inj];
    - the three typing premises at [p] and [brs] are the left derivation's,
      taken verbatim, which is why the composite is built at the LEFT sort
      [ps];
    - [cumul_predicate] and [cumul_branches] are composed by [IHp] and
      [IHbrs], which do carry the right hypotheses per element, after three
      ALIGNMENTS of exactly the species this section already parks: the
      [hArgsAlign] move between the two lists of parameter types, the move of
      the return comparison from [Γ ,,, inst_case_predicate_context p'] at
      [tSort ps'] to [Γ ,,, inst_case_predicate_context p] at [tSort ps], and
      the move of each branch body between the two branch contexts;
    - the FORWARD scrutinee premise needs no alignment at all, the motive at
      the [~W] layer accepting an arbitrary [pb'] and an arbitrary inferred
      type on the right: [IHc], of type
      [forall v pb' B, Σ ;;; Γ ⊢ c' ~W[pb'] v ▹ B ->
       Σ ;;; Γ ⊢ c ~W[Conv] v ▹ mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)],
      consumes the right derivation's forward premise verbatim.

    Four do not, and the last of them is what makes this hypothesis different
    in kind from [hMfixSortAlign] and [hMfixBodyAlign].

    The three typing premises at [p''] and [brs''] are the right derivation's,
    and the right derivation states them at ITS sort [ps'], while the
    composite, built at [ps], wants them at [ps].  Nothing forces [ps = ps']:
    the conclusion [mkApps ptm (indices ++ [c])] does not mention the sort, so
    the two derivations pick it independently, and building at [ps'] instead
    only moves the same problem to the LEFT triple.  Re-indexing a TYPING at
    another sort of the same term is not a re-indexing of a comparison; it is
    uniqueness of types, which this branch does not have.

    The fourth is the MIRROR scrutinee premise, and it is not an alignment of
    anything.  The composite must
    supply [Σ ;;; Γ ⊢ c'' ~↓[Conv] c ▹ mkApps (tInd ci p''.(puinst))
      (p''.(pparams) ++ indices'')].  In hand are the RIGHT derivation's
    mirror premise, which relates [c''] to [c'] at exactly that type, and the
    LEFT derivation's mirror premise, which relates [c'] to [c].  Composing
    them means composing on the LEFT of [c'], and the induction runs the other
    way: [IHc2] has type
    [forall v pb' B, Σ ;;; Γ ⊢ c ~W[pb'] v ▹ B ->
     Σ ;;; Γ ⊢ c' ~W[Conv] v ▹ mkApps (tInd ci p'.(puinst)) (p'.(pparams) ++ indices')],
    so it extends [c'] past [c] on the RIGHT and says nothing about [c''], and
    no induction hypothesis is attached to the right derivation's premises at
    all, [conv_mutrect] running on the left derivation alone.

    So closing that premise is composing two [~↓] derivations neither of which
    is a subderivation of the left one, which is the theorem itself and not a
    re-indexing.  Stating it would be transitivity at the [~↓] layer under
    another name, and trading this one hypothesis for that plus five others
    would be a worse bargain, not a better one.  It is therefore left as it
    is, with the account above of which premises it is really carrying. *)
(** [PLACEHOLDER]. Consumed by AlgoConvTrans (hCaseTrans). *)
(** The only hypothesis of the development that still assumes what is being
    proved. *)
```

</details>

<details>
<summary>Original line 2192: Refuted interface retained for its counterexample in [PCUICNoBlock]: the syntactic blocking predicate also inclu…</summary>

```text
(* ========================================================================== *)
(** * REFUTED: kept only because a machine checked refutation is attached to it*)
(* ========================================================================== *)

(** [REFUTED]. Consumed by PCUICNoBlock (hNoBlock). *)
(** REFUTABLE: see section 7 of Conversion/Legacy/PCUICNoBlock.v, which derives
    False from it at any environment with an inductive type. *)
```

</details>

## PCUICAlgoConvType

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvType.v)

<details>
<summary>Original line 2: Admissibility of algorithmic type conversion</summary>

```text
(** * (O4) Type conversion is admissible for the algorithmic system.

    The statement is [AlgoTypeConversionStatement] of PCUICAlgoConv.v: a
    comparison at [A] is a comparison at any [B] the algorithmic system itself
    puts above [A].  It is what makes leaving [cumul_Cumul] out of the
    algorithmic rules legitimate; see design note, section 6.

    ** The shape of the proof, and why it is not logrel-mltt's

    logrel-mltt proves the same thing in Definition/Conversion/Conversion.agda,
    as [convConv↑Term] and [convConv↓Term], from a DECLARATIVE type equality
    [Γ ⊢ A ≡ B].  Every case there has to recover the shape of [B] from that
    equality, which is what [Definition/Typed/Consequences/Equality.agda] is
    for ([ℕ≡A], [U≡A-whnf], [ne≡A], [Π≡A]), and the [η-eq] case additionally
    needs [injectivity] to split [Π F ▹ G ≡ Π F′ ▹ G′].

    Here the hypothesis is the ALGORITHMIC comparison [A ≤A[Conv] B : tSort S],
    which is already syntax directed: casing on it hands over the shape of both
    sides AND the comparisons of their components.  So none of
    [Consequences/Equality.agda] is needed, and neither is Pi injectivity: what
    [injectivity] extracts there, [cd_Prod] simply carries here.  That is the
    payoff of stating (O4) over the algorithmic relation rather than the
    declarative one.

    ** What is assumed

    All of it is named, and none of it is new:

    - (O2) and (O14), from which (O3) follows, and (O3) is what turns a type
      comparison into the [cumulSpec0] derivation [type_Cumul] consumes.
      Retyping the typing premises of a rule is most of the work in most
      cases.  (O3) itself is PROVED here; what the section takes is the eight
      hypotheses it is proved from in Conversion/Legacy/PCUICSoundnessOf.v.
    - [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v: a sort is never
      itself of an irrelevant sort.  Without it [cd_PI] could be the reason two
      TYPES are related, and then the relation between them carries nothing.
    - [arity_reach_not_sort] of PCUICRecordEta.v: the ONE residue that both "a
      constructor spine is not a type" and "a bare cofixpoint is not a type"
      reduce to, so [NoCtorAtSortStatement] and [CoFixTyStatement] are proved
      here rather than assumed.  Same role as the previous item, for
      [cd_Construct] and [cd_CoFix] read as comparisons of two types.
    - [RelSortUniqueStatement]: the relevance of the sort a term inhabits does
      not depend on which typing derivation is used.  This is what moves
      [cd_PI]'s [is_irrelevant] from the old type index to the new one.
    - [hConstructReindex] and [hCoFixReindex]: the re-indexing premise those
      two rules carry, composed with the type comparison, which IS
      transitivity of the algorithmic relation at a sort index.
    - [hProjIndices], the [cd_eta_record] residue: for the two spines and the
      two universe instances that [cd_Ind] actually relates, the projection
      types substituted over them compare.  This is (O15) of
      Conversion/Legacy/PCUICAlgoConvSubst.v followed by (O8) at a sort, and it
      mentions no projection comparison.

      The looser shape, which moves a projection comparison with NOTHING
      relating the two spines or the two universe instances, is REFUTABLE, by
      [proj_types_refutes] of Conversion/Legacy/PCUICSubstAudit.v; [hProjIndices]
      avoids it by quantifying over the data [cd_Ind] carries.  The
      [cd_eta_record] case is closed inside the induction, from [IHa] and
      [alli_proj_types_move].

    plus (O12) and the uniqueness of weak head normal forms, both proved. *)
```

</details>

<details>
<summary>Original line 102: [arity_reach_not_sort] excludes both constructor spines and bare cofixpoints from sort types.</summary>

```text
(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4.  [NoCtorAtSortStatement] and
    [CoFixTyStatement] are derived from it just below, so neither is
    assumed. *)
```

</details>

<details>
<summary>Original line 109: Exclude constructor spines from sort types.</summary>

```text
(** [NoCtorAtSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 113: Exclude bare cofixpoints from sort types.</summary>

```text
(** [CoFixTyStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 117: Dependencies used to instantiate checking-layer soundness from [PCUICSoundnessOf], including the reduction and r…</summary>

```text
(** (O3) is where the [cumulSpec0] derivations come from.  At the two
    checking layers it is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  (O10)'s [ind_spine_inversion] and [record_eta_typing] are
    reconstructed from it, so neither of those is assumed, and the sort of a
    PROJECTION's instantiated type is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 160: Instantiate checking-layer soundness.</summary>

```text
(** [AlgoImpliesSpecCheckStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 165: Instantiate weak-head comparison soundness.</summary>

```text
(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 170: Reindex constructor and cofixpoint comparisons after changing the expected type</summary>

```text
(** The re-indexing premise of [cd_Construct] and of [cd_CoFix], composed with
    the type comparison the case is given.  Composing two conversions at a sort
    index IS transitivity of the algorithmic relation, which is proved at the
    whnf layer as [conv_whnf_trans] of Conversion/Legacy/PCUICAlgoConvTrans.v; that
    file cannot be imported here, since it goes through
    Conversion/Legacy/PCUICAlgoConvComplete.v, which needs (O4), so the import would
    close a cycle.  Hence both are parked, in the shape the case meets.  Their
    comments in Conversion/Legacy/PCUICOpenStatements.v record the refutation tried
    against each. *)
```

</details>

<details>
<summary>Original line 565: Assemble type-conversion admissibility with the section dependencies quantified uniformly over environments.</summary>

```text
(* ========================================================================== *)
(** * (O4) at the type of [PCUICAlgoConv.AlgoTypeConversionStatement]         *)
(*                                                                            *)
(*  The section's hypotheses, taken uniformly in [Σ], which is the whole of   *)
(*  what [conv_type_conv] costs: relevance exclusivity, already isolated by   *)
(*  Conversion/Legacy/PCUICNormalLegacy.v; [gaps], the obligations                  *)
(*  [PCUICCumulTyping.cumulSpec0_typing] rests on; [hSort]; [hArityReach],    *)
(*  the ONE residue that both of the facts, a constructor spine is not a type *)
(*  and a bare cofixpoint is not a type, reduce to; uniqueness of the         *)
(*  relevance of a term's sort; the eight hypotheses (O3) is PROVED from in   *)
(*  Conversion/Legacy/PCUICSoundnessOf.v; the two re-indexings [hConstructReindex]   *)
(*  and [hCoFixReindex]; and last the index comparison [hProjIndices] that    *)
(*  the [cd_eta_record] case is left with once it is closed from its own      *)
(*  induction hypothesis.  Nothing here is new.                               *)
(* ========================================================================== *)
```

</details>

## PCUICAlgoConvSubst

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvSubst.v)

<details>
<summary>Original line 2: Substitution congruence for conversion</summary>

```text
(** * Congruence of substitution for conversion.

    Several places want the same thing: a comparison whose type index is a
    substitution instance has to move when the substituted terms move.
    Conversion/Legacy/PCUICAlgoConvType.v needs it for [hProjIndices].  This file is
    that lemma, and the first thing it has to say is where it can and cannot
    be proved.

    ------------------------------------------------------------------------
    1.  There is NO structural proof over the algorithmic relation
    ------------------------------------------------------------------------

    The obvious plan is to mirror [substitution_cumulSpec0] of
    PCUICSubstitution.v: one induction over the derivation, replaying each
    rule with every term instantiated.  That plan does not survive contact
    with the four judgements of [Conversion/Legacy/PCUICAlgoConv.v], and not for a
    fixable reason.

    (a) WEAK HEAD NORMAL FORMS ARE NOT STABLE UNDER SUBSTITUTION.  With
        [Γ' = [f : nat -> nat]] the term [tApp (tRel 0) a] is a [whne], hence
        a [whnf].  Substituting [tLambda _ nat (tRel 0)] for [f] turns it into
        a beta redex, which is neither.  Every rule of [conv_whnf] that
        carries a normal form premise is therefore unreplayable: [cd_ne],
        [cd_ne_type] and [cd_ne_ind] carry [whne] of their subjects,
        [cd_eta_fun] and [cd_eta_record] carry [whnf] of theirs, [cn_App]
        carries [whne] of both applications, and [cc_red] and [cnw_red] carry
        [whnf] of the reduct they stop at.

    (b) THE TWO NEUTRAL JUDGEMENTS ARE NOT EVEN STABLE AS STATEMENTS.  This
        is worse than a gap in a proof.  [Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A] holds
        only of terms whose head is blocked, and the counterexample of (a) is
        already a counterexample here: no rule of [conv_ne] has a beta redex
        as its subject, so there is no derivation to produce.  So the
        substitution lemma for [conv_ne] and [conv_ne_whnf] must land in
        [conv_check], never in the layer it started from.  The same holds for
        [conv_whnf], whose subjects are weak head normal by convention.

    (c) What IS stable is the reduction data, and it is worth recording why,
        because it is the half of the problem that has no obstruction.  A
        [whred1] step survives instantiation by a well-typed substitution,
        possibly degenerating to zero steps: [wh_beta] and [wh_zeta] commute
        with substitution outright, [wh_delta] touches a closed constant body,
        [wh_iota], [wh_proj] and the two cofix rules commute with it because
        [iota_red], [unfold_fix] and [unfold_cofix] do, and [wh_rel] is
        exactly [usubst]'s disjunction: its left branch gives the same step at
        the target variable, its right branch expands the let, so that the
        source is already the reduct and no step is needed.  Only the NORMAL
        FORM side breaks.

    ------------------------------------------------------------------------
    2.  What is proved here, and on what
    ------------------------------------------------------------------------

    Section [SpecSubst] proves the congruence over the DECLARATIVE relation
    [cumulSpec0], with no hypothesis beyond [wf Σ].  That relation has no
    normal form premises anywhere, so (a) and (b) do not arise, and the proof
    is short because the two halves are already available:

    - substituting the SAME term on both sides is [substitution_cumulSpec0];
    - moving the SUBSTITUTED TERM alone goes through beta, in three steps:
      [B{0:=a}] is [cumul_beta]-related to [tApp (tLambda na A B) a], that
      application is [cumul_App]-related to [tApp (tLambda na A B) a'] since
      [cumul_App] compares the arguments, and one more [cumul_beta] lands on
      [B{0:=a'}].  This is the whole content of the lemma, and it is why no
      induction is needed: [cumulSpec0] contains beta and an application
      congruence, so it can express 'the same function at two arguments'.

    Section [AlgoSubst] transports both to the algorithmic relation, and it
    cannot do so unconditionally.  It needs exactly two things, both of them
    named open statements of PCUICAlgoConv.v:

    - (O3) [AlgoImpliesSpecStatement], the easy direction.  This one is not
      assumed: it is [algo_impl_spec_check_of] of
      Conversion/Legacy/PCUICSoundnessOf.v, so what the section takes is that
      definition's own eight hypotheses instead;
    - (O8) [SpecImpliesAlgoStatement], the hard direction, in two forms: the
      restricted one, at comparisons of two TYPES, which is all the clients
      need and all that the one-variable congruence at a sort uses, and the
      unrestricted one, used only where the conclusion sits at an arbitrary
      type.

    That (O8) appears is not an accident of this proof and cannot be traded
    away.  By (b) the algorithmic statement is FALSE at the two neutral
    layers and provable only after re-normalising at the two checking layers,
    so any route to it has to rebuild a [cc_red] derivation for terms whose
    normal forms are not those of the source.  Rebuilding it from a
    declarative comparison is precisely (O8).  logrel-mltt is in the same
    position: it has no substitution lemma for [_⊢_[conv↑]_∷_] either, and
    obtains the corresponding facts from the fundamental theorem, i.e. from
    its completeness proof.

    So the honest summary is: congruence of substitution is NOT an
    independent structural gap.  It is a consequence of the coincidence
    theorem (O9), and the declarative half of it, which is the half the
    clients' side conditions actually rest on, is proved here outright.

    RENAMING is a different matter, and the contrast is the point of (a): a
    renaming sends a variable to a variable, so it preserves normal forms and
    the four judgements are closed under it by a plain structural induction,
    with no open statement assumed.  That is
    Conversion/Legacy/PCUICAlgoConvRename.v, and weakening is its corollary. *)
```

</details>

<details>
<summary>Original line 273: Algorithmic substitution uses soundness, declarative substitution, and completeness to rebuild the normalized ch…</summary>

```text
(* ========================================================================== *)
(** * The algorithmic congruence                                              *)
(*                                                                            *)
(*  Conditional on (O3) and (O8), for the reason spelled out in the header:    *)
(*  the statement is false at the neutral layers and needs re-normalisation    *)
(*  at the checking layers, and (O8) is what rebuilds a [cc_red] derivation.   *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 285: Dependencies used to instantiate checking-layer soundness from [PCUICSoundnessOf]</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  (O10)'s [ind_spine_inversion] and [record_eta_typing] are
    reconstructed from it, so neither of those is assumed, and the sort of a
    PROJECTION's instantiated type is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 326: Instantiate checking-layer soundness as the first projection of [algo_impl_spec_all].</summary>

```text
(** (O3), the easy direction, at the checking layer.  This is the same
    statement Conversion/Legacy/PCUICAlgoConvType.v carries as [hO3A], and it is the
    first projection of [algo_impl_spec_all].  PROVED here rather than
    assumed. *)
```

</details>

<details>
<summary>Original line 337: Apply the same substitution to both subjects and their type</summary>

```text
(** ** Step 1: stability, the same substitution on both sides

    The shape of [substitution_cumulSpec0], transported.  Note that it is
    stated only at the CHECKING layer: by (b) of the header the other three
    judgements do not admit a stable statement, and the versions of this
    lemma for them would have to land here anyway. *)
```

</details>

<details>
<summary>Original line 407: Iterated substitution congruence follows the telescope&#x27;s dependent entry types</summary>

```text
(** (O15) The ITERATED congruence: a whole substitution LIST moves.  This is
      the shape [hProjIndices] of Conversion/Legacy/PCUICAlgoConvType.v needs, where
      the two indices are [subst0 (t :: List.rev args) pd.(proj_type)@[univ]]
      and the same with [args'] and [univ'].

      Two things separate it from [cumulSpec0_subst0] above, and only the
      first is routine.

      - The list.  Iterating the one-variable lemma along a [subslet] means
        stating the pointwise comparison of [s] and [s'] at the types the
        telescope gives, i.e. at [subst0 (skipn i s)] of each declaration, and
        threading the re-indexing of the previous lemma through each step.
        Mechanical, but it is a genuine induction over [subslet] with a
        moving type index.

      - The UNIVERSE INSTANCE.  [univ] and [univ'] are related positionwise at
        [Conv] by [cmp_universe_instance (compare_universe Σ Conv)], not by
        syntactic equality, so the two projection types differ by a universe
        substitution as well as by a term substitution, and nothing in this
        file addresses that.  The ingredient is
        Typing/PCUICUnivInstanceCongr.v, not a substitution lemma. *)
```

</details>

## PCUICAlgoConvRenameIota

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvRenameIota.v)

<details>
<summary>Original line 2: Renaming of the projection reduct used by irrelevant iota</summary>

```text
(** * The [wh_iota_irrel] case of [whred1_rename]

    Conversion/Legacy/PCUICAlgoConvRename.v proves every case of [whred1_rename] but
    one, the [wh_iota_irrel] step, whose reduct is the projection list
    [make_projections] builds.  This file proves that case, from the rule's own
    premises and from four SHAPE equations relating the predicate and the
    branch to the inductive declaration.

    ** Why the shape equations are separate

    Typing/PCUICRenameTyp.v already pushes a renaming through the very same
    reduct, in [cumul_iota_irrel_rename], and it is allowed to read
    [wf_predicate] and [wf_branch] off the [type_Case] side conditions the
    [cumul_iota_irrel] rule carries.  [wh_iota_irrel] carries
    [PCUICReduction.red_iota_irrel]'s premises only: a [declared_inductive], a
    typing of the constructor spine, an [is_irrelevant], two [nth_error]s, a
    [wf_local] and a conversion.  None of them pins the predicate's parameter
    list to [ind_npars], its context to the indices, or the branch context to
    the constructor arguments, and a well typed instance where they are NOT
    pinned does exist: over an inductive in [SProp] with no parameter, no
    index and one nullary constructor, a predicate with an EMPTY [pcontext]
    satisfies all seven premises while [wf_predicate] fails, since
    [wf_predicate] asks for one binder per index plus one for the scrutinee.
    So "the shape equations follow from the rule's premises" is refutable and
    is not what is assumed anywhere; what Conversion/Legacy/PCUICAlgoConvRename.v
    keeps instead is the complementary CASE of the very statement it wants,
    which is a sub-statement of it and hence neither false nor vacuous.

    ** What is proved here

    Only the lengths of the predicate and of the branch are used, never the
    binder annotations [wf_predicate] and [wf_branch] also constrain, so the
    two commutation lemmas of Typing/PCUICRenameTyp.v are restated over the
    lengths alone ([rename_case_predicate_context_len],
    [rename_case_branch_type_len]); the original lemmas are untouched and
    still say what they said. *)
```

</details>

<details>
<summary>Original line 234: Extract only the context and parameter lengths needed by [case_shape]</summary>

```text
(* ========================================================================== *)
(** * The shape equations, read off a typing of the [tCase]                   *)
(* ========================================================================== *)

(** [wh_iota_irrel] does not pin the four numbers.  A TYPING of the subject
    does pin them: [type_Case] carries [case_side_conditions] and
    [case_branch_typing], and [wf_predicate], the branch's
    [eq_context_upto_names] and [wf_branches] between them give all four.

    PCUICInversion.v is not in [_RocqProject] on this branch (its dependencies
    are the untyped conversion stack this branch does not build), so the
    inversion is written here, and NARROWLY: only the four numbers
    [case_shape] asks for are extracted, never the rest of the side
    conditions.  Only two rules can conclude at a [tCase], [type_Case] and
    [type_Cumul], and the second only threads the induction hypothesis
    through.

    Stated OUTSIDE the section below, with [Σ] explicit, because the
    constructors of [typing] quantify over the environment: an induction on a
    typing derivation generalises it, and a motive mentioning a FIXED section
    variable cannot be formed.  Conversion/Legacy/PCUICWhnfTypeShape.v states
    [typing_lam_type] the same way and says so.

    The branch half is an [All2i] over the constructors, since that is the
    shape [case_branch_typing] hands it in; [All2i_nth_error_r] and friends
    read the single branch out of it. *)
```

</details>

## PCUICAlgoConvRename

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvRename.v)

<details>
<summary>Original line 2: Renaming and weakening for legacy algorithmic conversion</summary>

```text
(** * Renaming, and hence weakening, for the algorithmic conversion.

    Weakening is a corollary of renaming here, exactly as it is for typing on
    this branch (Typing/PCUICWeakeningTyp.v derives [weakening_typing] from
    [typing_rename_P] of Typing/PCUICRenameTyp.v).  Doing it that way is not
    only economical: the renaming statement is the one that survives the
    passage under a binder, which every rule of [cd_Prod], [cd_eta_fun],
    [cn_Case] and [cn_Fix] takes.

    ** Why renaming works where substitution does not

    Conversion/Legacy/PCUICAlgoConvSubst.v records that the algorithmic relation is
    NOT closed under substitution by any structural argument, because weak
    head normal forms are not: substituting a lambda for the head variable of
    a neutral application turns it into a beta redex.  A renaming cannot do
    that.  It sends a variable to a variable, so it preserves the head former
    of every term, and the only context sensitive parts of [whnf], [whne] and
    [whred1] are [whne_tRel] and [wh_rel], which look at the BODY stored at a
    variable.  Requiring the renaming to preserve that is enough, and it is
    what [ren_bodies_eq] below says.

    [urenaming] alone does not say it.  Its condition on bodies is one-sided:
    a defined variable must go to a defined variable, but an ASSUMPTION may
    legitimately go to a variable that has a body (the comment at
    Syntax/PCUICRenameDef.v says so in as many words: "renaming allows
    instantiating an assumption with a well-typed body").  Under such a
    renaming [whne_tRel] is destroyed and [wh_rel] is created, so the extra
    condition is genuinely needed.  It costs the client nothing: the
    weakening renaming, and the shift of any renaming under a context
    extension, both satisfy it.

    ** What is assumed

    NOTHING.  The one case that needs more than its rule's own premises is the
    [wh_iota_irrel] step of [whred1_rename], whose reduct is a projection list
    built by [make_projections]: the four SHAPE equations it needs do not
    follow from those premises, and the natural strengthening of the rule is
    refutable.  So [whred1_rename] carries a TYPING of its subject rather than
    the bare closedness: [PCUICAlgoConvRenameIota.typing_tCase_shape] reads
    all four equations off [type_Case], and
    [whred1_rename_iota_irrel_prem] closes the case outright.

    Everything here is therefore proved over [wf Σ], and in particular the four
    judgement induction uses no open statement of PCUICAlgoConv.v.  That
    matters for the intended client, symmetry (O5): (O5) is one of the
    ingredients of (O8), so a weakening lemma resting on (O8) would be
    circular there. *)
```

</details>

<details>
<summary>Original line 175: Transport irrelevant-case typing data and its deep comparison under renaming</summary>

```text
(* ========================================================================== *)
(** * What the [wh_iota_irrel] case asks for, on record                       *)
(* ========================================================================== *)

(** ASSUMED, as one named statement.  [wh_iota_irrel] was rebuilt on
    [PCUICNormal.irrelevant_case_data] and the deep normal form test, so
    pushing a renaming through it splits into two halves.

    The FIRST half is the reduct, the projection list [make_projections]
    builds.  It is PROVED, as
    [PCUICAlgoConvRenameIota.whred1_rename_iota_irrel_reduct], from the four
    lengths of [case_shape], which [typing_tCase_shape] reads off the
    subject's typing.  That is the part this development already had.

    The SECOND half comes from the deep guard, and is what the statement
    below stands for: the rule's other premises are FIELDS OF THE DATA,
    so they move by [typing_rename_P] one by one, and the guard is two
    [deep_type] derivations, which a renaming has to move as well.  The deep
    relation has no renaming theorem, and it would need one more thing
    besides: the comparator compares NORMAL FORMS, an independent syntax with
    its own de Bruijn indices, so a renaming moves those too and the boolean
    has to be shown stable under that move.  Both are statements about the
    deep layer rather than about weak-head reduction, which is why the whole
    transport travels as one hypothesis here rather than being decomposed
    further.

    Conversion/PCUICNormalCaseConsistency.v is where the deep-layer facts of
    this kind are collected as they get proved. *)
```

</details>

<details>
<summary>Original line 419: Carry a typing of the subject to recover closed branch contexts and the length equations needed by irrelevant iota</summary>

```text
(** ** The strategy

    A TYPING of the subject is carried, not merely its closedness.  Closedness
    is what most of the proof wants: [wh_iota] rebuilds the branch, and
    [rename_iota_red] only commutes when the branch context is closed with
    respect to the parameters, which is not decoration, since [rename_branch]
    leaves [bcontext] alone (it is a cache, reconstructible from the global
    environment) and a renaming that had to reach inside it would be wrong.
    That much comes from [subject_closed] and nothing else changes.

    What the typing buys is the [wh_iota_irrel] case.  The four numbers
    Conversion/Legacy/PCUICAlgoConvRenameIota.v's [case_shape] asks for are not
    pinned by the rule, and pinning them in the RULE would put the whole of
    [type_Case]'s side conditions on a reduction rule;
    [typing_tCase_shape] reads all four off [type_Case] instead.  With the
    deep guard the case also needs the data and the two normalization
    witnesses moved, which is [DeepCaseDataRename], a hypothesis.

    The typing is carried as [∑ T, Σ ;;; Γ |- t : T] through the induction,
    because the congruence rules step in a SUBTERM whose type is not the
    subject's; [typing_tApp_inv], [typing_tCase_scrut] and
    [typing_tProj_scrut] supply the subterm's typing at each of them. *)
```

</details>

## PCUICAlgoConvSound

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvSound.v)

<details>
<summary>Original line 1: Soundness of legacy algorithmic conversion, proved mutually for all four judgments</summary>

```text
(** The easy direction: algorithmic implies declarative.

    (O3) of PCUICAlgoConv.v is proved here over all four judgements at once,
    by [conv_mutrect], as [algo_impl_spec_all]; [algo_impl_spec] and
    [neutral_impl_spec] are its projections, and the four open statements
    [Whred1CumulSpecStatement], [AlgoImpliesSpecStatement],
    [NeutralImpliesSpecStatement] and [EtaRecordPairwiseStatement] are
    discharged verbatim at the end of the file.  There is no [Admitted] and no
    [admit] in this file: (O2) is proved outright, and what this branch cannot
    discharge is seven named HYPOTHESES, declared where they are used and
    therefore visible in the statement of everything downstream of them.

    Three of them belong to (O2), [whred1_cumulSpec]:

      - [IndParamsStatement] of PCUICValidityFull.v, for [wh_zeta];
      - [beta_obligation], for [wh_beta];
      - [iota_irrel_indices_independent], for [wh_iota_irrel].

    Three belong to (O10):

      - [ind_spine_inversion];
      - [record_eta_typing];
      - [record_eta_ctor_spine]: [cumul_Construct] compares no spine, so the
        rebuilt record constructor has to be reached by a chain of
        [cumul_App]s, and this is that chain.

    Each is documented where it is defined.  No appeal to subject reduction is
    made anywhere: the typing witnesses come out of [red_typed] itself.

    ------------------------------------------------------------------------
    The [is_closed_context] side condition
    ------------------------------------------------------------------------

    [cumul_Trans] is the only rule of [cumulSpec0] that asks for
    [is_closed_context Γ], and [cc_red] is the only case that uses
    [cumul_Trans].  Threading [is_closed_context Γ] through the motive of the
    mutual induction would oblige one to reestablish it in the extended
    contexts of [cd_Prod], [cd_eta_fun], [cn_Case], [cn_Fix] and [cn_CoFix],
    and is unnecessary: [cc_red] carries [typing Σ Γ A (tSort s)], and
    [typing_closed_context] (Typing/PCUICClosedTyp.v) turns any typing
    derivation into [is_closed_context] of its context.  So the motive is the
    bare conclusion, the extended contexts never come up, and the
    [is_closed_context Γ] hypothesis of [algo_impl_spec] is kept only so that
    its statement matches [AlgoImpliesSpecStatement]; it is not used.
    [red_typed_spec] does not carry the hypothesis at all, for the same
    reason: [red_typed] has a typing derivation at every term.

    ------------------------------------------------------------------------
    The congruence cases
    ------------------------------------------------------------------------

    All but [cd_eta_record], [cd_Ind] and [cd_Construct] are transcriptions:
    the [cumulSpec0] constructor of the same name applied to the induction
    hypotheses.

    These need nothing but the constructor: [cd_ne] (via [spec_conv_pb]),
    [cd_PI], [cd_eta_fun], [cd_Sort], [cd_Prod], [cn_Rel] (via [cumul_Refl]
    and [type_Rel]), [cn_Const], [cn_App] and [cn_Proj].

    These need the adapters at the top of this file: [cn_Case], [cn_Fix],
    [cn_CoFix]; [cd_Ind] and [cd_Construct] need [conv_spine_all_impl] of
    PCUICAlgoConv.v, which is the same adapter for the spine premise.  [Scheme Induction]
    hands the nested premises over in the unary parametricity shape
    ([All3_all], [All2_all], [Alli_all], [prod_all], [sigT_all]) rather than
    the [All3_dep] shape that [cumul_predicate_impl] and friends consume, and
    those [_impl] lemmas are useless here anyway: they want a UNIFORM
    implication [forall Δ t u A, cumul Δ t u A -> cumul' Δ t u A], whereas
    what the scheme provides is an induction hypothesis attached to each
    element.  [All3_all_impl], [All2_all_impl] and [Alli_all_impl] below are
    the shape that fits, and each of the five is then one application of an
    adapter plus a destructuring of the [prod_all] / [sigT_all] nesting.

    Three cases carry the mirror typing premises that symmetry needs and
    [cumulSpec0] does not have, and they discharge by simply not using them:
    [cd_Prod] drops [lift_typing typing Σ Γ (j_vass_s na' a' s1)], [cd_Ind]
    drops [typing Σ Γ (mkApps (tInd i u') args') (tSort s)], [cd_Construct]
    drops [typing Σ Γ (mkApps (tConstruct i k u') args') A].

    [cd_Ind] and [cd_Construct] are not transcriptions, because the
    specification's rules are BARE: they relate the heads at the declaration's
    own type and nothing else.  So the two cases apply the bare rule and then
    unfold the [conv_spine] premise into a chain of [cumul_App] steps, by
    [cumul_spine_App] below.  A one-to-one map would need both systems to
    carry the same unconstrained list of argument types; with the types
    computed from the head's telescope the map is an induction, and it goes
    through with no new hypothesis.

    [cd_eta_record] has no rule of the specification to transcribe at all; see
    (O10) below.  It is fully reduced to [record_eta_spine] and
    [record_eta_ctor_spine], hence to [ind_spine_inversion],
    [record_eta_typing] and that third statement.

    No rule of the algorithmic system is unsound. *)
```

</details>

<details>
<summary>Original line 126: The beta case must reconcile the lambda&#x27;s own domain and body type with the product type inferred by application</summary>

```text
(* ========================================================================== *)
(** * (O2): what is assumed, and why                                          *)
(*                                                                            *)
(*  Four facts about [Σ] are hypotheses of [whred1_cumulSpec] rather than      *)
(*  lemmas.  They are declared here so that each is visible in the statement   *)
(*  of every result that depends on (O2).                                      *)
(* ========================================================================== *)

(** The [wh_beta] case, and the ONLY part of (O2) that is not proved below.

    Under induction on the typing derivation the redex arrives as
    [type_App]'s conclusion: the function is literally [tLambda na A b], and
    its typing premise is at [tProd na' A' B'], where [na'], [A'], [B'] come
    from the application, not from the lambda.  [cumul_beta] concludes at
    [B {0 := a}] for a [B] typing the BODY under the lambda's OWN domain, so
    closing the case needs three things this branch does not have:

    - inversion of [Σ ;;; Γ |- tLambda na A b : T].  The chains of
      [type_Cumul] that inversion has to collapse do not compose in a TYPED
      [cumulSpec0]: an induction hypothesis [tProd na A B ≤s[Cumul] T0 :
      tSort s0] and a node [T0 ≤s[Cumul] T : tSort s] sit at two different
      sort indices, and [cumul_Trans] needs one;
    - injectivity of [tProd] for [cumulSpec0], to move [a] from the
      application's domain [A'] to the lambda's [A];
    - congruence of substitution, to move the conclusion from the body's type
      to [B' {0 := a}].

    So the whole case is parked, at exactly the shape the [type_App] case
    consumes.  It is a sub-statement of (O2) itself, hence neither false nor
    vacuous. *)
```

</details>

<details>
<summary>Original line 161: Relevant iota reads relevance from the declaration</summary>

```text
(** [wh_iota] is NOT a gap of (O2).  It does not carry the [is_relevant]
    certificate [cumul_iota_rel] asks for: it reads relevance off the
    DECLARATION, as [PCUICNormal.dn_iota] does, and the certificate is rebuilt
    where the rule is consumed, at [type_Case]'s OWN indices, by
    [PCUICNormalCaseRelevance.case_inductive_relevance].  Carrying it in the
    rule would pin it to the indices the RULE chose, and the statement below
    is what moving it to the ones the typing derivation chose would cost.  It
    is kept because [whred1_cumulSpec]'s clients name it; nothing uses it. *)
```

</details>

<details>
<summary>Original line 176: Transport irrelevance and the branch-type comparison between the inductive index spines supplied by a reduction …</summary>

```text
(** The same gap at [wh_iota_irrel], and the fourth of (O2).

    [wh_iota_irrel] is the strategy's restriction of
    [PCUICReduction.red_iota_irrel], added to [whred1] because a well typed
    match on a constructor spine of IRRELEVANT scrutinee type otherwise
    neither steps nor is a normal form; see the header of
    Conversion/Legacy/PCUICNormalLegacy.v.  Its premises are pinned to the shape the
    predicate determines, exactly as [wh_iota]'s are, so what is left over is
    again the INDEX ARGUMENTS: the rule carries its own list, [type_Case] has
    its own, and the two are index arguments of one inductive application,
    both being types of the same scrutinee.

    Where [wh_iota] has one premise to move, this rule has two, irrelevance
    and the branch-type conversion, so both are moved at once.  The sort of
    the moved conversion is existential because the two types the conversion
    relates are not the same at the two index lists.  Like
    [relevance_indices_independent] above this is injectivity of an applied
    inductive type restricted to what the two premises can see, not
    uniqueness of types in general. *)
```

</details>

<details>
<summary>Original line 262: Inductive-spine inversion supplies instance consistency and typed arguments for record-eta reconstruction</summary>

```text
(** The [wh_zeta] case needs no statement of its own: it is [validity_global]
    of PCUICValidity.v, applied to the body of the [tLetIn] in the extended
    context.  [type_LetIn] concludes at [tLetIn na b B A] and [cumul_zeta] at
    [A {0 := b}], and the only rule that moves between two type indices,
    [cumul_Cumul], wants the target typed at a sort. *)

(* ========================================================================== *)
(** * (O10): what is assumed                                                  *)
(*                                                                            *)
(*  The three hypotheses (O10) rests on: the two halves of                    *)
(*  [record_eta_spine], and the constructor's telescope read as a spine of    *)
(*  the specification's conversion.  The block comment on [record_eta_spine], *)
(*  further down, says why none of them is available on this branch.          *)
(* ========================================================================== *)

(** Inversion of a typing at an inductive application: the instance of a well
    typed [mkApps (tInd ind univ) args] is consistent, and each of its
    arguments is itself well typed.  This is [typing_spine], which lives in
    PCUICSpine.v and is not in the build. *)
```

</details>

<details>
<summary>Original line 304: Read the record constructor&#x27;s telescope as a declarative conversion spine, ending at the record type</summary>

```text
(** The record constructor's telescope, read as a spine of the SPECIFICATION's
    conversion.  This is what (O10) needs now that [cumul_Construct] is bare:
    the two rebuilt constructor applications are reached from the bare head by
    a chain of [cumul_App]s, and [conv_spine] is that chain.

    A [∑ typs, All3 ...] component would leave [typs] a free list of argument
    types tied to nothing; here the types are read off [type_of_constructor]
    one [tProd] at a time and the end type is forced to be the record type.

    Like [ind_spine_inversion] and [record_eta_typing] this is spine
    inversion, so PCUICSpine.v; on top of that each product of the telescope
    has to be sorted, which is validity along the spine.

    Refutation tried: the shape that is refutable is a variable universally
    quantified that occurs only in the conclusion.  There is none
    here.  [mdecl], [idecl], [cdecl], [pdecl], [univ] and [args] are all fixed
    by [declared_projection] and by the typing of [t]; [t] and [u] occur in
    their typings and in the [Alli]; and the spine's end type is not free
    either, being determined by the head's type and the argument list.  The
    [Alli] premise is what makes the projection half of the spine hold, so
    dropping it would make the statement false as soon as [t] and [u] are
    unrelated. *)
```

</details>

<details>
<summary>Original line 406: Induct on typing to align each reduction rule with its declarative counterpart</summary>

```text
(** (O2), with the environment universally quantified.  The induction is on
    the TYPING derivation, so [Σ] is an index of the eliminator and every
    hypothesis about it has to sit in the motive; the section version below
    is this lemma with the section's [Σ] plugged in.

    The shape of each case:

    - the redexes whose [cumulSpec0] counterpart concludes at a type supplied
      by a typing premise ([wh_rel], [wh_delta], [wh_iota], [wh_cofix_case],
      [wh_cofix_proj], [wh_proj], [wh_fix]) get that type from the ambient
      type index, which under induction on typing is exactly the type the
      typing rule concludes at;
    - the congruences ([wh_app], [wh_fix_arg], [wh_case], [wh_proj_c]) are the
      [cumulSpec0] congruence of the same shape, with the untouched components
      filled in by [cumul_Refl] and the touched one by the induction
      hypothesis;
    - [type_Cumul] is [cumul_Cumul] applied to the induction hypothesis, which
      is the re-indexing that inversion of typing at each redex could not
      perform and the reason the induction is on typing;
    - the terms that do not step ([tSort], [tProd], [tLambda], [tInd],
      [tConstruct], [tFix], [tCoFix]) are closed by [depelim] on the step. *)
```

</details>

<details>
<summary>Original line 615: Instantiate soundness for the weak-head strategy</summary>

```text
(** (O2).  PARKED, and it is why [red_typed_spec] is not closed under
    [Print Assumptions].

    ** Stated at [whred1], not at [red1]

    [red_typed] carries the DETERMINISTIC weak head step of
    Conversion/Legacy/PCUICNormalLegacy.v, not an arbitrary [red1], so this is the
    statement the two call sites need, and it is strictly easier.  Several
    rules of [red1] have no [whred1] counterpart and so raise no obligation:

    - [fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body] would
      need subject reduction, [fix_guard Σ Γ mfix'] and [wf_fixpoint Σ mfix']
      for a REDUCED mfixpoint.  [whred1] never reduces inside a fixpoint's
      definitions;
    - [array_red_val], [array_red_def], [array_red_type] would need a
      [cumul_Prim].  [whred1] has no rule for [tPrim] either;
    - [red_iota_irrel] is not a strategy step at all, and [wh_iota] mirrors
      [cumul_iota_rel]'s typing premise.

    The proof that works is induction on the TYPING derivation with the
    [whred1] step as a side hypothesis, not inversion of typing at each redex:
    the [type_Cumul] case is then [cumul_Cumul] applied to the induction
    hypothesis, which is exactly the re-indexing that inversion cannot
    perform (see below).  Rocq's generated eliminator for [typing] is usable,
    and it even threads induction hypotheses through the nested premises
    ([All_local_env_all], [sigT_all], [prod_all]), so the parameters of a
    case and the bodies of a fixpoint do get their hypotheses.

    With that structure the congruences ([wh_app], [wh_case], [wh_proj_c],
    [wh_fix_arg]) map onto the [cumulSpec0] congruence of the same shape with
    the untouched components filled in by [cumul_Refl], and so do [wh_rel],
    [wh_delta], [wh_cofix_case], [wh_cofix_proj], [wh_proj] and [wh_iota],
    whose [cumulSpec0] counterparts conclude at a type supplied by a typing
    premise, which under induction on typing is the ambient type index.

    ** The three cases that are assumed

    1. [wh_beta].  [cumul_beta] concludes at [B {0 := a}] where
       [Σ ;;; Γ ,, vass na A |- t : B], so the lambda's typing has to be
       inverted.  Inversion of [Σ ;;; Γ |- tLambda na M b : T] has to chain
       the [type_Cumul] steps, and those chains do not compose in a TYPED
       [cumulSpec0]: the induction hypothesis gives
       [tProd na M B ≤s[Cumul] T0 : tSort s0] and the [type_Cumul] node gives
       [T0 ≤s[Cumul] T : tSort s], at two different sorts, and [cumul_Trans]
       needs one type index.  Moving a conversion between types from
       [tSort s0] to [tSort s] would need [tSort s0 ≤s[Cumul] tSort s], which
       is false in general.  So an inversion lemma for [tLambda] is itself
       an open statement on this branch, and it is what [wh_beta] waits on.
       Parked as [beta_obligation], above.

    2. [wh_zeta].  [type_LetIn] concludes at [tLetIn na b B A] and
       [cumul_zeta] at [A {0 := b}].  Bridging them is [cumul_Cumul], which
       demands [typing Σ Γ (tLetIn na b B A) (tSort s)], that is, validity.
       Validity is only conditional on this branch ([validity_mod] takes
       [validity_global Σ]).  This is the same re-indexing that
       PCUICValidity.v records as the client of [validity_sort].  Taken as the
       hypothesis [validity_global Σ], which is what [validity_mod] wants.

    3. [wh_iota].  [cumul_iota_rel] asks for [is_relevant] of the type
       [type_Case] gives the scrutinee,
       [mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)], while the rule
       chooses its own index list.  The two are types of the SAME term, and
       the uniqueness-of-types argument cannot be moved onto the reduction
       rule the way [cumul_fix]'s was, because the type the relevance is asked
       of is the one [cumul_iota_rel] concludes at.  Parked as
       [relevance_indices_independent], above; [wh_iota_irrel] raises the same
       obligation twice over, as [iota_irrel_indices_independent].

    So what is assumed is inversion at [tLambda], validity, and relevance at a
    second type of the same term.

    In the shape below the hypothesis [Σ ;;; Γ |- t : A] is what the two call
    sites in [red_typed_spec] supply.  [red_typed] also has the target typed
    at [A], via [red_typed_source] of its tail, and that extra hypothesis
    unblocks none of the cases above. *)
(** Validity enters only through [wh_zeta], and it is a THEOREM
    ([PCUICValidityFull.validity_global_of]), so it is not assumed here. *)
```

</details>

<details>
<summary>Original line 751: Turn pairwise projection comparisons into conversion of reconstructed record values</summary>

```text
(* ========================================================================== *)
(** * (O10): pairwise record eta implies the declarative [cumul_η_record]      *)
(*                                                                            *)
(*  [cd_eta_record] compares the projections of [t] and [u] pairwise;          *)
(*  [cumul_η_record] rebuilds both sides as the record constructor applied to  *)
(*  its parameters followed by all its projections, and compares THOSE.  The   *)
(*  bridge is [cumul_Construct] on the rebuilt spine, and it goes through      *)
(*  cleanly: the projection half of the spine is exactly the [Alli] premise    *)
(*  of [cd_eta_record], transposed by [Alli_mapi_rec_All3], and the universe   *)
(*  side condition [cmp_universe_instance (compare_universe Σ Conv) univ univ] *)
(*  is reflexivity.                                                            *)
(*                                                                            *)
(*  What does NOT come for free is the PARAMETER half.  [cumul_Construct]      *)
(*  compares the whole spine, parameters included, so it needs                 *)
(*  [args_i ≤s[Conv] args_i] for each parameter, hence a typing derivation     *)
(*  for each parameter (via [cumul_Refl]); it needs                            *)
(*  [consistent_instance_ext Σ mdecl.(ind_universes) univ], which no premise   *)
(*  of [cd_eta_record] supplies; and it needs the rebuilt constructor          *)
(*  application to be typed at the record type, which is record eta as a       *)
(*  TYPING fact.  All three are read off the type [mkApps (tInd ind univ)      *)
(*  args] of [t], and reading them off is inversion of a typing at an          *)
(*  inductive application, that is [typing_spine] and the [on_projections]     *)
(*  invariant of a record declaration.  PCUICSpine.v, PCUICArities.v and       *)
(*  PCUICInductives.v are not in pcuic/_RocqProject.in on this branch, and     *)
(*  PCUICInversion.v is present in the tree but not built (it requires         *)
(*  PCUICCumulativity, PCUICConfluence, PCUICConversion and                    *)
(*  PCUICWellScopedCumulativity, none of which survive the removal of the      *)
(*  untyped conversion).  Even getting as far as                               *)
(*  [Σ ;;; Γ |- mkApps (tInd ind univ) args : tSort s] needs validity, which   *)
(*  is conditional here.                                                       *)
(*                                                                            *)
(*  So the three of them are collected into [record_eta_spine], which is       *)
(*  [Qed] under the two hypotheses declared just below,                        *)
(*  [ind_spine_inversion] (spine inversion, which gives the first two) and     *)
(*  [record_eta_typing] (record eta for typing, which gives the third).        *)
(*  (O10) itself, [cumul_eta_record_pairwise], is proved from it and is        *)
(*  [Qed].  Statement (O10) as written in PCUICAlgoConv.v additionally         *)
(*  assumes [wf_local Σ Γ], which is not needed: it follows from the typing    *)
(*  of [t].                                                                    *)
(* ========================================================================== *)

(** The one thing (O10) is missing, now reduced to the two hypotheses above.  *)
(*  True for a well formed record declaration: the parameters of a well typed *)
(*  inductive application are well typed and its instance is consistent       *)
(*  (spine inversion), and the constructor applied to the parameters and to   *)
(*  all the projections of [t] is again at the record type (record eta for    *)
(*  typing, which is where [#|args| = ind_npars mdecl] and [on_projections]   *)
(*  are used).                                                                 *)
```

</details>

<details>
<summary>Original line 1045: Expose the proved results at the named interfaces from [PCUICAlgoConv], with dependencies quantified over enviro…</summary>

```text
(* ========================================================================== *)
(** * The open statements of PCUICAlgoConv.v, in their own words              *)
(*                                                                            *)
(*  Restated here by name, so that the shapes proved above and the shapes      *)
(*  stated in [OpenStatements] cannot drift apart.                             *)
(* ========================================================================== *)

(** (O2), verbatim.  PROVED, modulo the four hypotheses [whred1_cumulSpec] is
    parked on.  The statement quantifies over [Σ], so each of them has to be
    assumed for every environment. *)
```

</details>

<details>
<summary>Original line 1065: Checking soundness uses neutral type uniqueness to relate the inferred type of [cd_ne] to its expected type.</summary>

```text
(** (O3), verbatim, at the checking layer.  PROVED, modulo (O14): the
    [ne-ins] shape of [cd_ne] relates the inferred type of the comparison to
    the type of the conclusion by nothing, so bridging them is principality. *)
```

</details>

<details>
<summary>Original line 1081: Neutral soundness, projected from the mutual induction.</summary>

```text
(** (O3), verbatim, at the neutral layer.  PROVED, as a projection of the
    same induction. *)
```

</details>

## PCUICSoundnessOf

[Current source](pcuic/theories/Conversion/Legacy/PCUICSoundnessOf.v)

<details>
<summary>Original line 2: Instantiate legacy soundness once at a fixed environment for the checking and weak-head layers</summary>

```text
(** * (O3) at the two checking layers, at a fixed environment.

    [AlgoImpliesSpecCheckStatement] and [AlgoImpliesSpecWhnfStatement] of
    Conversion/Legacy/PCUICOpenStatements.v are the first and the second projection
    of [algo_impl_spec_all] of Conversion/Legacy/PCUICAlgoConvSound.v.  This file is
    where that application is written down, once, so that no file has to
    assume either statement.

    ** Why this is not done in Conversion/Legacy/PCUICConvAssembly.v

    That file already proves both, as [assembled_O3A] and [assembled_O3D].
    It cannot serve them, though: it requires Conversion/Legacy/PCUICAlgoConvType.v,
    which requires Conversion/Legacy/PCUICAlgoConvSubst.v, and those two are
    themselves consumers of the statements.  So the discharge has to sit
    BEFORE Conversion/Legacy/PCUICAlgoConvSubst.v, and no other file both sits there
    and requires all four of PCUICValidityFull.v, PCUICIndSpine.v,
    PCUICRecordEta.v and Conversion/Legacy/PCUICAlgoConvSound.v.  Hence a file of its
    own, with nothing in it but the application.

    The placement is checked against [rocq dep], not against the order of
    pcuic/_RocqProject.in, which is grouped by topic and is not topological:
    none of those four depends on any of the seven consumers, and this file
    depends on no consumer either.

    ** What it costs

    Eight hypotheses, and each of them is already assumed somewhere else on
    this branch; the trade is therefore two named statements out of the open
    set and nothing new into it.  They are taken as eight separate [Context]s
    rather than as one record, so that the surface of the two theorems stays
    readable at the point of use:

      - [telescope_chain_app] (PCUICIndSpine.v), which is also what
        [ind_spine_inversion] and [record_eta_typing] are reconstructed from
        below, so neither of those is assumed here;
      - [beta_obligation], [relevance_indices_independent] and
        [iota_irrel_indices_independent] (Conversion/Legacy/PCUICAlgoConvSound.v),
        which are (O2)'s three gaps other than validity;
      - [ctor_param_telescope] and [record_proj_telescope] (PCUICRecordEta.v),
        (O10)'s two telescope facts;
      - [record_eta_ctor_spine] (Conversion/Legacy/PCUICAlgoConvSound.v), (O10)'s
        third half;
      - [ConvTypeIndependenceStatement], (O14) of Conversion/Legacy/PCUICAlgoConv.v,
        in the consequence form [cd_ne] consumes.

    This is exactly the list Conversion/Legacy/PCUICConvAssembly.v feeds to
    [assembled_O3A], with [vgp] the environment-quantified telescope fact
    and with (O14) taken directly instead of being rebuilt from a uniform
    [cumul_typing_gaps] and [NeTypeEqStatement].  Taking it directly is what
    keeps the count at eight: every consumer already carries a
    [cumul_typing_gaps] at ITS OWN environment, and a second, uniform one
    would be a new hypothesis rather than a shared one. *)
```

</details>

## PCUICConvAssembly

[Current source](pcuic/theories/Conversion/Legacy/PCUICConvAssembly.v)

<details>
<summary>Original line 2: Assemble legacy reduction soundness, conversion soundness, subject reduction, record eta, and type conversion fr…</summary>

```text
(** * Assembling the conversion development: what is actually still assumed.

    Several of the files that DISCHARGE an obligation have to import the file
    that STATES it, in order to take the statement verbatim.  So the discharges
    cannot be wired inside the client, and this file is where they meet, the
    way PCUICValidityFull.v is for validity.

    The point of the file is that its theorems' hypotheses are, by
    construction, exactly what the development still assumes.  Anything not
    listed here is proved.

    Five obligations of Conversion/Legacy/PCUICAlgoConv.v are assembled below, in
    dependency order: (O10), (O2), (O3), (O1) at the strategy, and (O4).  The
    reader who wants only the bottom line should skip to the block comment at
    the end of the file, which lists, per statement, the named hypotheses it
    rests on. *)
```

</details>

<details>
<summary>Original line 39: Assemble the section&#x27;s explicit dependencies</summary>

```text
(* ========================================================================== *)
(** * What is still open                                                      *)
(*                                                                            *)
(*  Every hypothesis of this section is a named statement proved nowhere on    *)
(*  this branch.  Nothing else is assumed: each theorem below is built from    *)
(*  these and from results that end in [Qed].                                  *)
(* ========================================================================== *)

(** [ValidityProjStatement], the sort of a PROJECTION's instantiated type from
    the scrutinee's typing, is NOT assumed here: validity is a theorem, and so
    is the projection case, [PCUICRecordEta.validity_proj_of_telescopes],
    which runs on the two telescope facts [hCtorParams] and [hRecordProj]
    below and on nothing else. *)

(** (O2)'s one gap other than validity, [beta_obligation] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  It is documented where it is defined.
    [wh_iota] needs no second one: that rule reads relevance off the
    declaration. *)
```

</details>

<details>
<summary>Original line 104: Additional type-conversion dependencies: constructor and cofixpoint reindexing, sort relevance, rigid-head exclu…</summary>

```text
(** (O4)'s side conditions other than (O3) and the retyping bundle.

    - [no_sort_at_sProp] (Conversion/PCUICSortRelevance.v): a sort is never
      typed at [sProp];
    - [arity_reach_not_sort] (PCUICRecordEta.v, section 4): the one residue
      that "a constructor spine is not a type" reduces to.  (O4)'s [hConstr]
      is obtained from it by [no_constructor_at_sort_from_reach], so [hConstr]
      is not assumed;
    - [hRelUniq]: the relevance of the sort a type is typed at does not depend
      on which sorting derivation is used;
    - [hProjIndices]: the [cd_eta_record] residue of (O4), a comparison of the
      two TYPE INDICES, for the two parameter spines and the two universe
      instances that [cd_Ind] relates.  The looser shape that compares the two
      full PROJECTION TYPES, with the two parameter spines unrelated, is
      REFUTABLE: by [proj_types_refutes] of Conversion/Legacy/PCUICSubstAudit.v it
      makes every comparison of two projections of the same name vacuous.
      This statement avoids it because the spines it relates are tied to each
      other by [cd_Ind]. *)
```

</details>

<details>
<summary>Original line 320: Section dependencies appear as theorem arguments, so [Print Assumptions] alone does not list them</summary>

```text
(* ========================================================================== *)
(** * The true surface                                                        *)
(*                                                                            *)
(*  Named hypotheses per assembled statement.  Validity costs NOTHING here     *)
(*  any more: all three of its own cases are theorems, the case predicate's    *)
(*  spine by [case_predicate_spine_subst], the projection's stored type by     *)
(*  [projection_type_valid], and the projection's INSTANTIATED type by         *)
(*  [PCUICRecordEta.validity_proj_of_telescopes], which runs on [hCtorParams]  *)
(*  and [hRecordProj] below.                                                   *)
(*                                                                            *)
(*  assembled_eta_record_pairwise   (O10, EtaRecordPairwiseStatement)          *)
(*      hCtorParams, hRecordProj, hCtorSpine                                   *)
(*                                                                            *)
(*  assembled_whred1_cumulSpec      (O2, Whred1CumulSpecStatement)             *)
(*      hbeta, hiotaidx                                               *)
(*                                                                            *)
(*  assembled_algo_impl_spec        (O3, AlgoImpliesSpecStatement)             *)
(*  assembled_neutral_impl_spec     (O3, NeutralImpliesSpecStatement)          *)
(*      hbeta, hiotaidx, hCtorParams, hRecordProj,                    *)
(*      hCtorSpine, gaps, hNeTypeEq                                            *)
(*                                                                            *)
(*  assembled_whred1_sr             (O1 at whred1)                             *)
(*      hbeta, hiotaidx, gaps                                         *)
(*                                                                            *)
(*  assembled_algo_type_conversion  (O4, AlgoTypeConversionStatement)          *)
(*      hbeta, hiotaidx, hCtorParams, hRecordProj,                    *)
(*      hCtorSpine, gaps, hNeTypeEq, hRelExcl, hNoSortSProp,                   *)
(*      hArityReach, hRelUniq, hCoFixReindex, hConstructReindex,               *)
(*      hProjIndices                                                           *)
(*                                                                            *)
(*  [cd_CoFix] costs exactly ONE hypothesis here, [hCoFixReindex]; the         *)
(*  other side condition it creates, that a bare cofixpoint is not a type,     *)
(*  is assembled from [hArityReach], which the constructor case needs          *)
(*  anyway.                                                                    *)
(*                                                                            *)
(*  Nothing here is about the                                                  *)
(*  algorithmic judgement itself except [hNeTypeEq] and [hProjIndices];        *)
(*  the rest is validity, retyping, inductive declarations and relevance.      *)
(*                                                                            *)
(*  [Print Assumptions] on each of the theorems above reports exactly          *)
(*  [PCUICCumulativitySpec.guard_checking],                                    *)
(*  [PCUICGuardCondition.guard_checking_correct] and Rocq's primitive          *)
(*  int/float/string axioms, and nothing else.  The hypotheses listed above    *)
(*  do not appear there, and that is the point: section discharge turns each   *)
(*  of them into an ARGUMENT of the theorem, so it is visible in the type      *)
(*  rather than hidden in the axiom table.                                     *)
(* ========================================================================== *)
```

</details>

## PCUICAlgoConvSymFix

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvSymFix.v)

<details>
<summary>Original line 2: Fixpoint symmetry from per-declaration induction hypotheses</summary>

```text
(** * The [cn_Fix] and [cn_CoFix] cases of (O5), symmetry of the algorithmic
      conversion.

    The two cases are closed INSIDE the mutual induction of
    Conversion/Legacy/PCUICAlgoConvSym.v, by [cn_Fix_sym] and [cn_CoFix_sym] below,
    so neither rule is parked as a hypothesis there.

    ** What the swap costs

    [cn_Fix] infers [decl.(dtype)] for the [decl] found at [idx] in [mfix].
    [All2_nth_error_Some] on the rule's [cumul_mfixpoint] premise produces the
    declaration [d'] at [idx] in [mfix'], and the FIRST component of that
    element is already the residual comparison
    [Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] d'.(dtype) : tSort s].  So the residual
    is free; the work is rebuilding [cumul_mfixpoint] the other way round.

    Every other premise of [cn_Fix] is carried twice by the rule, once at
    [mfix] and once at [mfix'], so the swapped rule finds them all.  The
    [cumul_mfixpoint] premise is the only one that has to be transported, and
    of its four components the [rarg] equation and the binder annotation are
    symmetric outright.  What remains is:

    - the [dtype] comparisons, which need SYMMETRY of the checking layer;
    - the [dbody] comparisons, which need symmetry AND two transports:
      [cumul_mfixpoint] states them in [Γ ,,, fix_context mfix] at the type
      [lift0 #|fix_context mfix| d.(dtype)], and the swapped rule wants them
      in [Γ ,,, fix_context mfix'] at [lift0 #|fix_context mfix'| d'.(dtype)].

    The two transports are what this file actually proves.  The context move
    is (O12), [conv_ctx_change] of Conversion/Legacy/PCUICAlgoConvCtx.v, fed with the
    [cumul_ctx] between the two fixpoint contexts built here in
    [cumul_ctx_fix_context].  The type move is (O4) applied to the WEAKENED
    [dtype] comparison, [weakening_conv_check_0] of
    Conversion/Legacy/PCUICAlgoConvRename.v.  Both fixpoint contexts consist only of
    [vass], so the [ctx_bodies_eq] that (O12) also wants is immediate.

    ** Why neither case is parked as a hypothesis

    Symmetry of the sub-comparisons is exactly the INDUCTION HYPOTHESIS of the
    mutual induction of PCUICAlgoConvSym.v.  A hypothesis stated on the BARE
    derivation throws that induction hypothesis away, so proving it standalone
    could only get it back by assuming symmetry, which is the conclusion of
    the file that would consume it.  The bare-derivation forms [hFixSym] and
    [hCoFixSym] therefore live in PCUICAlgoConvSym.v, after symmetry is
    proved, and nothing consumes them.

    Everything here is free of any symmetry assumption.  [fix_swap_data] names
    what the swap consumes, and [cumul_mfixpoint_swap], [cn_Fix_sym] and
    [cn_CoFix_sym] take it as DATA.  [cn_Fix_sym] and [cn_CoFix_sym] take the
    premises of their rule one by one and conclude the motive, so they are
    exactly the two cases of the induction, callable from inside it with
    [IHcm] supplying the backward halves of [fix_swap_data], the way
    Conversion/Legacy/PCUICAlgoConvCtx.v reads its own. *)
```

</details>

<details>
<summary>Original line 211: Type-conversion and deep-test dependencies used when moving comparisons between fixpoint contexts.</summary>

```text
(** (O4) is PROVED, as [conv_type_conv] of Conversion/Legacy/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** A term is not both relevant and irrelevant;
    [relevance_exclusive] of Conversion/Legacy/PCUICNormalLegacy.v. *)

(** What separates [wh_iota_irrel] from [whne_tCase_irrel], and what moves
    their guard along a context change. *)
```

</details>

<details>
<summary>Original line 235: [arity_reach_not_sort] excludes both constructor spines and bare cofixpoints from sort types.</summary>

```text
(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4. *)
```

</details>

<details>
<summary>Original line 240: Exclude constructor spines from sort types.</summary>

```text
(** [NoCtorAtSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 244: Exclude bare cofixpoints from sort types.</summary>

```text
(** [CoFixTyStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 248: Dependencies for checking-layer soundness, used to turn algorithmic type comparisons into declarative context co…</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  (O10)'s [ind_spine_inversion] and [record_eta_typing] are
    reconstructed from it, so neither of those is assumed, and the sort of a
    PROJECTION's instantiated type is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 290: Instantiate checking-layer soundness.</summary>

```text
(** [AlgoImpliesSpecCheckStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 295: Instantiate weak-head comparison soundness.</summary>

```text
(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 309: Instantiate type-conversion admissibility at the current environment.</summary>

```text
(** [AlgoTypeConversionAtStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed: it is [conv_type_conv] of
    Conversion/Legacy/PCUICAlgoConvType.v at this [Σ]. *)
```

</details>

## PCUICWhnfProgress

[Current source](pcuic/theories/Conversion/Legacy/PCUICWhnfProgress.v)

<details>
<summary>Original line 2: Termination and typed progress for the legacy weak-head strategy</summary>

```text
(** * Termination and progress for the weak head strategy.

    Conversion/Legacy/PCUICNormalLegacy.v gives the deterministic weak head reduction
    [whred1] and shows that a term has at most ONE weak head normal form.  This
    file is the other half of what a reduction machine needs: that the strategy
    TERMINATES, and that it stops only where it should.

    ** Termination

    [whred1_wf]: on a well typed term the strategy is well founded.  It is the
    normalization assumption of [PCUICSN.v] transported along
    [whred1_red1], since every strategy step is a reduction step.  No typing
    beyond [welltyped] is used.

    ** Progress, and what typing has to contribute

    [whnf_or_step]: every term is a weak head normal form, or steps, or is
    BLOCKED in one of four ways, all of them an eliminator applied to a value
    it cannot consume.  The theorem is proved with no typing at all, so it says
    exactly what typing still has to rule out, namely the four leaves of
    [whblocked]:

    - [whb_app], a [tSort], [tProd] or [tPrim] in function position.  Ill
      typed, and classification rules it out.
    - [whb_case] and [whb_proj], an eliminee that is a weak head normal form
      but not neutral.  This splits in two.  When the eliminee is a [tLambda],
      a sort, a product, an inductive or a primitive it is ill typed, and
      classification rules it out.  When it is a CONSTRUCTOR application the
      term really is a redex, and what is missing is not classification but the
      side conditions of [wh_iota] and [wh_proj]: a typing derivation and, for
      [wh_iota], relevance of the scrutinee's type.
    - [whb_fix], the same at the recursive argument of a fixpoint waiting for
      it.

    So the residue is one canonicity statement plus the relevance premises of
    [wh_iota] and of [cumul_fix], each of which asks relevance of the type of
    the term being matched on. *)
```

</details>

<details>
<summary>Original line 411: Normalize while carrying a typing witness at every step</summary>

```text
(* ========================================================================== *)
(** * The machine terminates                                                  *)
(*                                                                            *)
(*  Termination and progress together: iterating the strategy from a well      *)
(*  typed term reaches, in finitely many steps, a term that is a weak head     *)
(*  normal form or is blocked.  With [whnf_unique] that endpoint is the        *)
(*  unique weak head normal form whenever it is one.                           *)
(* ========================================================================== *)

(** There is no untyped normalizer: such a recursion runs on the accessibility
    witness alone, and progress wants a typing derivation at every term it
    passes through.  What the algorithmic conversion consumes is the TYPED
    sequence below, which threads the derivation by subject reduction. *)

(* ========================================================================== *)
(** * Normalizing while carrying the typing derivation                        *)
(*                                                                            *)
(*  [whred_whnf_or_blocked] above produces a bare [whred] sequence, which is   *)
(*  all progress and termination can give on their own.  What the algorithmic  *)
(*  conversion consumes is a [red_typed] sequence, since [cc_red] and          *)
(*  [cnw_red] want a typing derivation at every term they pass through.  The   *)
(*  only thing needed to upgrade one to the other is subject reduction for a   *)
(*  SINGLE strategy step, which is (O1) restricted to [whred1].               *)
(*                                                                            *)
(*  This is what symmetry at the neutral layers (O5) needs, and what           *)
(*  completeness (O8) needs to build a [cc_red] at all: both have to exhibit   *)
(*  the weak head normal form of a type that is only known to be well typed.   *)
(* ========================================================================== *)
```

</details>

## PCUICWhredSR

[Current source](pcuic/theories/Conversion/Legacy/PCUICWhredSR.v)

<details>
<summary>Original line 2: Subject reduction for the legacy weak-head strategy</summary>

```text
(** * (O1) for the deterministic weak head reduction.

    [Conversion/Legacy/PCUICWhnfProgress.v] states

      [whred1_subject_reduction :=
         forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
                         Σ ;;; Γ |- v : A]

    and assumes it in [red_typed_to_whnf], hence in symmetry (O5) of
    Conversion/Legacy/PCUICAlgoConvSym.v.  This file proves it.

    ** What is proved, and what is left

    [whred1_sr] is (O1) at [whred1], under one hypothesis: a record
    [whred_sr_gaps] with twelve fields, one per fact the proof cannot
    discharge.  Every field is a statement that already exists on this branch,
    and [whred_sr_gaps_of_gaps] builds the record from four bundles that are
    assumed elsewhere already: [PCUICCumulTyping.cumul_typing_gaps] (nine
    fields verbatim), [beta_obligation], [relevance_indices_independent] and
    [iota_irrel_indices_independent] of Conversion/Legacy/PCUICAlgoConvSound.v.  So
    (O1) at [whred1] is not new debt; [whred1_sr_from_named_debt] states
    that.

    There is also a one-line derivation of the same corollary that does not go
    through the proof below at all: (O2) turns the step into a typed
    conversion at the SAME type index, and
    [PCUICCumulTyping.cumulSpec0_typing] types the right-hand side of a typed
    conversion.  The direct proof below is kept because it says, rule by rule,
    exactly which facts subject reduction for the strategy needs.

    ** The shape of the direct proof

    Induction on the TYPING derivation with the [whred1] step as a side
    hypothesis, not inversion of typing at each redex: the
    [type_Cumul] case is then [type_Cumul] applied to the induction
    hypothesis, which is the re-indexing that inversion of typing at a redex
    cannot perform.  This is the structure the note on [whred1_cumulSpec] in
    Conversion/Legacy/PCUICAlgoConvSound.v records as the one that works for the
    conversion analogue.

    What each group of cases costs:

    - [wh_rel] is [All_local_env_nth_error_weaken] of
      Typing/PCUICWeakeningTyp.v, [wh_zeta] is [substitution_let] plus
      validity, and the terms that do not step ([tSort], [tProd], [tLambda],
      [tInd], [tConstruct], [tFix], [tCoFix]) are closed by [depelim] on the
      step.  Nothing else is needed for those.
    - [wh_delta] is [declared_constant_body_typing] of PCUICCumulTyping.v,
      which is where the [wf Σ] hypothesis is spent.
    - [wh_iota] and [wh_proj] are the fields [wsr_iota] and [wsr_proj], which
      are the statements [PCUICIotaTyping.iota_rhs_typing] and
      [PCUICIotaTyping.proj_rhs_typing] prove, modulo the constructor spine.
      Under induction on typing the scrutinee's typing is [type_Case]'s own,
      so [wh_iota]'s own typing and relevance premises are not used at all.
      the record construction below builds those two
      fields from the spine facts alone, which is as far down as this branch
      takes them.
    - the three congruences that change the type index ([wh_fix_arg],
      [wh_case], [wh_proj_c]) need the step to be a CONVERSION (that is (O2),
      the field [wsr_step_conv]) and then a congruence for the type index in
      the shape the typing rule dictates.  [wh_app] is the one congruence
      whose type index does not move, and it costs nothing.
    - [wh_beta], [wh_fix], [wh_cofix_case] and [wh_cofix_proj] are the
      retyping facts about redexes that this branch does not have; they are
      the fields of the same name.
    - [wh_iota_irrel] is [wsr_iota_irrel], which is
      [PCUICCumulTyping.gaps_iota_irrel_rhs] verbatim, plus
      [wsr_iota_irrel_indices], which moves the rule's own irrelevance and
      branch-type premises onto [type_Case]'s index list.  The second is the
      [wh_iota_irrel] analogue of what [relevance_indices_independent] does
      for [wh_iota], and it is the same statement (O2) assumes. *)
```

</details>

<details>
<summary>Original line 111: Validity supplies zeta&#x27;s sorting directly</summary>

```text
(* There is no validity field.  Validity is a theorem
     ([PCUICValidityFull.validity_full]), so the [wh_zeta] case applies it
     rather than reading it off this record.  Note that [checkclosure] could
     not have seen such a field: it reads assumptions per statement and does
     not look inside a record. *)

  (** (O2) at [whred1]: a strategy step is a typed conversion at the same type
      index.  It is [PCUICAlgoConvSound.whred1_cumulSpec], and it is what the
      three congruences that move the type index need in order to move it.
      Note that it is NOT enough on its own: it gives a conversion of the
      SUBTERM, and the type index is a function of that subterm. *)
```

</details>

<details>
<summary>Original line 144: Typing of the reduct of an irrelevant singleton match.</summary>

```text
(** [wh_iota_irrel].  (G2a').  The rule was added to [whred1] because a
      well typed match on a constructor spine of IRRELEVANT scrutinee type
      otherwise neither steps nor is a normal form; see the header of
      Conversion/Legacy/PCUICNormalLegacy.v. *)
```

</details>

## PCUICAlgoConvSym

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvSym.v)

<details>
<summary>Original line 2: Symmetry at [Conv]</summary>

```text
(** * (O5) Symmetry of the algorithmic conversion at [Conv].

    Two statements, [ConvCheckSymStatement] and [ConvNeSymStatement] of
    PCUICAlgoConv.v, and they differ in shape: at the two CHECKING layers the
    type is given, so symmetry holds at the same type; at the two NEUTRAL
    layers the type is INFERRED and mentions the left-hand side, so swapping
    the sides substitutes the right one into it and the statement can only be
    existential.

    ** Why the residual comparison is algorithmic

    logrel-mltt's [sym~↑] (Definition/Conversion/Symmetry.agda) returns the
    DECLARATIVE [Γ ⊢ A ≡ B] between the two inferred types, and pays for that
    in [app-cong]: the head's symmetric comparison then infers a type only
    declaratively equal to [Π F ▹ G], so recovering a product out of it needs
    [Π≡A] of Definition/Typed/Consequences/Equality.agda and then
    [injectivity].  Symmetry.agda imports both.

    Here the residual is the ALGORITHMIC comparison, so [cn_App] cases on
    [tProd na A B ≤A[Conv] C : tSort s] with [conv_check_tProd_inv], which
    hands over the shape of [C] and the comparisons of its domain and codomain
    in one step.  This is the same move that made (O4) free of Pi injectivity.
    Its price is weak head normalisation of the type of a variable, paid by
    [red_typed_to_whnf] of Conversion/Legacy/PCUICWhnfProgress.v. *)
```

</details>

<details>
<summary>Original line 108: Validity sorts a variable&#x27;s inferred type</summary>

```text
(** Validity, in the form [cn_Rel] needs: the inferred type of a variable is
    itself a type, so the checking layer can be reflexive at it.  Validity
    itself is [PCUICValidityFull.validity_full]; what this section wants
    beyond it is the PARAMETER SUBSLET of an inductive application, at
    [cd_eta_record], which is [IndParamsStatement].  The projection sort the
    soundness reconstructions need does NOT come from it: that is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    this file takes below and from validity.  So [hIndParams] serves
    [cd_eta_record] alone. *)
```

</details>

<details>
<summary>Original line 123: Dependencies for algorithmic type conversion, including uniqueness of sort relevance across typing derivations.</summary>

```text
(** (O4) is PROVED, as [conv_type_conv] of Conversion/Legacy/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
```

</details>

<details>
<summary>Original line 132: [arity_reach_not_sort] excludes both constructor spines and bare cofixpoints from sort types.</summary>

```text
(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4. *)
```

</details>

<details>
<summary>Original line 137: Exclude constructor spines from sort types.</summary>

```text
(** [NoCtorAtSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 141: Exclude bare cofixpoints from sort types.</summary>

```text
(** [CoFixTyStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 145: Record-eta dependencies used to instantiate checking-layer soundness.</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 166: Instantiate checking-layer soundness.</summary>

```text
(** [AlgoImpliesSpecCheckStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 171: Instantiate weak-head comparison soundness.</summary>

```text
(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 185: Instantiate type-conversion admissibility at the current environment.</summary>

```text
(** [AlgoTypeConversionAtStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed: it is [conv_type_conv] of
    Conversion/Legacy/PCUICAlgoConvType.v at this [Σ]. *)
```

</details>

<details>
<summary>Original line 205: Application symmetry changes the substituted codomain</summary>

```text
(** The residual comparison at [cn_App], which infers [B {0 := a}] while its
    swap infers [B' {0 := a'}].

    This is NOT an open statement: [app_ty_derivable] of
    Conversion/Legacy/PCUICSubstAudit.v PROVES it, from the validity residue, (O3),
    [hO8Ty] and [no_sort_at_sProp].  It is the one of
    the four substitution residues that KEEPS the relation between the two
    substituted terms, its product premise carrying the codomain comparison,
    which is exactly why it goes through. *)
```

</details>

<details>
<summary>Original line 219: Record-eta symmetry changes projection type indices from the left subject to the right one</summary>

```text
(** The residual at [cd_eta_record]: its projection comparisons are indexed by
    a type mentioning the LEFT term, so the swap has to move each of them from
    [subst0 (t :: ...)] to [subst0 (u :: ...)].

    The shape that asks for those comparisons directly, [hEtaRecordSym], is
    not refuted but is not usable either: its two type indices differ by the
    head of a substitution, [t] against [u], and nothing in its premises
    relates the two, so the missing link would have to be smuggled in
    semantically rather than carried.  [eta_record_sym_usable] of
    Conversion/Legacy/PCUICSubstAudit.v is the form that carries it, as a comparison
    of [t] with [u] at the record type, and it is PROVED, from (O3), [hO8Ty]
    and (O4).  So nothing is parked at this rule.

    Both of its premises are free at the call site:

    - the comparison of [t] with [u] is [cd_eta_record] itself, rebuilt from
      the case's own hypotheses and lifted to the checking layer by
      [eta_record_conv_check], the record type being a type by validity;
    - the typing of the projection type under the record binder is
      [proj_type_under_record_binder] of PCUICValidityProj.v, which is
      [validity_Proj] stopped one substitution short and rests on the two
      validity, which is a theorem. *)
```

</details>

## PCUICWhnfTypeShape

[Current source](pcuic/theories/Conversion/Legacy/PCUICWhnfTypeShape.v)

<details>
<summary>Original line 2: Classify weak-head normal types as sorts, products, applied inductives, or neutrals</summary>

```text
(** * The four shapes of a weak head normal TYPE

    [WhnfTypeShapeStatement] of Conversion/Legacy/PCUICAlgoConvComplete.v: a weak head
    normal form that is typed at a sort is a sort, a product, an applied
    inductive, or a neutral.  It is one of the two inputs to
    [neutral_at_any_type], through which six cases of (O8) pass, and it says
    nothing about conversion: it is inversion of typing at a sort.

    [whnf] has eight rules.  Four of them give the four shapes the conclusion
    offers, so the whole content is that the other four are not types:

    - [whnf_tLambda], a lambda,
    - [whnf_tConstruct], a constructor spine,
    - [whnf_tCoFix], a cofixpoint spine,
    - [whnf_tPrim], a primitive.

    The constructor spine is already done: [no_ctor_spine_type_at_sort] of
    Conversion/PCUICTypeShape.v is exactly it, and that file reduces it to two
    statements about inductive arities.  The PRIMITIVE is proved outright
    below, and for a reason particular to this branch: [type_Prim] is
    commented out in PCUICTyping.v, so a primitive has no typing rule at all
    and therefore no type at all.  The remaining two are parked here, each
    stated at the term whose typing is to be refuted, so that the subject is
    quantified in the PREMISE and not in the conclusion alone.

    All three are true for the same reason and none of them is about
    conversion.  A lambda's type is a product up to a conversion chain, a
    cofixpoint's is the declared [dtype] up to one, a primitive's is the
    primitive's own type up to one; in each case reaching a sort means a chain
    from a non-sort to a sort, which is the vocabulary of sections 7 and 8 of
    Conversion/PCUICSortRelevance.v and of the [ind_arity_upto] argument of
    Conversion/PCUICTypeShape.v.  Reconstructing them is the same work as
    [no_ctor_spine_type_at_sort_from], once per head, and that work is
    started here: each of the two is SPLIT the way
    Conversion/PCUICTypeShape.v splits the constructor one, into a TYPING
    half and a CONVERSION half.  The typing halves, [typing_lam_type] and
    [typing_cofix_spine_type], are proved.  What is left,
    [no_prod_chain_to_sort] and [no_cofix_chain_to_sort], mentions no
    typing rule at all: each says that no chain of [Conv] steps takes the
    head's own type to a sort.

    The COFIXPOINT half then costs nothing new.  `wf_cofixpoint_ind_arity` of
    Conversion/PCUICTypeShape.v reads the [ind_arity] shape of a cofixpoint's
    declared type off [check_one_cofix], which is the exact analogue at the
    other head of [ind_arity_type_of_constructor], so
    [no_cofix_chain_to_sort_from] below mirrors
    [no_ctor_spine_type_at_sort_from] line for line and rests on the same two
    hypotheses that file already parks for the constructor,
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv].  So the only
    residue this file adds is the LAMBDA one.

    Every residue named above is now PROVED, in PCUICInjectivity.v, over the
    injectivity of the type constructors, which is Property 1 of Meven
    Lennon-Bertrand's "What Does It Take to Certify a Conversion Checker?"
    (FSCD 2025): the lambda one as [no_prod_chain_to_sort_of_inj], the pair
    this file shares with Conversion/PCUICTypeShape.v as
    [ind_arity_upto_not_sort_of_inj] and [ind_arity_upto_tProd_inv_of_inj],
    [arity_reach_not_sort] as [arity_reach_not_sort_of_inj], and
    [sort_chain_leq] as [sort_chain_leq_of_inj].  [WhnfTypeShapeStatement]
    itself is [whnf_type_shape_of_inj] there, the injectivity assumption read
    at [T' := T].  They stay hypotheses here because that file is
    downstream. *)
```

</details>

<details>
<summary>Original line 78: A lambda&#x27;s type is a product followed by [type_Cumul] steps</summary>

```text
(** ** The typing half of the lambda residue

    Conversion/PCUICTypeShape.v splits [no_ctor_spine_type_at_sort] into a
    TYPING part, one induction over the typing derivation collecting what the
    type of a constructor spine can be, and a CONVERSION part, the refutation
    of the resulting chain.  The same split applies to the lambda, and the
    typing part is proved here.  What is left is then purely about conversion
    chains, which is where it belongs.

    Stated outside the section, with [Σ] explicit, because the constructors of
    [typing] quantify over the environment, so an induction on a typing
    derivation generalises it and a motive mentioning a FIXED section variable
    cannot be formed.  This is why Conversion/PCUICTypeShape.v states
    [ctor_spine_type] the same way. *)

(** The type of a lambda: a product, followed by any number of [type_Cumul]
    steps.  Only two of the typing rules survive the equation. *)
```

</details>

<details>
<summary>Original line 174: Track a sort&#x27;s type from [Sort.super] through conversion steps</summary>

```text
(** ** The typing half at a SORT, and two statements that are FALSE

    Reflexivity's [cd_Sort] branch needs, from [Σ ;;; Γ |- tSort s0 : A] with
    [A]'s weak head normal form a sort [tSort S], the bound
    [compare_sort Σ Conv (Sort.super s0) S].  The typing half is the same
    induction as [typing_lam_type]: only [type_Sort] and [type_Cumul] can
    conclude at a sort.

    ** Why the obvious conversion half is FALSE, twice

    It is tempting to state the rest as "a [Conv] comparison with a sort on
    one side has a sort on the other", in one direction or both.  **Both are
    refutable, and by the same well typed counterexample.**  Take [cumul_beta]
    with its body [t] instantiated to [tSort s0], so that [t {0 := a}] IS
    [tSort s0]:

      [tApp (tLambda na A (tSort s0)) a  ≤s[pb]  tSort s0]

    All three premises are satisfiable, so this is not a vacuous instance. It
    refutes "the right side is a sort implies the left side is", the left being
    an application.  And [cumul_Sym], whose conclusion is at [pb] while its
    premise is at [Conv], turns it round:

      [tSort s0  ≤s[pb]  tApp (tLambda na A (tSort s0)) a]

    which refutes "the left side is a sort implies the right side is".  A sort
    is related to every redex that contracts to it, in both directions, so
    neither one-sided nor two-sided phrasing survives.

    That is why the residue below is stated at the END of the chain and not
    step by step: it says only that WHEN the chain's endpoint is a sort, the
    universes are ordered, which the detour through a redex does not disturb,
    since returning to a sort requires a genuine [cumul_Sort] step and that
    step carries the order.  It is the same species as
    [ind_arity_upto_not_sort] of Conversion/PCUICTypeShape.v and as
    [no_prod_chain_to_sort] above: a no-confusion fact about [Conv] chains. *)

(** The chain from an arbitrary sort, not from [Sort.super s0].  Stated that
    way because TWO branches of reflexivity need it and they start at different
    sorts: [cd_Sort] at [Sort.super s0], the type [type_Sort] gives a sort, and
    [cd_Prod] at [Sort.sort_of_product s1 s2], the type [type_Prod] gives a
    product.  One residue therefore serves both. *)
```

</details>

<details>
<summary>Original line 361: Primitives have no typing constructor in this presentation</summary>

```text
(** The statement is [WhnfTypeShapeStatement] of
    Conversion/Legacy/PCUICOpenStatements.v. *)

(** [no_prim_at_sort] is PROVED, and for a reason worth stating: [type_Prim]
    is commented out on this branch (see PCUICTyping.v, where the comment
    explains that [cumulSpec0] has no congruence for primitives, so
    [type_Prim] would be the one typing rule with no matching conversion
    rule).  So a primitive has NO typing rule at all, and the only derivation
    that could give it a type is [type_Cumul], which needs one already.  The
    induction therefore closes on every rule.  This is stronger than the
    statement above: a primitive has no type whatsoever. *)
```

</details>

## PCUICAlgoConvEta

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvEta.v)

<details>
<summary>Original line 2: Inject neutral comparison at product types by function eta</summary>

```text
(** * [NeutralAtProdStatement], PROVED: two neutrals at a PRODUCT type.

    [NeutralAtProdStatement] of Conversion/Legacy/PCUICOpenStatements.v is the
    fourth shape of the neutral injection: at a product type the algorithm has
    no neutral rule, only [cd_eta_fun], so two neutrals of function type have
    to be eta expanded and the two applications compared at the codomain.

    This file comes BEFORE Conversion/Legacy/PCUICAlgoConvComplete.v, which applies
    [neutral_at_prod] below.  Nothing here depends on that file.

    The obvious measure, "the number of products in a normal form of the
    type", is not expressible on this branch: there is no confluence here, so
    no canonical normal form to count in.  The measure used instead is the one
    section 0 of Conversion/Legacy/PCUICAlgoConvComplete.v writes down for
    [AlgoReflStatement], taken on the TYPE rather than on the term: the
    lexicographic pair

        (the ordinal height of [Acc (cored Σ Γ) A],  size A).

    It is well founded from [normΣ : NormalizationIn Σ] alone, with no
    confluence and no canonical normal form:

      - reducing the type strictly decreases the first component, since a
        [whred1] step is a [red1] step ([whred1_red1]) hence a [cored] step;
      - passing to a strict subterm leaves the first component no larger,
        since [red1] is a congruence, so a reduction out of the subterm lifts
        to a reduction out of the whole of the same length, and it strictly
        decreases the size;
      - moving under a binder is harmless for the same congruence reason
        ([prod_red_r]).

    ** How the two components are expressed in Rocq

    An ordinal height of an [Acc] is not available, and a lexicographic
    product of [cored] with [lt] cannot express "the height did not grow"
    either, since two [Acc] proofs are not comparable.  What IS expressible is
    the same thing through a CONGRUENCE MAP.  The recursion carries

      - a base context [Γ] and a base term [T] with [Acc (cored Σ Γ) T],
      - a map [g : term -> term] which takes every [red1] of the current
        context [Δ] to a [red1] of [Γ] ([g] is always a nest of [tProd]s
        around its argument), together with [g A = T].

    Then "the height did not grow" is the SYNTACTIC equation [g A' = T], and
    "the height dropped" is [cored Σ Γ (g A') T], which [cored_map] gets from
    the congruence property of [g].  The induction is therefore an [Acc]
    induction on [T] with a strong [nat] induction on [size A] nested inside
    it: the subterm step keeps [T] fixed and shrinks the size, the reduction
    step moves [T] down and lets the size do anything.  That is exactly the
    lexicographic pair, with the first component represented by the term [T]
    it is the height of.

    ** Why the recursion is generalised over a RENAMING

    The eta step compares the two applications at the codomain, and [cn_App]
    asks for the argument [tRel 0] to be compared with itself at the DOMAIN of
    the head's inferred product, IN THE CONTEXT EXTENDED BY THE NEW BINDER.
    That is reflexivity at a variable, [refl_at_tRel] of
    Conversion/Legacy/PCUICAlgoConvComplete.v, and that lemma could not be used here
    even if this file came later: it is proved there FROM
    [NeutralAtProdStatement], which is the statement being proved.

    So the domain has to be one of the recursion's own states, and as a state
    it is the domain of the type's weak head normal form, a strict subterm, in
    the BASE context, where the measure lives; what is wanted is that type
    LIFTED over the new binder.  The two are the same state along a renaming,
    and that is why every state of the recursion carries one: a base context
    with the type and the measure, and a renaming into the context the
    comparison is asked in.  Two renamings are built as the recursion
    descends, [ren_change_vass] of Conversion/Legacy/PCUICAlgoConvRename.v for the
    codomain and [ren_change_shift1] below for the domain, and the recursion
    is started at [ren_id].

    Two further consequences.  The whole shape analysis happens in the BASE
    context and is transported ([red_typed_rename], [whnf_rename],
    [whne_rename]), which costs nothing since those exist.  And the domain of
    the head's INFERRED product need not be the domain of the type's own
    normal form, so the comparison the recursion returns is moved from one to
    the other by (O4), which is what [conv_check_tProd_inv] hands over.

    ** What it costs

    Nothing that is not already a named statement of this development, and in
    particular NOT reflexivity:

      - [hShape], [WhnfTypeShapeStatement], which is derived below from
        [hArityReach] and [hProdChain] rather than assumed;
      - [hSort], [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v, to
        kill the irrelevance branch of [conv_check_tProd_inv];
      - [hO3A], (O3) at the checking layer, to read a typing off the domain
        comparison; it too is derived below rather than assumed;
      - [hO4], (O4), proved in Conversion/Legacy/PCUICAlgoConvType.v;
      - (O14) at the ALGORITHMIC layer, [NeTypeEqAlgoStatement] below.  (O14)
        as stated in PCUICAlgoConv.v lands in the DECLARATIVE [≤S], and
        [conv_check_tProd_inv] reads the ALGORITHMIC [≤A]; the two do not
        compose without (O8), which is the theorem this is a case of.  The
        algorithmic form is derived from the declarative one plus [hO8Ty],
        (O8) restricted to types, in [ne_type_eq_algo_of] below, so it is not
        a new species of debt.

    In particular [AlgoReflStatement] is NOT among them, which is what makes
    [refl_at_prod_neutral] a genuine discharge of the branch of reflexivity
    that section 0 of PCUICAlgoConvComplete.v lists at a product type with a
    neutral subject, and not a circle.

    Nothing here is [admit]ted and no new axiom is declared. *)
```

</details>

<details>
<summary>Original line 217: Typed weak-head normalization in the form consumed by [cc_red].</summary>

```text
(** Weak head normalisation, as [cc_red] consumes it: [WhnfOfStatement] of
    Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 238: Sorting validity for typed terms.</summary>

```text
(** [ValidSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 276: Type conversion moves the fresh argument&#x27;s reflexive comparison to the domain inferred for the neutral head</summary>

```text
(** (O4), type conversion for the checking layer.  It is what moves the
    reflexivity of the argument [tRel 0] from the domain of the type's own
    weak head normal form, where the recursion produces it, to the domain of
    the HEAD'S INFERRED product, where [cn_App] wants it.

    PROVED, as [conv_type_conv] of Conversion/Legacy/PCUICAlgoConvType.v, so what
    this section takes is that theorem's own hypotheses.  Three of them it
    already has, [wfΣ], [hrel] and [hSort], and [gaps] is declared above with
    the four that (O1) is derived from; the rest are below, and every one of
    them is a statement the development already assumes elsewhere. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
```

</details>

<details>
<summary>Original line 291: [arity_reach_not_sort] excludes both constructor spines and bare cofixpoints from sort types.</summary>

```text
(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4. *)
```

</details>

<details>
<summary>Original line 296: Exclude constructor spines from sort types.</summary>

```text
(** [NoCtorAtSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 300: Exclude bare cofixpoints from sort types.</summary>

```text
(** [CoFixTyStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED. *)
```

</details>

<details>
<summary>Original line 318: Record-eta dependencies used to instantiate checking-layer soundness.</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 340: Instantiate checking-layer soundness.</summary>

```text
(** [AlgoImpliesSpecCheckStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 345: Instantiate weak-head comparison soundness.</summary>

```text
(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 368: The recursion measures a type in a base context and compares in a renamed context</summary>

```text
(* ========================================================================== *)
(** * 0. Two renamings the recursion builds                                   *)
(*                                                                            *)
(*  The recursion is generalised over a RENAMING of its base context, and     *)
(*  that is what lets reflexivity at the argument [tRel 0] be one of its own   *)
(*  states rather than a hypothesis.  The state is the type in the base       *)
(*  context, where the measure lives; the comparison is asked in a renamed    *)
(*  context.  Two renamings are built as the recursion descends:              *)
(*                                                                            *)
(*    - under a binder on BOTH sides, [ren_change_vass] of                    *)
(*      Conversion/Legacy/PCUICAlgoConvRename.v, for the CODOMAIN;            *)
(*    - one binder further on the TARGET only, [ren_change_shift1] below, for *)
(*      the DOMAIN, whose type stays in the base context while the comparison *)
(*      is wanted under the new binder.                                       *)
(* ========================================================================== *)

(** Composing a type equation of [urenaming] with the one step weakening. *)
```

</details>

<details>
<summary>Original line 568: Compare neutrals at any well-typed expected type by recursion on the type&#x27;s normalization measure and size</summary>

```text
(* ========================================================================== *)
(** * 4. The recursion                                                        *)
(* ========================================================================== *)

(** Two neutrals with a neutral comparison are comparable at ANY well typed
    type, by recursion on the type.  It is the statement of
    [neutral_conv_check] in PCUICAlgoConvComplete.v, which that file derives
    from [hProdNe]; here it is proved outright.

    [Γ], [T] and [g] are the measure: [T] stands for the first component of
    the pair, [size A] for the second, and [g] is what makes "the first
    component did not grow" the equation [g A = T].  [Δ] is the context the
    measure lives in and [A] the type it is taken on; [Ξ] and [ρ] are the
    context the comparison is actually asked in and the renaming that takes
    the first to the second, which is what puts reflexivity at the argument
    [tRel 0] inside the recursion rather than beside it.  The recursion is
    entered at [Ξ = Δ] and [ρ = ren_id]. *)
```

</details>

<details>
<summary>Original line 825: Product-type neutral comparison used by completeness as [hProdNe].</summary>

```text
(** [NeutralAtProdStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED.
    Conversion/Legacy/PCUICAlgoConvComplete.v takes this theorem as its [hProdNe]. *)
```

</details>

<details>
<summary>Original line 835: Specialize neutral eta comparison to reflexivity at a product type</summary>

```text
(** The reflexivity corollary: [refl_at_prod_neutral] of
    PCUICAlgoConvComplete.v, which that file derives from
    [NeutralAtProdStatement].  This is the branch of [AlgoReflStatement] that
    section 0 of that file lists as the residue at a product type with a
    NEUTRAL subject, and since nothing above assumes reflexivity, in any form,
    the discharge is not a circle.  It is not the whole of that branch: a weak
    head normal form of function type can also be an applied inductive, an
    applied constructor or an applied cofixpoint with a spine short of its
    declared arity, and the note at [refl_at_prod_neutral] in
    PCUICAlgoConvComplete.v says why those belong to the [cumul_Ind] goal
    instead. *)
```

</details>

## PCUICAlgoConvComplete

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvComplete.v)

<details>
<summary>Original line 2: Conditional completeness of legacy algorithmic conversion</summary>

```text
(** * (O8) Completeness: the specification is contained in the algorithm.

    [SpecImpliesAlgoStatement] of PCUICAlgoConv.v.  This is the hard direction
    of (O9), and the file is organised so that what it costs is visible rather
    than hidden inside one large induction.

    ** The shape of every case

    Every algorithmic derivation is a [cc_red], so every case of the induction
    has to produce weak head normal forms of the TYPE and of BOTH terms before
    it can say anything.  Weak head normalisation is therefore the first thing
    this file needs, and it DERIVES it rather than assuming it: [hWhnfOf]
    below is [red_typed_to_whnf_whnf] of Conversion/Legacy/PCUICNoBlock.v applied to
    [NormalizationIn] and to the five progress residues that file names, which
    are what the section takes instead.  Conversion/Legacy/PCUICAlgoConvSym.v's
    [whnf_of] is the same one line over the same five.

    ** The three groups of rules

    The 29 rules of [cumulSpec0] fall into three groups, and the groups need
    quite different things.

    - The ten REDUCTION rules ([cumul_beta] through [cumul_proj]) are all head
      redexes, so each of them is one step of the deterministic strategy.
      Section 1 proves once and for all that a strategy step is an
      algorithmic conversion, and every one of the ten then closes by exhibiting
      its redex as a [whred1] step.  This group costs REFLEXIVITY at the
      shared weak head normal form, which is [AlgoReflStatement] of section 0,
      and nothing else.

    - The CONGRUENCE rules split.  [cumul_Sort] and [cumul_Prod] have a
      matching algorithmic rule whose premises are the same ones, and they
      close directly.  [cumul_Ind] and [cumul_Construct] compare no argument
      spine, so their algorithmic counterparts are reached at the EMPTY spine,
      which closes [cumul_Construct] outright and leaves [cumul_Ind] closed
      only when the declared arity is a sort.  Section 6 says what the other
      case costs.  [cumul_App], [cumul_Case],
      [cumul_Proj], [cumul_Fix], [cumul_CoFix] and [cumul_Const] do NOT: the
      algorithm has no congruence for them at the whnf layer, only the neutral
      rules, which demand that both sides be neutral.  A specification
      congruence carries no such premise, so these cases have to case on
      whether the term is neutral or steps, and in the stepping case they need
      transitivity.  [cumul_Lambda] and [cumul_LetIn] are the two the
      algorithm answers by REDUCING instead, one step on each side, so they
      need no transitivity either; section 3d does both.

    - The four STRUCTURAL rules are [cumul_Refl] (which IS
      [AlgoReflStatement] of section 0), [cumul_Cumul] (which is (O4)),
      [cumul_Sym] (which is (O5)) and [cumul_Trans].  Transitivity looks like
      the one genuinely hard input, since transitivity of an algorithmic
      relation normally needs confluence of [red1] and Newman's lemma.
      Section 4 shows it is not needed here: [cc_red] is the only rule of
      the checking layer, so two composable derivations reduce the same type
      and the same
      middle term to weak head normal form, and [whnf_unique], which rests on
      [whred1_det] alone, makes those normal forms equal.  Transitivity of the
      checking layer therefore follows from transitivity at the WHNF layer,
      with no confluence and no normalisation in the argument.  That is what
      the deterministic strategy buys.

    Nothing in this file is [admit]ted.  What is not proved is a named
    hypothesis of the section, and the list of them IS the remaining cost of
    (O8). *)
```

</details>

<details>
<summary>Original line 148: Instantiate typed weak-head normalization using [PCUICNoBlock.red_typed_to_whnf_whnf].</summary>

```text
(** [WhnfOfStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED here rather
    than assumed.  Conversion/Legacy/PCUICAlgoConvSym.v's [whnf_of] is the same one
    line, so the two files derive it from the same theorem. *)
```

</details>

<details>
<summary>Original line 156: Instantiate the typing presuppositions of declarative conversion.</summary>

```text
(** [SpecTypedStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED here
    rather than assumed. *)
```

</details>

<details>
<summary>Original line 178: Instantiate sorting validity, discarding the additional well-formedness witness returned by [validity_sort].</summary>

```text
(** [ValidSortStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED here
    rather than assumed.  [validity_sort] gives one field more than the
    statement asks for, the well-formedness of the sort, which is dropped. *)
```

</details>

<details>
<summary>Original line 189: A sort cannot inhabit [sProp]</summary>

```text
(** A sort is never of type [sProp]; [no_sort_at_sProp] of
    Conversion/PCUICSortRelevance.v. *)
(** PROVED in PCUICInjectivity.v as [no_sort_at_sProp_of_inj], over the
    injectivity of the type constructors. *)
```

</details>

<details>
<summary>Original line 195: Dependencies for algorithmic type conversion, including uniqueness of sort relevance across typing derivations.</summary>

```text
(** (O4) is PROVED, as [conv_type_conv] of Conversion/Legacy/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
```

</details>

<details>
<summary>Original line 204: Exclude a sort reachable from an inductive telescope</summary>

```text
(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4.

    PROVED in PCUICInjectivity.v, as [arity_reach_not_sort_of_inj], over the
    injectivity of the type constructors (Property 1 of Meven Lennon-Bertrand,
    FSCD 2025).  It stays a [Context] here because that file is downstream. *)
```

</details>

<details>
<summary>Original line 213: Record-eta dependencies used to instantiate checking-layer soundness.</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 228: Projection validity at a new universe instance or parameter spine cannot be read directly from the original typing</summary>

```text
(** [ValidityProjStatement], PROVED from the two telescope facts just above and
    validity: a projection's instantiated type is one entry of the record
    constructor's own telescope, and the walk down that telescope sorts every
    entry.  [PCUICRecordEta.validity_proj_of_telescopes] is that proof.  This
    file is the only one left with a DIRECT use, at [refl_ne_proj] and at the
    [cd_ne_ind] case of the completeness goal, where the universe instance and
    the parameter spine are the NEW ones [NeutralIndTypeStatement] returns and
    so the sort cannot be read off the [type_Proj] derivation.  As a
    hypothesis it was what made the (O8) route to [IndParamsStatement]
    circular. *)
```

</details>

<details>
<summary>Original line 258: Instantiate type-conversion admissibility at the current environment.</summary>

```text
(** [AlgoTypeConversionAtStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed: it is [conv_type_conv] of
    Conversion/Legacy/PCUICAlgoConvType.v at this [Σ]. *)
```

</details>

<details>
<summary>Original line 268: Instantiate neutral comparison at products using [PCUICAlgoConvEta]</summary>

```text
(* ========================================================================== *)
(** * What [NeutralAtProdStatement] costs                                     *)
(*                                                                            *)
(*  [hProdNe] below is PROVED and not assumed: it is [neutral_at_prod] of     *)
(*  Conversion/Legacy/PCUICAlgoConvEta.v, which comes before this file, so what this *)
(*  section takes is that theorem's own hypotheses.  Six of them the section  *)
(*  already has above: (O2), weak head normalisation, validity, (O4), (O3) at *)
(*  the checking layer and [no_sort_at_sProp].  The two below are the rest,   *)
(*  and both are statements the development already assumes elsewhere, so     *)
(*  the surface does not grow.                                                *)
(* ========================================================================== *)

(** The four shapes of a weak head normal TYPE are NOT a hypothesis here.
    [whnf_type_shape] of Conversion/Legacy/PCUICWhnfTypeShape.v proves them from three
    narrower statements, and two of the three reduce to
    [arity_reach_not_sort], which this section already assumes.  So the only
    thing that has to be assumed for them is the LAMBDA residue,
    [no_prod_chain_to_sort]: no chain of [Cumul] steps takes a product to a
    sort.  That is one assumption for one, and [no_prod_chain_to_sort] is
    genuinely smaller than what it serves.  It is not open: PROVED in
    PCUICInjectivity.v as [no_prod_chain_to_sort_of_inj], over the injectivity
    of the type constructors. *)
```

</details>

<details>
<summary>Original line 292: Recover the sort comparison at the endpoint of a sort-typing chain</summary>

```text
(** [sort_chain_leq] of Conversion/Legacy/PCUICWhnfTypeShape.v, the ONE thing the
    [cd_Sort] branch of reflexivity still costs.  See the note there for the
    two phrasings of it that are REFUTABLE and why this one is stated at the
    end of the [Cumul] chain instead of step by step.

    PROVED in PCUICInjectivity.v as [sort_chain_leq_of_inj], and it is one of
    the few places where the INJECTIVITY half of the assumption does the work
    rather than the no-confusion half: the chain accumulates the
    [compare_sort] bound as it goes. *)
```

</details>

<details>
<summary>Original line 311: Instantiate neutral comparison at products using [PCUICAlgoConvEta.neutral_at_prod].</summary>

```text
(** [NeutralAtProdStatement] of Conversion/Legacy/PCUICOpenStatements.v, PROVED
    rather than assumed: it is [neutral_at_prod] of
    Conversion/Legacy/PCUICAlgoConvEta.v, whose header explains the measure that
    makes the eta recursion terminate. *)
```

</details>

<details>
<summary>Original line 323: Use [PCUICAlgoConvProps.conv_implies_cumul] to change the comparison mode.</summary>

```text
(** (O6), PROVED: [conv_implies_cumul] of Conversion/Legacy/PCUICAlgoConvProps.v is
    this statement verbatim, ending in [Qed.] under no hypothesis beyond [cf]
    and [Σ]. *)
```

</details>

<details>
<summary>Original line 328: Checking reflexivity is an explicit hypothesis here</summary>

```text
(* ========================================================================== *)
(** * 0. Reflexivity of the checking layer                                    *)
(*                                                                            *)
(*  [conv_whnf] has no reflexivity RULE, so reflexivity of the checking layer *)
(*  is a hypothesis here, [AlgoReflStatement], and it is where the            *)
(*  NORMALIZATION assumption is spent.  The recursion it stands for, its      *)
(*  measure and the per-branch account of what the branches cost are at its   *)
(*  definition in Conversion/Legacy/PCUICOpenStatements.v; three of those branches   *)
(*  are discharged in this file, at [refl_at_tRel], [refl_eta_lambda] and     *)
(*  [refl_at_prod_neutral] of section 5.                                      *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 343: If both subjects and the expected type are already weak-head normal, uniqueness makes all reductions in [cc_red]…</summary>

```text
(** [red_typed_at_whnf], which says a weak head normal form is the endpoint
    of its own [red_typed] sequence, and [subst_rel0_lift_id], used in
    section 5, are both in Conversion/Legacy/PCUICAlgoConvProps.v, which comes before
    this file and before Conversion/Legacy/PCUICAlgoConvEta.v; both files use them. *)

(** Reflexivity at the WHNF layer, which is what the constructions of this
    file actually consume.  It is not a second hypothesis:
    [cc_red] is the only rule of the checking layer, so a checking derivation
    whose type and whose two subjects are already weak head normal forms has
    all three of its reductions reflexive, by [red_typed_at_whnf], and the
    whnf comparison it carries is at the very terms one started from. *)
```

</details>

<details>
<summary>Original line 367: The endpoints of a strategy step share a weak-head normal form</summary>

```text
(* ========================================================================== *)
(** * 1. A strategy step is an algorithmic conversion                         *)
(*                                                                            *)
(*  The algorithmic counterpart of (O2), and what the ten reduction rules of  *)
(*  the specification all reduce to.  The proof is the observation that makes *)
(*  the deterministic strategy worth having: if [t] steps to [v], then [t]    *)
(*  and [v] have the SAME weak head normal form, so [cc_red] can send both    *)
(*  sides to it and close by reflexivity at that normal form, section 0's     *)
(*  [algo_refl_whnf], without comparing anything.                             *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 439: Lift a strategy step through an application spine</summary>

```text
(* ========================================================================== *)
(** * 2. The ten reduction rules ARE strategy steps                           *)
(*                                                                            *)
(*  Eight of the ten are literally one of the head rules of [whred1], modulo  *)
(*  the shape of a side condition.  [cumul_fix] needs a spine lemma, because  *)
(*  [wh_fix] fires at the exact arity of the fixpoint while the specification *)
(*  rule fires at any spine long enough to expose the recursive argument.     *)
(*  [cumul_iota_irrel] is the one that is NOT a strategy step; see section 3. *)
(* ========================================================================== *)

(** One step under an application spine.  [wh_app] carries no side condition,
    so this is unconditional. *)
```

</details>

<details>
<summary>Original line 506: A declarative reduction rule that is a strategy step is handled by normalization and reduction absorption</summary>

```text
(* ========================================================================== *)
(** * 3. The cases of (O8) that close with no new input                       *)
(*                                                                            *)
(*  The cases that close here are the nine reduction rules that are strategy  *)
(*  steps, [cumul_Cumul], the two type formers, [cumul_PI],                   *)
(*  [cumul_Construct], [cumul_Lambda], [cumul_LetIn], [cumul_Fix],            *)
(*  [cumul_CoFix] and [cumul_Const]; [cumul_Trans] is in section 4, the two   *)
(*  eta rules at [complete_eta_fun] and [complete_eta_record], and            *)
(*  [cumul_Proj] in section 5d.  One more is closed only in PART:             *)
(*  [cumul_Ind].                                                              *)
(*                                                                            *)
(*  ** What [cumul_Ind] closes, and what it does not                          *)
(*                                                                            *)
(*  [cumul_Ind] and [cumul_Construct] are BARE: neither compares an argument  *)
(*  spine.  For [cumul_Construct] that makes the case the empty spine         *)
(*  instance of [cd_Construct], with no [All3] of argument comparisons to     *)
(*  transport.  For [cumul_Ind] it is a restriction: the type at which the    *)
(*  two heads are compared is the declared ARITY, and [cd_Ind] concludes at   *)
(*  a sort, so the case closes exactly when the arity IS a sort, that is for  *)
(*  an inductive with no parameters and no indices.  Everything else is the   *)
(*  eta branch [complete_Ind_at_sort] names, which is goal 5's known          *)
(*  residue: a [tInd] at a product type has to be eta expanded until the      *)
(*  spine reaches the arity's final sort.  Nothing is parked for it.          *)
(*                                                                            *)
(*  ** The cases that are closed only MODULO reflexivity                      *)
(*                                                                            *)
(*  The nine reduction rules go through [complete_step] and [whred1_algo],    *)
(*  which send both sides to a shared weak head normal form and then need     *)
(*  reflexivity THERE; [cumul_LetIn] goes through [cc_red_type_prepend] and   *)
(*  [whred1_algo_sym], which does the same on the type; [cumul_CoFix] goes    *)
(*  through [whred_algo]; and [cumul_Construct] goes through                  *)
(*  [red_typed_to_whnf_algo], because the re-indexing premise [cd_Construct]  *)
(*  carries has to take the constructor's declared type to its weak head      *)
(*  normal form, and exhibiting that comparison needs reflexivity at the      *)
(*  normal form.                                                              *)
(*                                                                            *)
(*  Independent of reflexivity are [cumul_Trans], [cumul_Cumul],              *)
(*  [cumul_Sort], [cumul_Prod], [cumul_PI], [cumul_Ind], [cumul_Lambda],      *)
(*  [cumul_Fix], [cumul_Const], [cumul_η_fun], [cumul_η_record] and           *)
(*  [cumul_Proj]; [cumul_Ind] belongs there only in the part of it that       *)
(*  closes.                                                                   *)
(*                                                                            *)
(*  The split is not a judgement call.  [hRefl] is a SECTION VARIABLE, so a   *)
(*  proof that uses it cannot fail to declare it in its [Proof using]         *)
(*  annotation, and the list above is exactly the lemmas whose annotation     *)
(*  does not mention it.                                                      *)
(*                                                                            *)
(*  [cumul_LetIn] rests in addition on one substitution hypothesis,           *)
(*  [cumul_Const] on one universe instance hypothesis and [cumul_η_record]    *)
(*  on the converse of (O10), each stated and argued for on the spot.  Each   *)
(*  lemma is stated in exactly the shape the corresponding case of            *)
(*  [cumulSpec0_ind_all] presents, so that assembling the induction is        *)
(*  mechanical once the rest are settled.  What is left, and why, is listed   *)
(*  at the end of the file.                                                   *)
(* ========================================================================== *)

(** The workhorse for the nine reduction rules.  A rule that is a strategy
    step needs nothing beyond section 1: rebuild the rule's own specification
    derivation from its premises to get the left side typed, then normalise. *)
```

</details>

<details>
<summary>Original line 667: Lift fixpoint unfolding through the remaining application spine.</summary>

```text
(** [cumul_fix], goal 22.  The spine lemma of section 2 is the whole of the
    difference between the two rules. *)
```

</details>

<details>
<summary>Original line 737: The declarative reflexivity case uses the explicit [AlgoReflStatement] hypothesis, with comparison-mode transpor…</summary>

```text
(** ** 3b. The four structural rules and the two type formers *)

(** [cumul_Refl], goal 3.  This case IS [AlgoReflStatement] of section 0, at
    [Conv]; at [Cumul] it is that followed by (O6).  So it is not a case that
    closes: it is the hypothesis itself, and section 6 says what that costs. *)
```

</details>

<details>
<summary>Original line 808: The right domain&#x27;s sorting and binder relevance reconstruct the mirror premise of [cd_Prod]</summary>

```text
(** [cumul_Prod], goal 11.  [cd_Prod] takes these premises with [S]
    instantiated to the specification's own [Sort.sort_of_product s1 s2].  The
    one thing the specification rule does not carry is the MIRROR binder
    judgement, and it is derivable rather than debt: the rule pins the sort
    [s1] and its conversion premise is at [tSort s1], so the right-hand
    domain is typed at [tSort s1] on the nose, and [eq_binder_annot]
    transports the relevance.  This is the same derivation
    [cumulSpec0_typing] makes at this rule. *)
```

</details>

<details>
<summary>Original line 883: Bare constructor conversion uses [cd_Construct] with an empty spine</summary>

```text
(** [cumul_Construct], goal 6.  The specification rule is BARE: it relates
    the two heads at [type_of_constructor mdecl cdecl (i, k) u] and compares
    no arguments at all.  So this case is the EMPTY spine instance of
    [cd_Construct]: [cs_nil] for the spine, and the rule's own re-indexing
    premise carries the type from the constructor's declared type to its weak
    head normal form, which is where [cc_red] has to leave it.  The two
    subjects are bare constructors, hence weak head normal forms, so the two
    term reductions of [cc_red] are reflexivities.  There is no [All3] of
    argument comparisons to transport. *)
```

</details>

<details>
<summary>Original line 934: The empty spine handles a bare inductive only when its declared arity is a sort</summary>

```text
(** [cumul_Ind], goal 5.  Bare as well, and this is where the change COSTS
    something, so it is worth being precise.

    The specification rule relates the two heads at the declared ARITY
    [idecl.(ind_type)@[u]], with no arguments.  [cd_Ind] concludes at a sort
    and its spine must END at a sort, so the empty spine fits only when the
    arity IS a sort, which is the premise [har] below: an inductive with no
    parameters and no indices.

    For every other inductive the arity is a product, and a [tInd] at a
    product type is a weak head normal form that is neither a lambda nor a
    neutral.  That is goal 5's own residue: it has to be reached through
    [cd_eta_fun], eta expanding both heads until the spine of variables is
    long enough for [cd_Ind] to fire at the arity's final sort, with the
    remaining arity as the measure.  Nothing is parked for it here; the case
    is not closed and section 6 says so.  Since the specification rule does
    not mention arguments, completeness for it has to BUILD that spine, and
    building it is the eta recursion just described. *)
```

</details>

<details>
<summary>Original line 998: Prepend one reduction step on each side of a checking derivation</summary>

```text
(** ** 3d. The two binder congruences whose subjects step *)

(*  [cumul_Lambda] and [cumul_LetIn] are the two congruences the algorithm    *)
(*  answers by REDUCING rather than by a rule of its own, and each of them    *)
(*  reduces with exactly one step on each side.  So neither of them needs     *)
(*  transitivity, and what they share is the lemma that says so.              *)

(** One step on EACH side, prepended to a checking derivation of the two
    reducts.  [cc_red] is the only rule of the checking layer, so [depelim]
    exposes the given derivation's own type reduction and its two term
    reductions; [retype_along_red] moves the two SOURCES along the type
    reduction and [red_typed_step] puts the extra step in front of each term
    reduction.

    Conversion/Legacy/PCUICAlgoConvProps.v proves (O13), the same absorption for a
    whole [red_typed] sequence, on one side at a time.  This is the two sided
    one step form, and it is cheaper: a [red_typed] sequence carries a typing
    witness at every term it passes through, so (O13) has to be handed one,
    whereas here the typing of the reduct comes from the derivation being
    prepended to and only the source has to be typed.  Nothing is composed,
    so no transitivity and no confluence enter. *)
```

</details>

<details>
<summary>Original line 1045: Compare lambdas by function eta</summary>

```text
(** [cumul_Lambda], goal 10.  The conclusion is at a PRODUCT type, where the
    algorithm's only rule is [cd_eta_fun], and that rule fits: its two
    subjects are the two lambdas, which are already weak head normal forms,
    so the three reductions of [cc_red] are reflexivities.  Its premise
    compares the two eta expansions at the codomain, and both of those are
    beta redexes contracting to the two subjects of the induction hypothesis,
    so [cc_red_prepend] closes it with one step on each side.  The
    specification rule's binder judgement is pinned at the sort [s], which
    [cd_eta_fun] does not ask for, so [lift_sorting_forget_univ] drops it. *)
```

</details>

<details>
<summary>Original line 1108: The endpoints of a strategy step can be compared in either order by reducing to their shared normal form</summary>

```text
(** [whred1_algo] of section 1, MIRRORED.  Not a corollary of it and not an
    appeal to symmetry: the proof is again that the two ends of a step share a
    weak head normal form, and [cc_red] is free to send the left side and the
    right side to it in either order.  It is what lets the type of a
    comparison be stepped as well as its two subjects. *)
```

</details>

<details>
<summary>Original line 1136: To absorb a step in the expected type, use algorithmic type conversion</summary>

```text
(** [cc_red_prepend] for the TYPE rather than for the two subjects.  This one
    is NOT a matter of prepending a step to the derivation's own type
    reduction: that reduction is indexed at the sort the reduct is typed at,
    and the sort the source is typed at is a different variable.  So the step
    is absorbed the other way, by (O4): the type before the step and the type
    after it are convertible, by the mirrored strategy step above. This is
    exactly the conversion premise that (O4) consumes. *)
```

</details>

<details>
<summary>Original line 1157: For let congruence, first zeta-reduce the result type, then both subjects</summary>

```text
(** [cumul_LetIn], goal 12, modulo that one statement.  The conclusion type
    [tLetIn na t ty codom] is itself a zeta redex, so the type is stepped by
    [cc_red_type_prepend] before the two subjects are stepped by
    [cc_red_prepend]; the two subjects are then retyped at the stepped type,
    which is [retype_along_red] along the one step sequence.  As in
    [complete_step], the induction hypothesis is at [Conv] and the conclusion
    at [pb], and (O6) covers the difference. *)
```

</details>

<details>
<summary>Original line 1206: Checking transitivity reduces to weak-head transitivity by uniqueness of the normalized type and middle term</summary>

```text
(* ========================================================================== *)
(** * 4. Transitivity: the strategy replaces confluence                       *)
(*                                                                            *)
(*  Goal 1, [cumul_Trans], is the case the (O8) note of PCUICAlgoConv.v puts  *)
(*  out of scope, on the grounds that transitivity of the algorithmic         *)
(*  relation needs confluence of [red1] and so Newman's lemma.  That is true  *)
(*  of an algorithm whose reduction is an arbitrary [red1].  It is NOT true   *)
(*  here, and this section is what the deterministic strategy buys.           *)
(*                                                                            *)
(*  [cc_red] is the only rule of the checking layer, so two composable        *)
(*  derivations both reduce the SAME type and the SAME middle term to weak    *)
(*  head normal form.  [whnf_unique], which rests on [whred1_det] alone,      *)
(*  says those normal forms are equal.  So the two derivations meet, and      *)
(*  transitivity of the checking layer follows from transitivity at the whnf  *)
(*  layer, with no confluence and no normalisation anywhere in the argument.  *)
(* ========================================================================== *)


(** Goal 1 is CLOSED, in Conversion/Legacy/PCUICAlgoConvTrans.v: [conv_whnf_trans]
    there PROVES transitivity at the whnf layer, and [conv_check_trans] and
    [complete_Trans] follow it, by the argument the banner above describes.
    Nothing in this file uses either of them, so they live where the whnf
    layer statement is a theorem rather than a hypothesis. *)


(* ========================================================================== *)
(** * 5. Two neutrals, at any type                                            *)
(*                                                                            *)
(*  Six of the remaining cases ([cumul_Const], [cumul_App], [cumul_Case],     *)
(*  [cumul_Proj], [cumul_Fix], [cumul_CoFix]) build a NEUTRAL comparison and  *)
(*  then have to inject it at the type the specification rule concludes at.   *)
(*  The algorithm has three neutral injection rules, [cd_ne] at a neutral     *)
(*  type, [cd_ne_type] at a sort and [cd_ne_ind] at an applied inductive, and *)
(*  a weak head normal TYPE has exactly one more shape: a PRODUCT.  There is  *)
(*  no neutral rule there, deliberately, because at a product type the only   *)
(*  rule is [cd_eta_fun]; two neutrals of function type are compared by eta   *)
(*  expanding both and comparing the applications.                            *)
(*                                                                            *)
(*  So the whole of what those six cases share is isolated here as ONE        *)
(*  statement, and the three shapes that already have a rule are discharged.  *)
(* ========================================================================== *)


(* -------------------------------------------------------------------------- *)
(** ** The two branches of reflexivity at a PRODUCT type                      *)
(*                                                                            *)
(*  The branches of the recursion [AlgoReflStatement] stands for are listed   *)
(*  at its definition in Conversion/Legacy/PCUICOpenStatements.v, which says which   *)
(*  of them are inversion of typing.  These two are not, and they are settled *)
(*  here because they need [cc_red_prepend] and [eta_beta_step] of section 3d *)
(*  and [hProdNe] above.                                                      *)
(* -------------------------------------------------------------------------- *)

(** Reflexivity at a product type when the subject is a LAMBDA, and it is FREE.

    [cd_eta_fun] applies on the nose: the subject is a weak head normal form,
    both its typing premises are the one derivation, and its eta premise
    compares [tApp (lift0 1 (tLambda na' ty b)) (tRel 0)] with ITSELF.  That
    term is a BETA REDEX contracting to [b], by [subst_rel0_lift_id] of
    Conversion/Legacy/PCUICAlgoConvProps.v, so [cc_red_prepend] takes one step on
    each side and what is left is
    reflexivity at [b], a STRICT SUBTERM of the subject, in the context
    extended by the PRODUCT's binder.  Nothing beyond the recursion itself is
    consumed, which is the point: the branch costs a subterm and no new
    hypothesis. *)
```

</details>

<details>
<summary>Original line 1301: Neutral reflexivity at a product type follows from neutral eta comparison</summary>

```text
(** Reflexivity at a product type when the subject is NOT a lambda: the branch
    that resists, and the answer to "is it [NeutralAtProdStatement]?" is YES
    FOR THE NEUTRAL PART AND NO FOR THE BRANCH.

    At a NEUTRAL subject it is exactly [NeutralAtProdStatement] instantiated at
    [u := t], which is what this lemma is, and it is why that statement is not
    a hypothesis peculiar to the six neutral cases of (O8): reflexivity needs
    it too, and needs it at the very shape those cases do.

    What it is not is the WHOLE branch.  A weak head normal form of function
    type need be neither a lambda nor a neutral: [whnf] also admits an applied
    inductive, an applied constructor and an applied cofixpoint, and each of
    those has a PRODUCT type whenever its spine is SHORT of the declared arity,
    [list] at [Type -> Type] being the standard example.  (The remaining three
    shapes of [whnf], [tSort], [tProd] and [tPrim], are not left over: the two
    type formers at a product type are [no_type_former_at_prod], which this
    development already parks, and [type_Prim] is commented out on this
    branch.)  [cd_eta_fun] is the only rule at a product type that can take a
    short spine, so those too have to be eta expanded, one argument at a time,
    until the spine is complete and [cd_Ind], [cd_Construct] or [cd_CoFix]
    applies.  That is NOT a new residue: it is
    goal 5's, recorded in section 6 as [cumul_Ind] at a type whose weak head
    normal form is a product, and the measure there is available (the remaining
    arity, read off the declaration).

    This lemma is UNCONDITIONAL: [hProdNe] above is [neutral_at_prod] of
    Conversion/Legacy/PCUICAlgoConvEta.v, whose header explains the measure that
    makes the eta recursion terminate.  That file carries the same corollary,
    [refl_at_prod_neutral_proved]. *)
```

</details>

<details>
<summary>Original line 1405: Product reflexivity recurses on the domain and codomain</summary>

```text
(** The [cd_Prod] branch, and it costs NOTHING the [cd_Sort] branch did not
    already cost.

    [cd_Prod] mirrors [type_Prod] premise for premise, so [prod_type] of
    Conversion/Legacy/PCUICWhnfTypeShape.v carries what the rule wants at the base of
    its chain and [prod_type_chain] hands it back: the two sorts, the
    [lift_typing] of the domain, the typing of the codomain in the extended
    context, and a [sort_chain] from [Sort.sort_of_product s1 s2] for the rest.
    So the universe bound is [hSortChain] again, at a different base sort,
    which is why that statement was generalised away from [Sort.super].

    The two comparison premises are reflexivity at the domain and at the
    codomain, both STRICT SUBTERMS of the subject, the second under the
    product's own binder, so they are the recursion and not a new assumption;
    the measure note above [AlgoReflStatement] covers passing under a binder. *)
```

</details>

<details>
<summary>Original line 1453: Fixpoint reflexivity uses recursive comparisons of declaration types and bodies, with bodies under the fixpoint …</summary>

```text
(* ========================================================================== *)
(** * Reflexivity at the NEUTRAL judgement                                    *)
(*                                                                            *)
(*  Three of the seven [cn_*] rules conclude at the DECLARATION's own type,    *)
(*  exactly where their [type_*] counterpart concludes, so they need the base  *)
(*  of the typing chain and nothing about its endpoint: no residue at all,     *)
(*  unlike [cd_Sort] and [cd_Prod], whose rules conclude at an arbitrary sort  *)
(*  under a bound.  [cn_Rel] is the fourth and is already discharged, by       *)
(*  [refl_at_tRel] below.                                                     *)
(*                                                                            *)
(*  The other three, [cn_App], [cn_Case] and [cn_Proj], are a different        *)
(*  species: each compares a SUBTERM at the [~W] layer, so each needs the      *)
(*  neutral recursion to return an inferred type and then needs that type      *)
(*  related to the one inversion gives, which is (O14).  See the note at the   *)
(*  end of this block.                                                        *)
(* ========================================================================== *)

(** Reflexivity of the mfixpoint comparison, from the two [All]s that
    [type_Fix] and [type_CoFix] already carry.  Both components are the
    recursion at a strict subterm, the body under the fixpoint's own context
    extension. *)
```

</details>

<details>
<summary>Original line 1572: Invert the algorithmic comparison of the head&#x27;s inferred type to expose a product</summary>

```text
(** [cn_App], given the neutral recursion.  The rule wants the head's inferred
    type exposed as a PRODUCT, and the argument compared at THAT product's
    domain rather than at the one inversion of [tApp] supplies.  Both come from
    [conv_check_tProd_inv] of Conversion/Legacy/PCUICAlgoConvProps.v, which is
    injectivity of [tProd] for the algorithmic comparison and is proved there
    outright, under no hypothesis at all.

    So this branch does not wait on injectivity of [tProd] for the
    SPECIFICATION, which is what [telescope_chain_app] carries and what the
    branch was recorded as blocked on.  The algorithmic relation is
    syntax-directed, so its own injectivity is free; what the inversion leaves
    is the [cd_PI] escape, and there the type index is a SORT, so
    [no_sort_at_sProp] closes it.

    The two disjuncts differ only in whether the inferred type is the very
    product inversion gave: if it is, the argument's reflexivity is already at
    the right domain; if it is another product, (O4) moves it there along the
    domain comparison the inversion returns, whose target is typed by (O3)
    composed with [cumulSpec0_typing]. *)
```

</details>

<details>
<summary>Original line 1634: Derive weak-head type classification from exclusions for constructors, lambdas, and cofixpoints</summary>

```text
(** [WhnfTypeShapeStatement] is NOT a new species of debt.
    Conversion/Legacy/PCUICWhnfTypeShape.v proves it, [whnf_type_shape], from three
    narrower statements: [no_ctor_spine_type_at_sort], which
    Conversion/PCUICTypeShape.v reduces to two statements about inductive
    arities and which [no_ctor_spine_type_at_sort_from_reach] of
    PCUICRecordEta.v derives from [arity_reach_not_sort];
    [no_lambda_at_sort]; and [no_cofix_spine_at_sort].  The last two are split
    there into a typing half, proved, and a conversion half,
    [no_prod_chain_to_sort] and [no_cofix_chain_to_sort], each saying only
    that no chain of [Cumul] steps takes the head's own type to a sort.  The
    primitive case needs nothing at all, [type_Prim] being commented out on
    this branch.  This definition is that three statement form; the section
    itself uses [hShape], which [whnf_type_shape_of_reach] builds from
    [hArityReach] and [hProdChain]. *)
```

</details>

<details>
<summary>Original line 1720: An assumption variable compares neutrally with itself using its typing premise, then injects into checking at it…</summary>

```text
(** The BASE CASE of the neutral half of reflexivity, and it CLOSES.

    The account of [AlgoReflStatement] at its definition in
    Conversion/Legacy/PCUICOpenStatements.v says that the branch where the subject is
    neutral wants reflexivity of the NEUTRAL judgement, by an induction
    structural on the [whne] derivation with a case per rule of [conv_ne].
    This is [cn_Rel], its base case, and it is free: [cn_Rel]
    takes the inferred type from a TYPING premise rather than from
    [nth_error Γ n] (see the note at the rule, and (O14)), so the very
    derivation that says [tRel n] is well typed is the neutral comparison of
    [tRel n] with itself, and [ne_to_check] then injects it at whatever type
    the variable has.

    So reflexivity at a VARIABLE is discharged, at ANY type, under the two
    hypotheses this section already takes for the six neutral cases of (O8)
    and nothing else.  The [whne] premise is not a restriction that can be
    dropped: a [tRel] bound to a BODY is not neutral, [wh_rel] unfolds it, and
    at such a variable reflexivity is the reduction case rather than this
    one. *)
```

</details>

<details>
<summary>Original line 1749: Opaque constants compare neutrally</summary>

```text
(** [cumul_Const], goal 8, at an OPAQUE constant.  A transparent one is not a
    neutral, [wh_delta] unfolds it, so that half of the rule is a reduction
    case and not this one; see section 6. *)
```

</details>

<details>
<summary>Original line 1817: Cofixpoints are weak-head values, so use [cd_CoFix] directly</summary>

```text
(** [cumul_CoFix], goal 16, CLOSED, and NOT through [ne_to_check].

    This is where [cd_CoFix] earns its place.  A bare cofixpoint is a VALUE
    and not a neutral, so the route [complete_Fix] takes is closed: none of
    [cd_ne], [cd_ne_type], [cd_ne_ind] accepts a [tCoFix] subject.  Without
    [cd_CoFix] no rule of the algorithm would relate two DISTINCT cofixpoints
    with convertible bodies at all: a cofixpoint spine never takes a strategy
    step, so [cc_red] cannot reduce either side away, and every other rule is
    at the wrong head or the wrong type.

    With the rule the case is the shape of [complete_Construct] instead:
    normalise the type, retype both cofixpoints along that reduction, and
    apply the rule at the normal form.  The two subjects are already weak head
    normal forms, [whnf_tCoFix], so the two term reductions of [cc_red] are
    reflexivities.  The rule's last two premises are what carry the
    re-indexing from [dtype decl] to the normal form [B], and the second of
    them IS the type's own reduction read as a conversion, [whred_algo]. *)
```

</details>

<details>
<summary>Original line 1946: Normalize both subjects for function eta, lifting their steps through the eta applications</summary>

```text
(** ** 5b. Eta, goal 28

    [cd_eta_fun] demands that both subjects be weak head normal forms, and
    [cumul_η_fun] carries no such premise, so the case has to normalise both
    sides and move the rule's eta premise along with them.  Moving it is what
    the one-sided strips above are for: the eta premise compares two
    APPLICATIONS of the lifted subjects, and a step of a subject becomes a
    step of the application by [wh_app], so the premise for the normal forms
    is the given premise with those steps peeled off. *)

(** One step, weakened by one assumption.  This is [whred1_rename] of
    Conversion/Legacy/PCUICAlgoConvRename.v at the one renaming that matters here,
    and it carries that lemma's premise, a TYPING of the subject. *)
```

</details>

<details>
<summary>Original line 2063: For record eta, the expected inductive type is already normal</summary>

```text
(** [cumul_η_record], goal 29.  The type is an applied inductive, hence
    already a weak head normal form, so [cc_red] only has to normalise the two
    subjects; the rest is the residue above and [cd_eta_record]. *)
```

</details>

<details>
<summary>Original line 2106: Normalize the projection scrutinees and inspect their weak-head comparison</summary>

```text
(* ========================================================================== *)
(** * 5d. Goal 14, [cumul_Proj]                                              *)
(*                                                                            *)
(*  The rule hands the scrutinee comparison at the CHECKING layer and         *)
(*  [cn_Proj] wants it at the NEUTRAL one.  Recovering it is NOT inversion,   *)
(*  and the tempting shortcut, that a checking comparison between two         *)
(*  neutrals yields a neutral one, is FALSE: two distinct variables of an     *)
(*  IRRELEVANT inductive type are related by [cd_PI] with no neutral          *)
(*  comparison between them at all.  What the case does instead is normalise  *)
(*  the two scrutinees and CASE on the resulting [conv_whnf] derivation.      *)
(*  The type is an applied inductive, which is already a weak head normal     *)
(*  form, so the checking derivation reduces only the two subjects, and five  *)
(*  of the eleven rules of [conv_whnf] can conclude at an applied inductive.  *)
(*  None of the five is a reflexivity rule, so this case does not depend on   *)
(*  reflexivity.                                                              *)
(*                                                                            *)
(*  - [cd_ne_ind], the branch [cn_Proj] was written for.  It does NOT hand    *)
(*    the comparison at the type wanted: the rule leaves the inferred type    *)
(*    [M] existential and unrelated to the conclusion type, deliberately (see *)
(*    its design note in Conversion/Legacy/PCUICAlgoConv.v), while [cn_Proj] reads   *)
(*    the instance and the parameters off the scrutinee's comparison.  This   *)
(*    is [NeutralIndTypeStatement] below.                                     *)
(*  - [cd_PI], the inductive type is irrelevant.  Whether the two             *)
(*    projections are still comparable turns on whether the PROJECTION's type *)
(*    is irrelevant too, which does not follow from anything here; that is    *)
(*    [ProjIrrelevantStatement] below, and with it [complete_PI] closes the   *)
(*    branch.                                                                 *)
(*  - [cd_eta_record], whose [Alli] of projection comparisons is exactly what *)
(*    this case wants, at the projection index in question.  It delivers them *)
(*    at the NORMAL FORM of the scrutinee while the conclusion type is built  *)
(*    from the scrutinee itself, so the branch closes modulo                  *)
(*    [ProjTypeRedStatement] below and (O4).                                  *)
(*  - [cd_Construct] and [cd_CoFix], where both projections are REDEXES,      *)
(*    by [wh_proj] and by [wh_cofix_proj].  [complete_Proj_step] does both,   *)
(*    modulo [ProjStepStatement] below.                                       *)
(*                                                                            *)
(*  The other six rules are ruled out by the shape of the type index alone:   *)
(*  [cd_ne] wants a NEUTRAL type and an applied inductive is a value;         *)
(*  [cd_ne_type], [cd_Sort], [cd_Prod] and [cd_Ind] conclude at a sort and    *)
(*  [cd_eta_fun] at a product.                                                *)
(* ========================================================================== *)

(** A [tProj] whose scrutinee is not neutral is not a weak head normal form:
    the only [whnf] rule that could take it is [whnf_ne], the value rules all
    having a canonical head. *)
```

</details>

<details>
<summary>Original line 2352: Split case completeness by whether both case terms are normal, both reduce, or only one reduces</summary>

```text
(* ========================================================================== *)
(** * 5e. Goal 13, [cumul_Case]                                              *)
(*                                                                            *)
(*  Same shape as section 5d at the scrutinee, and the same first move:       *)
(*  the conclusion type is normalised by [cc_red] on its own, the two         *)
(*  scrutinees are normalised, and [wh_case] carries their reductions under   *)
(*  the two case terms so that (O13) absorbs them.                            *)
(*                                                                            *)
(*  What is NOT the same is the split.  For a [tProj] the six rules of        *)
(*  [conv_whnf] that conclude at an applied inductive each said something     *)
(*  usable about the projection, so section 5d cases on the rule.  For a      *)
(*  [tCase] they do not: what the algorithm does next with [tCase ci p cn brs] *)
(*  depends on ONE thing, whether the scrutinee [cn] is neutral, since that   *)
(*  is exactly when the case term is itself a weak head normal form           *)
(*  ([whne_tCase] one way, [whnf_whne] and [whne_tCase_inv] the other).  So   *)
(*  the split here is on whether each of the two case terms is normal, which  *)
(*  [hWhnfOf] decides, and it has three outcomes, not six:                    *)
(*                                                                            *)
(*  - BOTH normal, so both scrutinees are neutral.  This is the branch        *)
(*    [cn_Case] was written for, and it is [CaseNeutralStatement] below.      *)
(*  - BOTH step, so each side is an iota redex or a cofix unfolding.  This is *)
(*    [CaseStepStatement] below; one step on each side is absorbed by         *)
(*    [cc_red_prepend], so no transitivity enters here either.                *)
(*  - MIXED, one normal and one stepping.  [conv_whnf_ind_mixed] below shows  *)
(*    this can only come from [cd_PI] or from [cd_eta_record]: every other    *)
(*    rule that concludes at an applied inductive either equates the two      *)
(*    normal forms, or carries neutrality of both, or gives both the same     *)
(*    canonical head.  It is [CaseMixedStatement] below.                      *)
(*                                                                            *)
(*  The five rules therefore map onto the three outcomes: [cd_ne_ind] is      *)
(*  always the first, [cd_Construct] and [cd_CoFix] always the second, and    *)
(*  only [cd_PI] and [cd_eta_record] can produce the third.                   *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 2620: The historical case-by-case completeness inventory is in [proof-commentary-legacy.md]</summary>

```text
(* ========================================================================== *)
(** * 6. What (O8) still costs                                                *)
(*                                                                            *)
(*  Case by case, grouped by what each needs.  Goal numbers are the case      *)
(*  numbers of [cumulSpec0_ind_all], in the order the constructors of         *)
(*  [cumulSpec0] are declared.                                                *)
(*                                                                            *)
(*  Per case:                                                                 *)
(*                                                                            *)
(*    goal  1  cumul_Trans      CLOSED, in AlgoConvTrans; see section 4      *)
(*    goal  2  cumul_Sym        NOT closed; (O5)                              *)
(*    goal  3  cumul_Refl       NOT closed; it IS [AlgoReflStatement]         *)
(*    goal  4  cumul_Cumul      closed, modulo (O4)                           *)
(*    goal  5  cumul_Ind        closed only when the declared ARITY is a sort *)
(*    goal  6  cumul_Construct  closed OUTRIGHT, modulo [AlgoReflStatement]   *)
(*    goal  7  cumul_Sort       closed OUTRIGHT                               *)
(*    goal  8  cumul_Const      closed, modulo [ConstBodyInstanceStatement]   *)
(*    goal  9  cumul_App        NOT closed                                    *)
(*    goal 10  cumul_Lambda     closed OUTRIGHT                               *)
(*    goal 11  cumul_Prod       closed OUTRIGHT                               *)
(*    goal 12  cumul_LetIn      closed, modulo [AlgoReflStatement] and        *)
(*                              [ConvCheckSubstLetStatement]                  *)
(*    goal 13  cumul_Case       NOT closed; reduced to three statements       *)
(*    goal 14  cumul_Proj       closed, modulo four statements; NOT modulo    *)
(*                              [AlgoReflStatement]                           *)
(*    goal 15  cumul_Fix        closed OUTRIGHT                               *)
(*    goal 16  cumul_CoFix      closed, modulo [AlgoReflStatement]            *)
(*    goal 17  cumul_beta       closed, modulo [AlgoReflStatement]            *)
(*    goal 18  cumul_zeta       closed, modulo [AlgoReflStatement]            *)
(*    goal 19  cumul_rel        closed, modulo [AlgoReflStatement]            *)
(*    goal 20  cumul_iota_rel   closed, modulo [AlgoReflStatement]            *)
(*    goal 21  cumul_iota_irrel NOT closed; not a strategy step               *)
(*    goal 22  cumul_fix        closed, modulo [AlgoReflStatement]            *)
(*    goal 23  cumul_cofix_case closed, modulo [AlgoReflStatement]            *)
(*    goal 24  cumul_cofix_proj closed, modulo [AlgoReflStatement]            *)
(*    goal 25  cumul_delta      closed, modulo [AlgoReflStatement]            *)
(*    goal 26  cumul_proj       closed, modulo [AlgoReflStatement]            *)
(*    goal 27  cumul_PI         closed OUTRIGHT                               *)
(*    goal 28  cumul_η_fun      closed OUTRIGHT                               *)
(*    goal 29  cumul_η_record   closed, modulo the converse of (O10)          *)
(*                                                                            *)
(*  'Modulo [AlgoReflStatement]' is read off the [Proof using] annotations    *)
(*  and not judged: [hRefl] is a section variable, so a proof that uses it    *)
(*  must declare it.  The nine reduction rules and goal 16 need it because    *)
(*  [whred1_algo] and [whred_algo] send both sides to a shared weak head      *)
(*  normal form and then have to close THERE; goal 12 needs it through        *)
(*  [cc_red_type_prepend], which steps the TYPE by the same argument; and     *)
(*  goal 6 needs it through [red_typed_to_whnf_algo], which steps the type in *)
(*  the same way to feed [cd_Construct]'s re-indexing premise.                *)
(*                                                                            *)
(*  - Goal 3, [cumul_Refl], is NOT a case that closes: it is                  *)
(*    [AlgoReflStatement] of section 0 verbatim (at [Cumul], that followed    *)
(*    by (O6)).  The recursion it stands for, its measure and, branch by      *)
(*    branch, what the branches cost are recorded at its definition in        *)
(*    Conversion/Legacy/PCUICOpenStatements.v; three of the branches are      *)
(*    discharged, at [refl_at_tRel], [refl_eta_lambda] and                    *)
(*    [refl_at_prod_neutral] of section 5.                                    *)
(*                                                                            *)
(*  - Goal 1, [cumul_Trans], is CLOSED.  Section 4 reduces it to             *)
(*    transitivity at the whnf layer alone; confluence is not needed and      *)
(*    neither is normalisation, see the header of section 4.  That whnf-layer *)
(*    statement is PROVED, as [conv_whnf_trans] of                            *)
(*    Conversion/Legacy/PCUICAlgoConvTrans.v, by a mutual induction over      *)
(*    [conv_mutrect] comparing two composable whnf derivations rule by rule,  *)
(*    which is the same shape as (O4) and (O5); the reduction itself,         *)
(*    [conv_check_trans], and goal 1, [complete_Trans], live at the end of    *)
(*    that file, where the statement is a theorem rather than a hypothesis.   *)
(*                                                                            *)
(*  - Goal 2, [cumul_Sym]: (O5), which needs nothing new but is held up by    *)
(*    the note below.                                                         *)
(*                                                                            *)
(*  - Goal 6, [cumul_Construct], is CLOSED.  The specification rule is bare,  *)
(*    so the case is the EMPTY spine instance of [cd_Construct]: [cs_nil],    *)
(*    no arguments to transport, and the rule's own re-indexing premise       *)
(*    carries the type from the constructor's declared type to its weak head  *)
(*    normal form.  Exhibiting that last comparison is what puts the case on  *)
(*    the reflexivity side of the split.                                      *)
(*                                                                            *)
(*  - Goal 5, [cumul_Ind], is the one case that is closed only in PART, and   *)
(*    the gap is stated rather than hidden.  The specification rule is bare,  *)
(*    so the type at which the two heads are compared is the declared ARITY,  *)
(*    while [cd_Ind] concludes at a sort.  So the case closes exactly when    *)
(*    the arity IS a sort, that is for an inductive with no parameters and    *)
(*    no indices.  For every other inductive completeness has to BUILD the    *)
(*    spine the rule does not carry.                                          *)
(*                                                                            *)
(*    The route is the eta recursion.  A [tInd] at a product type is a weak   *)
(*    head normal form that is neither a lambda nor a neutral,                *)
(*    and the escape is [cd_eta_fun], whose two subjects are required to be   *)
(*    weak head normal forms and NOT lambdas precisely so that eta expansion  *)
(*    can add one argument at a time until the spine is complete and [cd_Ind] *)
(*    applies at the arity's final sort.  The measure IS available and does   *)
(*    not need normalisation: the number of eta steps is the remaining arity, *)
(*    a natural number read off the declaration.  Contrast                    *)
(*    [NeutralAtProdStatement] of section 5, where the type is arbitrary and  *)
(*    no such number is available; see the note there.  Nothing is parked for *)
(*    this branch.                                                            *)
(*                                                                            *)
(*  - Goal 15, [cumul_Fix], is CLOSED.  It is the one congruence of this      *)
(*    group whose subject cannot be a redex: a BARE fixpoint has no           *)
(*    arguments, so the recursive one is never reached and                    *)
(*    [whne_tFix_short] or [whne_tFix_undef] always applies.  Its comparison  *)
(*    premise is a [cumul_mfixpoint] and not a comparison of a scrutinee, so  *)
(*    nothing has to be recovered at the neutral layer either.                *)
(*                                                                            *)
(*  - Goal 8, [cumul_Const], is CLOSED in both halves.  An opaque constant is *)
(*    neutral and goes through [ne_to_check]; a transparent one is not, since *)
(*    [wh_delta] unfolds it, so both sides take one strategy step and         *)
(*    [cc_red_prepend] reduces the case to the two instantiated bodies.  What *)
(*    is left there is [ConstBodyInstanceStatement], congruence of the        *)
(*    algorithm under universe instance substitution.                         *)
(*                                                                            *)
(*  - Goal 9, [cumul_App], has a subject that CAN be a redex, an application  *)
(*    whose head is a lambda, so it splits on whether the term is neutral or  *)
(*    steps.  The neutral branch is not free either, and this is worth        *)
(*    stating: [cn_App] wants its head compared at the NEUTRAL layer, while   *)
(*    the induction hypothesis supplies only a CHECKING comparison.           *)
(*    Recovering one from the other is not mere inversion: a checking         *)
(*    comparison between two neutrals can also come from [cd_PI],             *)
(*    [cd_eta_fun] or [cd_eta_record], and only the three [cd_ne]             *)
(*    rules hand back a [~W].  So it needs the neutral completeness of the    *)
(*    algorithm and not just a case split.  Sections 5d and 5e carry that     *)
(*    split out in full for the other two members of the group, goals 14 and  *)
(*    13, and no transitivity is needed in either: each branch               *)
(*    either closes outright or reduces both sides by the SAME number of      *)
(*    steps, which [cc_red_prepend] and (O13) absorb.                         *)
(*                                                                            *)
(*  - Goal 13, [cumul_Case], is REDUCED by section 5e to its NEUTRAL branch,  *)
(*    and is deliberately NOT counted as closed.  Two of its three branches   *)
(*    are discharged and the third is assumed whole, so calling it closed     *)
(*    would overstate what is there.  Down to three                           *)
(*    statements.  The split there is NOT the rule by rule one of section     *)
(*    5d: what the algorithm does next with a [tCase] depends only on         *)
(*    whether the scrutinee is neutral, since that is exactly when the case   *)
(*    term is itself a weak head normal form, so the outcomes are three, both *)
(*    sides normal ([CaseNeutralStatement], the branch [cn_Case] was written  *)
(*    for), both sides stepping ([CaseStepStatement], an iota redex or a      *)
(*    cofix unfolding on each side), and one of each ([CaseMixedStatement]).  *)
(*    [conv_whnf_ind_mixed] shows the third can only come from [cd_PI] or     *)
(*    [cd_eta_record], so the mixed residue is confined to proof irrelevance  *)
(*    and record eta.  The first of the three is the largest: [cn_Case] wants *)
(*    its four MIRROR premises at [p'], which [cumul_Case] does not carry,    *)
(*    the SWAPPED scrutinee premise, which is (O5) and which                  *)
(*    Conversion/Legacy/PCUICSymAudit.v audits as [CaseSymStatement], and the *)
(*    forward scrutinee premise at the type [cn_Case] pins, which is the      *)
(*    obstruction [NeutralIndTypeStatement] isolates in section 5d.  Since    *)
(*    [CaseNeutralStatement]'s conclusion IS this goal restricted to that     *)
(*    branch, it is a placeholder for the branch and not a reduction of it,   *)
(*    which is why the goal is not counted as closed.  The work in            *)
(*    section 5e is real, but it is the other two branches.                   *)
(*                                                                            *)
(*  - Goal 14, [cumul_Proj], is CLOSED by section 5d, down to four            *)
(*    statements, one per branch that does not close outright.  Read the      *)
(*    banner of that section for the case analysis, which is FIVE way; none   *)
(*    of the five branches is reflexivity, which is why this goal does not    *)
(*    depend on it.  In brief [cd_ne_ind] costs                               *)
(*    [NeutralIndTypeStatement] (the SHAPE of the inferred type of a neutral  *)
(*    comparison, [cd_ne_ind] leaving it existential; the retargeting one     *)
(*    would rather have is refuted at the statement), [cd_PI] costs           *)
(*    [ProjIrrelevantStatement] (the field type of an irrelevant record is    *)
(*    irrelevant, a property of the DECLARATION and not of conversion),       *)
(*    [cd_eta_record] costs [ProjTypeRedStatement] (stability of the          *)
(*    projection type under reduction of the scrutinee, which the two         *)
(*    stepping branches use as well), and [cd_Construct] and [cd_CoFix] cost  *)
(*    [ProjStepStatement], the constructor spine analysis in the first case   *)
(*    and a corecursive step in the second.                                   *)
(*                                                                            *)
(*  - Goal 16, [cumul_CoFix], is CLOSED, by [complete_CoFix], and it is the   *)
(*    one case in this group that does NOT go through [ne_to_check].  A bare  *)
(*    cofixpoint is a VALUE and not a neutral, [whne] having no [tCoFix]      *)
(*    rule, so none of the three [cd_ne] rules accepts it; the case is the    *)
(*    shape of [cumul_Construct] instead, at the rule [cd_CoFix] of           *)
(*    Conversion/Legacy/PCUICAlgoConv.v.  Without that rule NO rule of the algorithm *)
(*    would relate two distinct cofixpoints with convertible bodies and the   *)
(*    case would be blocked outright; the design note at [cd_CoFix] says why  *)
(*    the rule has the shape it has.  The rule's two                          *)
(*    re-indexing premises are what this case supplies: the typing of the     *)
(*    normalised type, and the type's own reduction read as a conversion by   *)
(*    [whred_algo].  No transitivity is used.                                 *)
(*                                                                            *)
(*  - Goal 10, [cumul_Lambda], is CLOSED by section 3d, and it is NOT one of  *)
(*    the six above.  Its conclusion is at a product type, where the only     *)
(*    rule of the algorithm is [cd_eta_fun], and that rule fits on the nose:  *)
(*    its two subjects are the two lambdas, which are already weak head       *)
(*    normal forms, and its premise compares the two eta expansions, which    *)
(*    are BETA REDEXES contracting to the two subjects of the induction       *)
(*    hypothesis.  One step on each side, absorbed by [cc_red_prepend],       *)
(*    closes it, so the case needs neither transitivity nor confluence.       *)
(*                                                                            *)
(*  - Goal 12, [cumul_LetIn], is closed by section 3d down to ONE hypothesis, *)
(*    [ConvCheckSubstLetStatement].  Both subjects zeta step and so does the  *)
(*    conclusion type [tLetIn na t ty codom], and [cc_red_prepend] together   *)
(*    with [cc_red_type_prepend] absorb all three steps, again with no        *)
(*    transitivity.  What is left is exactly the substitution congruence at a *)
(*    let binding: the induction hypothesis compares [u] and [u'] in          *)
(*    [Γ ,, vdef na t ty] and the goal compares [u {0 := t}] with             *)
(*    [u' {0 := t'}].  Conversion/Legacy/PCUICAlgoConvSubst.v is why that is parked  *)
(*    rather than proved: the algorithmic relation admits no structural       *)
(*    substitution lemma, since weak head normal forms are not stable under   *)
(*    substitution, and the route that file takes goes through the            *)
(*    declarative relation and back, the way back being (O8) itself.  See the *)
(*    comment on the statement for the instantiations tried against it.       *)
(*                                                                            *)
(*  - Goal 21, [cumul_iota_irrel]: the one reduction rule that is NOT a       *)
(*    strategy step.  [wh_iota_irrel] fires only on a CONSTRUCTOR spine,      *)
(*    while the specification rule fires on any scrutinee of irrelevant       *)
(*    inductive type.  When the scrutinee's weak head normal form is a        *)
(*    constructor spine the two differ only in that the strategy projects out *)
(*    of the normal form and the specification out of the original scrutinee, *)
(*    which is a congruence of [iota_red] under conversion of the projection  *)
(*    list; when it is a neutral, the case is genuinely stuck and this is the *)
(*    content of the irrelevant iota rule not being a strategy step.          *)
(*                                                                            *)
(*  - Goal 28, [cumul_η_fun], is CLOSED by section 5b.  [cd_eta_fun] demands  *)
(*    both subjects be weak head normal forms and the specification rule      *)
(*    carries no such premise, so the case normalises both sides and moves    *)
(*    the rule's eta premise along with them.  Moving it is what the          *)
(*    one-sided strips are for: the premise compares two APPLICATIONS of the  *)
(*    lifted subjects, a step of a subject becomes a step of the application  *)
(*    by [wh_app], and the premise for the normal forms is the given premise  *)
(*    with those steps peeled off.  No transitivity is used.                  *)
(*                                                                            *)
(*  - Goal 29, [cumul_η_record], is CLOSED by [complete_eta_record], down to  *)
(*    the CONVERSE of (O10), which (O10)'s own comment already names as what  *)
(*    the hard direction will need.  The residue carries the normalisation,   *)
(*    and it has to: the two rebuilt records are constructor spines, already  *)
(*    weak head normal and never stepping, so the peeling of section 5b       *)
(*    cannot move between the record built over a subject and the one built   *)
(*    over its normal form.  That passage is a congruence, not a reduction.   *)
(*                                                                            *)
(*  ** A dependency to untangle before the induction is assembled             *)
(*                                                                            *)
(*  (O5) assumes [hO8Ty], which is (O8) restricted to two types compared at a *)
(*  sort, and goal 2 of this induction needs (O5).  As                        *)
(*  stated the two are mutually dependent, since [hO8Ty] is quantified over   *)
(*  all derivations rather than over smaller ones.  It is not obviously       *)
(*  vicious: the reference stratifies type conversion below term conversion,  *)
(*  and an induction on the specification derivation would let (O5) appeal to *)
(*  (O8) at a strictly smaller derivation.  But the stratification has to be  *)
(*  made explicit before goal 2 can be closed, and it is recorded here rather *)
(*  than discovered later.                                                    *)
(* ========================================================================== *)
```

</details>

## PCUICAlgoConvTrans

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvTrans.v)

<details>
<summary>Original line 2: Conditional transitivity of legacy weak-head comparison by mutual induction on the left derivation</summary>

```text
(** * Transitivity of the algorithmic conversion at the whnf layer.

    [ConvWhnfTransStatement] of Conversion/Legacy/PCUICOpenStatements.v.
    Transitivity of the whole CHECKING layer reduces to this one statement:
    [cc_red] is the only rule of the checking layer, so two composable
    derivations reduce the SAME type and the SAME middle term to weak head
    normal form, and [whnf_unique] makes those normal forms equal.  No
    confluence and no normalisation enter the argument.  That reduction,
    [conv_check_trans], and goal 1 of (O8), [complete_Trans], are at the END
    of this file, over the theorem rather than over a hypothesis restating
    it.

    ** The shape of the proof

    One mutual induction over [conv_mutrect], on the LEFT derivation, casing
    on the right one.  The same shape as (O4) in
    Conversion/Legacy/PCUICAlgoConvType.v and (O5) in Conversion/Legacy/PCUICAlgoConvSym.v,
    and it has to run over all four judgements at once because [cd_ne],
    [cd_ne_type] and [cd_ne_ind] bottom out in the neutral layer.

    The motive at the two NEUTRAL layers is worth stating explicitly: the
    composite infers the LEFT derivation's type, unchanged.  That is what
    makes [cn_Rel], [cn_Const], [cn_Proj] and [cnw_red] go through with no
    residue at all, since each of them reads its inferred type off the left
    subject alone: [cn_Proj] infers [subst0 (c :: List.rev args) ...] where
    [c] is the LEFT scrutinee, [cn_Case] infers [mkApps ptm (indices ++ [c])]
    off the LEFT predicate, and the induction hypothesis at the head delivers
    exactly those.  An existential motive would not do: [cn_App] needs the
    composite head comparison to infer a PRODUCT before it can rebuild.

    ** What dispatches the eleven [conv_whnf] rules against each other

    Two things, and not the type index alone.  The type index kills most
    pairs: at a sort only [cd_Sort], [cd_Prod], [cd_Ind] and [cd_ne_type]
    apply, at a product only [cd_eta_fun], at an applied inductive only
    [cd_ne_ind] and [cd_eta_record].  The MIDDLE TERM kills the rest: it is
    the right subject of the left derivation and the left subject of the right
    one, and [cd_ne], [cd_ne_type] and [cd_ne_ind] demand that it be neutral
    while [cd_Sort], [cd_Prod], [cd_Ind] and [cd_Construct] make it a sort, a
    product, an inductive spine and a constructor spine respectively.  A
    neutral is none of those ([whne_not_whnf_former]), so those pairs collapse.
    [cd_Construct] is the one rule the type index does NOT dispatch, since it
    concludes at whatever type its premises give it; see below.

    [cd_PI] is the one rule that applies at any type and to any subject, and
    it collapses on its own: if either side is [cd_PI] the answer is [cd_PI],
    both endpoints being typed at the same irrelevant type.

    ** The overlap [cd_Construct] creates

    [cd_Construct] concludes at an ARBITRARY type index, read off its two
    typing premises, and NOT at an applied inductive, which is what its own
    comment in PCUICAlgoConv.v says it is for.  That is not a defect that can
    be repaired by restricting the index: a PARTIALLY applied constructor is a
    weak head normal form of PRODUCT type, so "the type index of [cd_Construct]
    is an applied inductive" is refutable outright.  Partially applied spines
    are reached through [cd_eta_fun] instead, and the price is paid here:
    [cd_Construct]
    overlaps [cd_eta_fun] at a product type and [cd_eta_record] at a record
    type, in both orders, and those four pairs are what [hConstructMid] below
    covers.

    Nothing in this file is [admit]ted.  What is not proved is a named
    hypothesis of the section, each one tied to the data of the rule pair it
    serves. *)
```

</details>

<details>
<summary>Original line 120: Dependencies for checking-layer soundness, used to recover declarative conversions during transitivity.</summary>

```text
(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/Legacy/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/Legacy/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  (O10)'s [ind_spine_inversion] and [record_eta_typing] are
    reconstructed from it, so neither of those is assumed, and the sort of a
    PROJECTION's instantiated type is
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/Legacy/PCUICAlgoConvSound.v. *)
```

</details>

<details>
<summary>Original line 162: Instantiate weak-head comparison soundness.</summary>

```text
(** [AlgoImpliesSpecWhnfStatement] of Conversion/Legacy/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
```

</details>

<details>
<summary>Original line 196: Align fixpoint declaration sorts and body contexts before composing their comparisons</summary>

```text
(** [cn_Fix] and [cn_CoFix], which share [cumul_mfixpoint].  The two clauses
    of that combinator are compared at data the LEFT mutual block owns, so two
    composable premises do NOT meet: the [dtype] clause of the left one is at
    a sort [s] chosen by its own existential and the right one at some other
    sort [s'], and the [dbody] clause of the left one lives in
    [Γ ,,, fix_context mfix] at [lift0 #|fix_context mfix| d.(dtype)] while the
    right one lives in [Γ ,,, fix_context mfix'] at the primed type.

    That mismatch, and nothing else, is what the two hypotheses below assert.
    Composing the definitions themselves is NOT assumed: it is done by the
    induction hypotheses [cn_Fix] and [cn_CoFix] already carry for their
    [cumul_mfixpoint] premise, read off the [All2_all] / [sigT_all] /
    [prod_all] parametricity shape by the [mfix_data] tactic and consumed by
    [cumul_mfixpoint_compose] below.  Assuming transitivity of
    [cumul_mfixpoint] outright would throw those induction hypotheses away,
    and is not needed. *)
```

</details>

<details>
<summary>Original line 776: Lift weak-head transitivity to checking</summary>

```text
(* ========================================================================== *)
(** * What transitivity at the whnf layer still costs                        *)
(*                                                                            *)
(*  Rule pair by rule pair, and the two standard inputs apart ([gaps] and     *)
(*  (O3) at the whnf layer, both of which (O4) already takes).                *)
(*                                                                            *)
(*  CLOSED, with nothing new:                                                 *)
(*                                                                            *)
(*   - [cc_red] against [cc_red], the whole checking layer.  Two applications *)
(*     of [red_typed_whnf_unique], one for the type and one for the middle    *)
(*     term; no confluence and no normalisation.                              *)
(*   - [cd_PI] against everything, on either side.                            *)
(*   - [cd_ne], [cd_ne_type], [cd_ne_ind] against themselves, by the neutral  *)
(*     layer's own induction hypothesis.                                      *)
(*   - [cd_eta_fun] against itself: the type index pins the binder, the       *)
(*     domain and the codomain, so the two body premises are literally in the *)
(*     same context at the same type and the induction hypothesis composes    *)
(*     them.                                                                  *)
(*   - [cd_eta_record] against ANYTHING, modulo [hEtaProjsMove]: the case      *)
(*     needs no analysis of the right derivation at all, because the rule's    *)
(*     [Alli] premise is indexed by the LEFT term.                            *)
(*   - [cd_Sort] against itself, by [compare_sort_trans]; the universe bound  *)
(*     of the composite is the right derivation's own.                        *)
(*   - [cn_Rel], [cn_Const], [cn_Proj] and [cnw_red], because the composite    *)
(*     infers the left derivation's type and each of those rules reads that    *)
(*     type off its left subject.  [cn_Const] additionally needs              *)
(*     [declared_constant] to be injective and the two instance comparisons    *)
(*     to compose.                                                            *)
(*   - [cd_Ind] and [cd_Construct] against themselves, modulo                 *)
(*     [hIndSpineTrans] and [hCtorSpineTrans]: the argument comparisons are   *)
(*     composed by their OWN induction hypotheses, and the only residue is    *)
(*     re-reading the second spine against the first's telescope.  Stating    *)
(*     that residue over a FREE list of argument types to align does not      *)
(*     become provable; the comment on the two statements in                  *)
(*     Conversion/Legacy/PCUICOpenStatements.v says why.                      *)
(*   - [cn_App], modulo [hAppArg]: likewise, the head is composed by its own   *)
(*     induction hypothesis and the only residue is the argument's type index. *)
(*                                                                            *)
(*  OPEN, and each one a named hypothesis above:                              *)
(*                                                                            *)
(*   - [cd_Prod] against itself ([hProdTrans]): (O12) plus a sort             *)
(*     re-indexing.                                                           *)
(*   - the four [cd_Construct] overlaps at a product and at a record type      *)
(*     ([hConstructMid]).                                                     *)
(*   - [cd_ne_ind] against [cd_eta_record] ([hNeEtaRecord]).                   *)
(*   - [cn_Case] against itself ([hCaseTrans]).                               *)
(*   - [cn_Fix] and [cn_CoFix], at [cumul_mfixpoint]: the two ALIGNMENTS       *)
(*     [hMfixSortAlign] and [hMfixBodyAlign], the composition itself being     *)
(*     done by the rule's own induction hypotheses in                          *)
(*     [cumul_mfixpoint_compose].                                              *)
(*                                                                            *)
(*  [hCaseTrans] is the ONLY hypothesis of this file that discards the        *)
(*  induction hypotheses its rule carries.  Demoting it to alignments, as     *)
(*  [hMfixSortAlign] and [hMfixBodyAlign] are, fails on four of the eleven    *)
(*  premises of [cn_Case]: the three typing premises at the third             *)
(*  predicate, which sit at the RIGHT derivation's sort, and the mirror       *)
(*  scrutinee premise, which is transitivity at the [~down] layer and not a   *)
(*  re-indexing of anything.                                                  *)
(*  None of these residues entails the theorem, and none of them is assumed   *)
(*  by (O4) or (O5) in the other direction: (O4) takes [hProjIndices], (O5)   *)
(*  takes [hProjTy], [hConstSym], [hCaseTy] and [hCaseCtx], and none of       *)
(*  those is transitivity.                                                    *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * Transitivity of the CHECKING layer, and goal 1 of (O8)                  *)
(*                                                                            *)
(*  Both are over [conv_whnf_trans] above rather than over a hypothesis       *)
(*  restating [ConvWhnfTransStatement], so goal 1 of (O8) is CLOSED here      *)
(*  rather than conditionally closed.                                         *)
(*                                                                            *)
(*  The argument is the reason the deterministic strategy was worth having.    *)
(*  [cc_red] is the only rule of the checking layer, so two composable         *)
(*  derivations both reduce the SAME type and the SAME middle term to weak     *)
(*  head normal form.  [whnf_unique], which rests on [whred1_det] alone, says  *)
(*  those normal forms are equal.  So the two derivations meet, and            *)
(*  transitivity of the checking layer follows from transitivity at the whnf   *)
(*  layer, with no confluence and no normalisation anywhere in it.  It is a    *)
(*  SECOND route to [conv_check_trans_direct]'s statement, which comes        *)
(*  straight out of [conv_trans_all]; both are kept, since the two say        *)
(*  different things about what transitivity costs.                           *)
(* ========================================================================== *)

(** Transitivity of the checking layer, from transitivity at the whnf layer.
    The whole content is the two applications of [whnf_unique]: one pins the
    type both derivations normalise to, the other pins the normal form of the
    middle term. *)
```

</details>

## PCUICAlgoConvLegacyIncomplete

[Current source](pcuic/theories/Conversion/Legacy/PCUICAlgoConvLegacyIncomplete.v)

<details>
<summary>Original line 2: Counterexample interface for legacy completeness at blocked irrelevant matches</summary>

```text
(** * The legacy algorithmic conversion is incomplete at blocked irrelevant matches

    [PCUICNormalLegacy.whne] classifies two kinds of match on an IRRELEVANT
    inductive as neutral: [whne_tCase_irrel], a singleton match whose deep
    type test fails, and [whne_tCase_empty], a match on an empty inductive.
    The neutral layer [conv_ne] of PCUICAlgoConv.v has no rule for either:
    its only match rule, [cn_Case], demands [inductive_relevance = Relevant].

    So such a match is not related to ITSELF at a type that leaves the whnf
    layer no escape, that is a relevant type in weak head normal form which is
    neither a product ([cd_eta_fun]) nor an applied inductive
    ([cd_eta_record], [cd_ne_ind]).  A type variable is the typical case:
    [cast (h : A = B) a : B], with [h] a variable and [A], [B] distinct
    variables, is a singleton match on an irrelevant equality whose return
    type and branch type differ, hence blocked, at the relevant neutral type
    [B].  [cumul_Refl] relates it to itself, so [SpecImpliesAlgoStatement]
    fails there.

    [legacy_algo_no_self_comparison] below is the machine checked core: no
    algorithmic derivation relates such a match to itself.  The hybrid
    relation of PCUICAlgoConvHybrid.v repairs exactly this with
    [hcn_Case_irrel], which is why completeness is pursued there. *)
```

</details>

## PCUICSymAudit

[Current source](pcuic/theories/Conversion/Legacy/PCUICSymAudit.v)

<details>
<summary>Original line 2: Audit constant and case symmetry obligations</summary>

```text
(** * An audit of (O5) at [cn_Const] and at [cn_Case].

    Two questions are asked of a statement that parks a whole inference rule
    of the neutral layer, "stated as exactly the motive at that head former":
    is it FALSE, and does stating it on the BARE derivation discard the
    induction hypothesis that case needs?  The second is a real defect and not
    a build failure: a statement on the bare derivation has none of the
    induction hypotheses, so discharging it at its stated type proves symmetry
    from symmetry.  [cn_Fix] and [cn_CoFix] have it, and
    Conversion/Legacy/PCUICAlgoConvSymFix.v is how it is avoided there.

    ** What the audit establishes

    [hConstSym] is SOUND.  It is EQUIVALENT, over the rule's own premises, to
    a universe instance congruence for the algorithmic relation at the
    constant's type, [const_univ_congr] below, and that statement mentions no
    symmetry at all: [hConstSym_of_const_univ_congr] and
    [const_univ_congr_of_hConstSym] prove the two directions.  Correspondingly
    the [cn_Const] case of [conv_sym_all] binds NO induction hypothesis, the
    rule having no conversion premise, so nothing is discarded there.  It is
    also satisfiable.  [hConstSym_of_monomorphic] of
    Conversion/Legacy/PCUICAlgoConvSym.v proves it outright, with no circular
    assumption, for every [Σ] whose declared constants are universe
    monomorphic; and [hConstSym_of_completeness] here proves it in general
    from COMPLETENESS of the checking layer at a type comparison, the converse
    of (O3), by way of the specification-level congruence
    [typing_univ_instance_congr_decl] of Typing/PCUICUnivInstanceCongr.v and
    [weakening_conv_check_0] of Conversion/Legacy/PCUICAlgoConvRename.v.  So the debt
    [hConstSym] carries is completeness, and completeness is not symmetry.

    At [cn_Case], parking a single hypothesis at the motive would be CIRCULAR.
    [CaseSymStatement] below is that shape, and it is assumed nowhere.

    - It discards three induction hypotheses.  The [cn_Case] case of
      [conv_sym_all] binds [IHp], [IHc] and [IHbrs]; a hypothesis applied to a
      REBUILT [cn_Case] throws all three away, and then has to produce exactly
      what they supply.  [hCaseSym_entails_predicate_swap],
      [hCaseSym_entails_branches_swap] and [hCaseSym_entails_scrutinee_swap]
      derive, from [CaseSymStatement] and the rule's premises alone, the
      SWAPPED comparison of the predicate, of the branches and of the
      scrutinee.  The predicate and branch swaps are not consequences of the
      premises, so discharging [CaseSymStatement] at its stated type is
      discharging symmetry from symmetry, as at [cn_Fix].

    - The scrutinee is the one the rule pays for explicitly.  The swapped
      rule's scrutinee premise must read [c' ~W[Conv] c] at the [p'] spine,
      and [IHc] delivers the swapped comparison at whatever type IT infers, so
      identifying the two is not something symmetry at the subterms gives.  Of
      the rule's premises only the scrutinee one mentions both the scrutinee
      and the indices, so without a mirror of it nothing would tie [indices']
      to [c'].  [cn_Case] carries that mirror as a premise of its own, and
      [hCaseSym_entails_scrutinee_swap] is the machine checked form of what a
      single parked hypothesis would be assuming instead.

    - The usable form is [cn_Case_sym]: it takes the premises of [cn_Case]
      plus [case_swap_data], concludes the motive, and assumes NO symmetry.
      [case_swap_data] holds exactly what the three induction hypotheses give,
      in the LEFT-hand contexts, together with the two context moves and the
      rule's scrutinee mirror, which are structural residuals and not
      symmetry.  This is the [cn_Fix_sym] arrangement of
      Conversion/Legacy/PCUICAlgoConvSymFix.v, transposed, and it is what the
      [cn_Case] case of Conversion/Legacy/PCUICAlgoConvSym.v calls.

    ** What is NOT settled here

    Neither statement is refuted.  For [hConstSym] that is decisive: the
    equivalence above turns it into a congruence statement that is proved at
    the specification level and follows here from completeness.  For
    [CaseSymStatement] it is not: refuting it would mean exhibiting a
    [cn_Case] derivation with no swap at all, which needs a complete inductive
    declaration. *)
```

</details>

<details>
<summary>Original line 100: The constant-symmetry obligation reduces to algorithmic congruence of the declared type under two universe insta…</summary>

```text
(* ========================================================================== *)
(** * [hConstSym]                                                             *)
(* ========================================================================== *)

(** The parked hypothesis is [ConstSymStatement] of
    Conversion/Legacy/PCUICOpenStatements.v, stated there once and assumed by
    Conversion/Legacy/PCUICAlgoConvSym.v as [hConstSym]. *)

(** The residual the header of Conversion/Legacy/PCUICAlgoConvSym.v names: a universe
    instance congruence for the ALGORITHMIC relation, at the type of a
    declared constant.  It mentions no symmetry and no comparison of any
    subterm of [tConst c u], there being none. *)
```

</details>

<details>
<summary>Original line 239: Inversion returns the predicate, scrutinee, and branch comparisons in their original directions</summary>

```text
(** Inverting [cn_Case] returns its premises and nothing else.  Read against
    [cn_Const_inv] above, this is the whole difference between the two
    statements: three of the premises returned here, the [cumul_predicate],
    the scrutinee comparison and the [cumul_branches], are derivations of the
    very judgements (O5) is about, and the swapped rule needs them the OTHER
    way round.  Inversion does not supply that; the induction hypothesis
    does, and the parked form discards it. *)
```

</details>

<details>
<summary>Original line 316: The mirror scrutinee premise ties the right indices to the right scrutinee</summary>

```text
(** The scrutinee, and why [cn_Case] carries a scrutinee MIRROR premise.

    The swapped rule's scrutinee premise must read [c' ~W[Conv] c] at the [p']
    spine, and [IHc] delivers the swapped comparison at whatever type IT
    infers, so identifying the two is not something symmetry at the subterms
    gives.  Of the rule's premises only the scrutinee one mentions both the
    scrutinee and the indices, so without a mirror of it nothing would tie
    [indices'] to [c'].  The rule carries that mirror, and this lemma is the
    machine checked form of what a single parked hypothesis would be assuming
    instead: from [CaseSymStatement] alone it yields some [indices''] carrying
    the [p'] side conditions and the swapped scrutinee at the corresponding
    spine. *)
```

</details>

## PCUICNoBlock

[Current source](pcuic/theories/Conversion/Legacy/PCUICNoBlock.v)

<details>
<summary>Original line 2: Typing analysis of blocked eliminations</summary>

```text
(** * What typing contributes to progress: the blocked shapes.

    Conversion/Legacy/PCUICWhnfProgress.v proves progress for the deterministic weak
    head strategy with NO typing, so its conclusion has a third outcome
    besides "is a weak head normal form" and "steps": [whblocked], an
    eliminator sitting on a value it cannot consume.  This file is the typing
    side of that theorem.

    ** [NoBlockStatement] is REFUTABLE and must not be assumed

    The statement

      [forall Γ t A, Σ ;;; Γ |- t : A -> whblocked Γ t -> False]

    is FALSE, and section 7 derives [False] from it at any environment with an
    inductive type with a constructor.  [whblocked] is a purely
    syntactic classification with no premise saying that the term does not
    step, and its [whb_case], [whb_proj] and [whb_fix] leaves therefore hold
    at GENUINE REDEXES.  [tCase ci p (mkApps (tConstruct ind k u) args) brs] is
    blocked by [whb_case] whatever its typing, since a constructor application
    is a weak head normal form and is not neutral.  So the statement says that
    no well typed iota redex exists, which is what
    [no_block_refutes_iota] (and [no_block_refutes_proj],
    [no_block_refutes_cofix]) exhibits: the refutation needs no counter-model,
    only the two classification lemmas of Conversion/Legacy/PCUICNormalLegacy.v.

    What is true, and what a use of that statement actually needs, is that a
    well typed blocked term STEPS, or is a normal form after all.  That is
    [whblocked_typed] below, and [red_typed_to_whnf_whnf] is [whnf_of] itself:
    iterating the strategy from a well typed term reaches a weak head normal
    form, the blocked outcome having been consumed by the extra step rather
    than contradicted.  Conversion/Legacy/PCUICAlgoConvSym.v takes the five residues
    of this file and gets [whnf_of] proved.

    ** An irrelevant scrutinee

    "A well typed blocked term steps" needs a strategy step at a match on a
    constructor application of IRRELEVANT type: [wh_iota] fires only at a
    scrutinee whose type is RELEVANT, and such a [tCase] is not a weak head
    normal form either.  The step is [wh_iota_irrel], the
    restriction of [PCUICReduction.red_iota_irrel] to a constructor spine,
    because such a match genuinely has to compute.  It is not
    subsumed by putting proof irrelevance at the comparison layer in
    [cd_PI]: [cd_PI] asks the type of the COMPARISON to be
    irrelevant and [cumul_iota_irrel] asks the type of the SCRUTINEE to be,
    and the match itself may well be relevant.  See the header of
    Conversion/Legacy/PCUICNormalLegacy.v.

    At the [tProj] the question does not arise: [wh_proj] carries no relevance
    premise, so a well typed projection on a constructor spine fires whatever
    the record's relevance.

    At the FIXPOINT there is a shape that does not step and IS
    classified: [wh_fix] asks for a relevant structural argument, and
    [whne_tFix_irrel] makes a fixpoint whose structural argument is a normal
    form of irrelevant type neutral.  So the conclusion of [whblocked_typed]
    is "steps, or is one of those stuck fixpoints", [irrel_block] being that
    shape, closed under the same four congruences as [whblocked]; and
    [irrel_block_whnf] collapses it into [whnf], which is what the
    normalisation loop wants.

    ** What is proved and what is parked

    Proved outright, with no hypothesis beyond [wf Σ]:

    - the [tPrim] cases everywhere: [type_Prim] is COMMENTED OUT in
      PCUICTyping.v on this branch, so no rule concludes at a [tPrim] subject
      and [no_typing_tPrim] closes them;
    - the [tCoFix] scrutinee of a [tCase] and of a [tProj]: [wh_cofix_case]
      and [wh_cofix_proj] fire, their only side condition being that the
      cofixpoint unfolds, which inversion of [type_CoFix] gives;
    - all four congruence leaves of [whblocked], by inversion of typing at the
      surrounding eliminator;
    - the plumbing: inversion of [type_App], the spine of an applied head, and
      inversion of [type_CoFix], each in the retyping-function style of
      PCUICIotaTyping.v.

    Parked, as named [Context] hypotheses of the main section, in the style of
    Conversion/Legacy/PCUICAlgoConvType.v:

    - [no_type_former_at_prod] and [no_junk_at_ind]: the ill typed shapes.
      Both are inversion of the TYPED conversion, which is the branch's
      standing gap (see the parked [ind_arity_upto_not_sort] and
      [ind_arity_upto_tProd_inv] of Conversion/PCUICTypeShape.v).  The first
      says a sort and a product are not functions, and is used at those two
      shapes only; the second says a sort, a product, a lambda and an
      inductive application are not elements of an inductive type, and is
      used at those four.

      Both are now settled in PCUICInjectivity.v, over the injectivity of the
      type constructors (Property 1 of Meven Lennon-Bertrand, FSCD 2025).
      The first is PROVED, as [no_type_former_at_prod_of_inj].  The second is
      FALSE as stated: [ind_junk] reads the HEAD of its subject, so it holds
      of [tApp (tLambda na A b) a], and a beta redex is well typed at an
      inductive type in any environment that declares one.  What is proved
      there is the REPAIR, [no_junk_at_whnf_ind], which adds the premise
      [whnf Sigma Gamma t]; nothing is lost, since the four shapes this file
      applies the statement at are all weak head normal forms.
    - [case_ctor_fires], [proj_ctor_fires], [fix_fires]: the redex leaves.
      These are the canonicity-flavoured residue the header of
      Conversion/Legacy/PCUICWhnfProgress.v announces.  [case_ctor_fires] and
      [proj_ctor_fires] carry the side conditions of [wh_iota], of
      [wh_iota_irrel] and of [wh_proj], which upstream come out of
      [PCUICInductiveInversion.Construct_Ind_ind_eq] (the constructor's
      inductive is the eliminated one and its spine has the arity of the
      branch context); [fix_fires] additionally needs that the structural
      argument of a well typed fixpoint has an inductive type, which is
      [wf_fixpoint] plus injectivity of [tProd].  Only [fix_fires] carries the
      irrelevant escape, which is what makes it TRUE as stated; the other two
      need none.

    Nothing is admitted and this file declares no axiom. *)
```

</details>

<details>
<summary>Original line 244: Track fixpoints whose recursive declaration is irrelevant</summary>

```text
(* ========================================================================== *)
(** * 3. The blocked shapes that carry no step                                *)
(* ========================================================================== *)

(** The ONE leaf that a well typed blocked term can still be: a fixpoint whose
    recursive DECLARATION is irrelevant.  [wh_fix] and [wh_fix_arg] both
    select at [Some Relevant], so neither fires; and unlike the [tCase] and
    the [tProj] leaves this one is already classified, by [whne_tFix_irrel],
    which selects at [Some Irrelevant].  Nothing about the argument enters:
    the selector reads the fixpoint's declared telescope.

    There is no [tCase] or [tProj] leaf: a well typed [tCase] on a constructor
    spine steps whatever the relevance of the scrutinee's type, by [wh_iota]
    or by [wh_iota_irrel], and at a [tProj] the question does not arise,
    [wh_proj] carrying no relevance premise at all.  See the header of
    Conversion/Legacy/PCUICNormalLegacy.v.

    Closed under the four congruences of [whblocked], so that the theorem can
    be proved by a plain induction on [whblocked]. *)
```

</details>

<details>
<summary>Original line 415: Constructor-case progress requires identifying the constructor with the eliminated inductive and matching its ar…</summary>

```text
(** ** The three redex shapes.

    A constructor at the eliminee of a [tCase] or a [tProj], and a value at
    the structural argument of a fixpoint.  These are the canonicity-flavoured
    residue: the term IS a redex, and what is missing is the side conditions
    that let it fire.  Each is stated with the irrelevant escape of section 3,
    so that each is true as it stands. *)

(** Iota.  Missing: that the constructor is one of the eliminated inductive's
    (so that [nth_error brs k] is a branch) and that its spine has the arity
    the branch context expects, both from upstream's [Construct_Ind_ind_eq];
    and the dichotomy relevant/irrelevant on the scrutinee's type, which is
    validity plus the fact that a sort is one or the other.

    No irrelevant escape: whichever side of the dichotomy the scrutinee's type
    falls on, the match steps, by [wh_iota] or by [wh_iota_irrel].  On the
    irrelevant side the side conditions are different ones, the single
    constructor of the eliminated inductive and the branch-type conversion
    [wh_iota_irrel] carries, but they are of the same kind: what an inversion
    of the [tCase]'s typing supplies. *)
```

</details>

<details>
<summary>Original line 449: Fixpoint progress needs the recursive argument&#x27;s inductive type and the declaration&#x27;s relevance selector</summary>

```text
(** The fixpoint.  Missing: that the structural argument of a well typed
    fixpoint spine has an INDUCTIVE type, which is [wf_fixpoint] read through
    the spine and needs injectivity of [tProd]; with that, section 2 leaves
    only a constructor application, which is [isConstruct_app], and the
    relevance premise of [wh_fix] is again the dichotomy on its type. *)
```

</details>

<details>
<summary>Original line 462: A well-typed fixpoint&#x27;s recursive-argument selector is defined</summary>

```text
(** The selector is DEFINED on a well typed fixpoint application: the
    recursive argument's declared type is an applied inductive, which is
    [wf_fixpoint] read through the spine, so [fix_relevance] is not [None].
    This is what refutes [whb_fix_norel], the leaf progress reports when it
    cannot tell.  It is the same content as [fix_arg_ind_type], read at the
    DECLARED inductive rather than at a type the argument happens to have.

    PROVED, as [fix_relevance_defined_closed] in section 18 of
    PCUICInjectivity.v, from the injectivity of the type constructors and the
    global residues that file carries. *)
```

</details>

<details>
<summary>Original line 564: A well-typed blocked term steps or belongs to the classified irrelevant-fixpoint closure.</summary>

```text
(** The theorem.  A well typed blocked term steps, unless it is one of the
    irrelevant eliminations of section 3. *)
```

</details>

<details>
<summary>Original line 696: Typed weak-head normalization for the conversion checker, using the progress theorem rather than blanket exclusi…</summary>

```text
(** The statement Conversion/Legacy/PCUICAlgoConvSym.v calls [whnf_of], verbatim.
    Deriving it from [NoBlockStatement] instead is not an option: that
    statement is refutable, see section 7. *)
```

</details>

<details>
<summary>Original line 710: Refute blanket exclusion of [whblocked] by its iota, projection, and cofixpoint redex instances.</summary>

```text
(* ========================================================================== *)
(** * 7. [NoBlockStatement] refutes the redexes                               *)
(*                                                                            *)
(*  Nothing above is used here.  These three are the reason the conclusion of  *)
(*  section 5 is not [False]: [NoBlockStatement] makes every well typed iota   *)
(*  redex, projection redex and cofixpoint elimination disappear, so it        *)
(*  cannot be proved for any environment that has an inductive type with a     *)
(*  constructor.                                                               *)
(* ========================================================================== *)
```

</details>

## PCUICNormalBridge

[Current source](pcuic/theories/Conversion/Legacy/PCUICNormalBridge.v)

<details>
<summary>Original line 2: The active and legacy weak-head relations coincide rule by rule, yielding unconditional translations of reductio…</summary>

```text
(** * The active and legacy weak-head presentations COINCIDE

    On the weak head fragment the two presentations are now the same relation,
    rule for rule and premise for premise, and the correspondence holds with
    NO hypothesis on either side.  [whred1] has fourteen rules on each side,
    [whne] eleven and [whnf] seven, in the same order, so both inclusions are
    one induction whose every case is [econstructor; eauto].

    Getting there took three corrections to PCUICNormalLegacy.v, each of them
    a place where the legacy presentation said something the active one does
    not.

    - RELEVANCE.  The legacy rules decided it semantically, from a sorting of
      some type the rule chose; they now decide it operationally, off the
      declaration.  [wh_iota] dropped its [is_relevant] certificate, [wh_fix]
      and [wh_fix_arg] gained [fix_relevance _ _ = Some Relevant], and
      [whne_tFix_irrel] replaced a normal form premise and two typing premises
      by [fix_relevance _ _ = Some Irrelevant].
    - TYPING CERTIFICATES.  [dn_cofix_case], [dn_fix_arg], [dn_case] and
      [dn_whne_case] record a typing of the subterm they walk into;
      [wh_cofix_case], [wh_fix_arg], [wh_case] and [whne_tCase] now do too.
      That is what makes the LEGACY TO ACTIVE direction hold with no typing
      hypothesis on the subject, and it is why progress
      ([PCUICWhnfProgress.whnf_or_step]) is now stated on a well typed term.
    - THE FIVE ILL TYPED SHAPES.  Legacy [whne] also classified a free
      variable, a [tVar], a [tEvar] and an undeclared constant, and legacy
      [whnf] also classified a [tPrim].  PCUICNormal.v has none of them, and
      none of them is well typed, so they are gone and progress rules them out
      by inversion of typing instead.

    What is NOT claimed is an embedding of the normalization assumptions:
    [DeepNormalizationIn] supplies active typed normalization certificates and
    the legacy accessibility assumption concerns a different relation.
    Nothing is admitted and this file declares no axiom. *)
```

</details>

## PCUICSubstAudit

[Current source](pcuic/theories/Conversion/Legacy/PCUICSubstAudit.v)

<details>
<summary>Original line 2: Audit substitution obligations for scoping errors and discarded induction hypotheses</summary>

```text
(** * An audit of four shapes a SUBSTITUTION residue could take.

    An open hypothesis can be wrong in two ways that the build never notices:
    it can be FALSE ([NoBlockStatement], refuted in Conversion/Legacy/PCUICNoBlock.v
    from the hypothesis alone), and it can be stated in a form that DISCARDS
    the induction hypothesis its case needs, so that discharging it proves the
    theorem from itself (the defect repaired for the [cn_Fix] and [cn_CoFix]
    cases in Conversion/Legacy/PCUICAlgoConvSymFix.v).

    This file runs both tests against the four shapes that the substitution
    congruence residues of (O4) and (O5) could have taken: one at
    [cd_eta_record] for (O4), and three at [cn_App], [cn_Proj] and
    [cd_eta_record] for (O5).  None of the four is assumed anywhere: the
    statements below are the record of what is REFUTABLE, and the repaired
    forms proved here are what Conversion/Legacy/PCUICAlgoConvType.v and
    Conversion/Legacy/PCUICAlgoConvSym.v use, both importing this file for them.

    ** Summary of the findings

    - [ProjTypesStatement] is REFUTABLE, by [proj_types_refutes] below, and it
      ALSO discards the induction hypothesis of the case it would serve.  Both
      defects have the same cause: the statement quantifies over [args'],
      [univ'] and the whole projection body [pd] with NO premise relating them
      to [args] and [univ], so it is not the motive at that premise (the
      motive carries the comparison of the two type indices) but an
      unconditional retyping.  Instantiated at [pd.(proj_type) := tRel 1],
      [args := [X]] and [args' := [tRel #|Γ|]] it moves any projection
      comparison to an index that is not even closed in its own context, which
      [conv_check]'s only rule contradicts.  So that shape says that NO two
      projections of the same projection name are ever compared at the
      checking layer, and hence that no [cd_eta_record] derivation exists for
      a record with at least one
      projection ([proj_types_kills_eta_record]).  (O4) escapes it by closing
      the [cd_eta_record] case inside the induction, from its own induction
      hypothesis and [alli_proj_types_move] below.

    - [ProjTyStatement] is REFUTABLE, by [proj_ty_refutes], for the same
      reason at one remove: its projection body [pd] is universally quantified
      and appears in the CONCLUSION only, so taking [pd.(proj_type)] to be
      [tRel (#|c :: rev args| + #|Γ|)] makes the conclusion compare a term that
      is not closed in [Γ].  Its two premises are jointly satisfiable in any
      environment with an inductive type and a variable, which is exactly the
      situation at [cn_Proj], and [proj_ty_refutes_from_data] builds them: a
      variable whose type has a weak head normal form gives the first and the
      inductive type itself
      gives the second.  The defect is in the STATEMENT alone; the call site
      is sound, [IHc] supplying the type comparison the hypothesis is applied
      to with nothing dropped.  [ProjTySafeStatement] is the shape that
      escapes the refutation, by tying the projection body to both
      substitutions through [subslet]s over one context.

    - [AppTyStatement] is SOUND, and better: it is DERIVABLE.
      [app_ty_derivable] proves it outright from [wf Σ], the validity residue,
      (O3) at the checking layer, (O8) restricted to types, and
      [no_sort_at_sProp].  It is therefore not an open statement at all, only
      an unstated appeal to [conv_check_subst0_sort] of
      Conversion/Legacy/PCUICAlgoConvSubst.v.  Its call site discards no induction
      hypothesis: both [IHt] and [IHa] are used.

    - [EtaRecordSymStatement] is NOT refutable, and its call site does NOT
      discard an induction hypothesis (it is applied to [X eq_refl], the
      swapped comparison the induction hands over).  But it is not derivable as
      stated either: its two type indices differ by the head of a
      substitution, [t] against [u], and nothing in its premises relates [t]
      to [u].  What saves it from refutation is that both [t] and [u] occur in
      the SUBJECTS of its premise, so the premise cannot be met at an
      unrelated pair without inversion of typing; the missing link is smuggled
      in semantically rather than carried.  [eta_record_sym_usable] is the
      form that carries it: with [t ≤A[Conv] u] at the record type added as a
      premise, the statement follows from (O4), (O3) and (O8) restricted to
      types, and [eta_record_conv_check] shows that this premise is available
      at the call site, being [cd_eta_record] rebuilt from the case's own
      hypotheses.

    ** What each replacement costs

    Nothing that is not already recorded.  [app_ty_derivable] and
    [eta_record_sym_usable] rest on (O3), (O8) restricted to types and (O4);
    [alli_proj_types_move] closes the [cd_eta_record] case from its own
    induction hypothesis plus a comparison of the two type indices, which is
    (O15) of Conversion/Legacy/PCUICAlgoConvSubst.v; and [proj_ty_safe_of_O15] shows
    the repaired projection statement is (O15) followed by (O8) at a sort.  No
    new open statement is introduced by this file. *)
```

</details>

<details>
<summary>Original line 367: Construct witnesses for the audited premises using variables and a declared inductive</summary>

```text
(** ** The premises are met in any environment with an inductive type

    A refutation is only as good as the premises it consumes, so here they are,
    built.  [cn_Rel] and [cnw_red] give the first from a variable whose type has
    a weak head normal form, and REFLEXIVITY gives the second from the
    inductive type alone.  So this shape fails in every well formed environment
    that declares an inductive type, exactly as [NoBlockStatement] fails in
    every one that declares a constructor.

    Reflexivity of the checking layer is a theorem and not a rule, so the two
    lemmas below take it as an argument: it is [AlgoReflStatement] of
    Conversion/Legacy/PCUICAlgoConvComplete.v, restated here because that file comes
    later in the build.  The refutation is thereby conditional on reflexivity
    of the algorithm, which is not a weakening of substance: reflexivity holds
    of the system and of the reference, and the refutation would be worth
    nothing in a system where it failed. *)
```

</details>

<details>
<summary>Original line 461: Invert the product comparison, substitute on the declarative side, then use completeness for types to recover th…</summary>

```text
(** Everything the proof needs is already available:
    [conv_check_tProd_inv] hands over the codomain comparison in the extended
    context, [cumulSpec0_subst0_sort] moves the two substituted terms on the
    declarative side, where it is unconditional, and (O8) restricted to types
    brings the result back.  The reflexive case needs the codomain to be
    sorted, which is [inversion_Prod_codom] of PCUICValidity.v, and the third
    case of the inversion, an irrelevant sort, is what [no_sort_at_sProp] is
    for.

    So [AppTyStatement] costs exactly [hO8Ty], the same price
    Conversion/Legacy/PCUICAlgoConvSubst.v records for every algorithmic congruence.
    It is NOT a new gap, and its call site in [conv_sym_all] discards nothing:
    [IHt] supplies the type comparison it is applied to and [IHa] rebuilds the
    argument premise of [cn_App]. *)
```

</details>

<details>
<summary>Original line 524: The free-variable projection counterexample does not apply when only the substitution&#x27;s head changes</summary>

```text
(** Why the refutation of the two projection shapes does not reach this
    one.  Its two indices are the SAME projection type under two
    substitutions differing only in the head, so choosing [pd.(proj_type)]
    moves premise and conclusion together: at [tRel 1] and beyond both sides
    read the same slot, and at [tRel 0] the premise reads [t] and the
    conclusion [u], both of which occur in the subjects and are therefore
    already constrained to be well typed record terms.  There is no slot the
    auditor can point at an unconstrained term.

    The [tRel 0] instance is the sharpest reading, and it stops short of a
    refutation: the hypothesis turns "the left projection is
    compared at the right term" into "it is compared at the left term", so it
    forces [u] to be a type as soon as [t] is one.  Deriving a contradiction
    from that would need a term to be barred from having both a sort and an
    applied inductive as types, which is inversion of typing, and this branch
    has none. *)
```

</details>

<details>
<summary>Original line 627: Generalize the projection-type counterexample over environments: the invalid interface would make every record-e…</summary>

```text
(* ========================================================================== *)
(** * 7.  The refutation uniformly in the environment                         *)
(* ========================================================================== *)

(** The refutation of section 2 taken uniformly in [Σ]: under
    [ProjTypesStatement], (O4)'s [cd_eta_record] case is vacuous in every well
    formed environment, not just in one. *)
```

</details>
