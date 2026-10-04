# Extended code commentary

These explanations were moved from Rocq source comments on 2026-09-24.
They record proof strategy and implementation context for future maintainers
and coding agents. The theorem statements and current code are authoritative.

## `common/theories/LoopChecking/HornClauses.v` — Horn clauses and their interpretation for loop checking.

Original source comment at line 2:

```text
Horn clause

  This module defines our Horn clauses (atoms -> atom), where atoms is non-empty.
  An atom is a variable (in Level.t) + an increment (in 𝐙).

  We define a number of operations on non-empty sets of atoms, allowing to compute
  their set operations like addition or union, based on an custom eliminator
  for non-empty sets.

  We also define operations for finding the maximal or minimal increment of a set of atoms
  and finding the (optional) maximal premise of a specific level [l] in a set of atoms.
Horn clauses

  We define the notion of "gain" of a clause and maximal gain of a set of clauses which are
  used to prove termination of the algorithms in [PartialLoopChecking] as well.

  We also define set-theoretic operations on clauses that are restricted to have conclusions
  or conclusions and premises in a particular set of levels, that is used in the algorithm.
  The partitioning of a clause set into those with a particular conclusion is defined here.

  There is also a (now unused) operation to build a set of atoms out of a set of levels,
  giving them all the same increment. This is only useful for the case of a model in 𝐍.
Entailment

  We also define the entailment relation for our Horn clauses.
  This is a simple inductive definiton with two rules:

  - a ∈ prems -> cls ⊢ prems → a

  Axiom rule.

  - in_pred_closure cls (prems' → concl')  cls ⊢ add concl' prems → concl  prems' ⊂ prems
    --------------------------------------------------------------------------------------
    cls ⊢ prems → concl

  This "cut" rule allows to add an inferred conclusion [concl'] to the set of premises.

  The auxilliary notion [in_pred_closure] has two (non-inductive) rules:

    (prems → concl) ∈ cls.    z : 𝐙
    -------------------------------------------
    in_pred_closure cls (prems + z → concl + z)

  This rule closes the set of clauses under shifting upwards or downwards
  (this models [max u >= max v <-> max u + z >= max v + z]).

    l : Level.t     z : 𝐙
    -------------------------------
    in_pred_closure cls (l + 1 → l)

  This rule ensures that atom satisfiability is closed downwards: modeling (x + 1 >= x)

  Altogether, this models the injectivity of [+].

  We define [cls ⊢a atoms → atoms'] as the conjunction of [cls ⊢ atoms → a] for all [a ∈ atoms'].
  All the notions lift to entailment of a set of atoms rather than just one atom.
Entailment properties

  We show that entailment has various metatheoretical properties:

  - It is closed under shifting: [cls ⊢ prems → concl <-> cls + n ⊢ prems + n → concl + n].

  - It validates weakening: [cls ⊢ prems → concl -> cls ⊢ prems', prems → concl].

  - It is reflexive: [cls ⊢ u → u]

  - It is transitive: [cls ⊢a prems → concl -> cls ⊢a concl -> concl' -> cls ⊢a prems → concl'],
    i.e. it validates a general cut rule.
```

## `common/theories/LoopChecking/Model.v` — Partial integer models for universe constraints.

Original source comment at line 2:

```text
This module defines the notion of model as a partial function from levels to Z.

  [is_model m cls] states that all clauses [cls] are valid in [m].

  An atom [l + k] is satisfied in a model [m] when the value of [l] in [m] is defined to [v : Z] and
  [k ≤ v]. If the value is undefined the atom does not hold.

  A clause [prems -> concl + k] is valid in [m]:
  - if the atom [concl + (k + kprem)] is satisfied where [kprem] is the minimal value of
    its (non-empty) premises.
  - otherwise, if the premises contain an undefined atom (the clause is not "enabled"),
    its minimal value is undefined and the premise vacuously holds.

  We develops the theory of [check_model m cls], the function that checks a model [m]
  w.r.t. a set of clauses [cls] and potentially updates some values to make the clauses hold.
  The main invariant is that, if [check_model] modifies some values, then we have a sequence of
  strict updates ([strictly_updates]) from the initial model to the modified one. If [check_model] does not modify any
  value, then [m] is already a model of [cls]. Note that some clauses in [cls] might not be
  activated/enabled by the model [m] (they hence hold vacuously).

  Note that [strictly_updates] is indexed by clauses and a levelset which should not be compared
  by Leibniz equality, we rather use a set(oid)-specific equality for them, hence [strictly_updates]
  is defined by so-called "Fording" of the index. We provide an elimination principle and "smart"
  constructors that can be nicer to work with: [strictly_updates_elim], [one_update] and [trans_update],
  and show that [strictly_updates] is [Proper] for these notions of equality.

  We also show the relation of a model to entailment:
  - If an entailment [cls ⊢ prems → concl] holds then any valid model [m] of the clauses [cls]
    satisfies [prems → concl], i.e [ is_model m cls -> valid_clause m (prems, concl) ].
  - Conversely, if we have a sequence of strict updates from model [m] to model [m'] under clauses
    [cls] then we have an entailment: [ cls ⊢ of_model_map m → of_level_map m' ], where
    [of_level_map] turns assignments [m -> Some v] to atoms [m + v] and [m -> None] are discarded.
    The maps must be defined for at least one level, which follows from the fact we have
    a strict update.

  - From any model we can build a valuation (in 𝐍) by shifting it upwards and inverting it
    so that the "lowest" level is mapped to 0 ([valuation_of_model])

  - If a clause is valid and enabled (its premises are all defined),
    the interpretation of the clause (in 𝐍) using the derived valuation is provable.

  - If an entailment [cls ⊢ prems → concl] holds then any valuation [v] that satisfies the clauses
    [cls] also satisfies [prems → concl], i.e [ forall v, ⟦ cls ⟧_v -> ⟦ prems ⟧_v >= ⟦ concl ⟧_v ] (in 𝐍).

  The algorithm in [PartialLoopChecking] will either build a model of the clauses by a sequence
  of strict updates from which we can build a valuation that satisfies the clauses or it will detect
  a loop, i.e. a situation where [cls ⊢ a → a + 1] for some (non-empty) set of atoms [a] (i.e. a contradiction when seen
  through the valuations).

  Altogether, by choosing appropriate initial models (defined in [Models.v]), this allows to decide
  satisfiability and the typing boundary.

  For satisfiabiliy [cls, prems → concl + k|=] we try to find a model of [cls /\ prems → concl + k]
  starting from an initial model m that enables the premises of all the clauses [cls] and [prems]:
  atoms [l + k] are defined such that m[l] >= k, so that the minimal premise value of all
  clauses is actually defined and [>= 0].

  For the typing boundary [cls |= prems → concl + k] we try to find a model of [cls] starting
  from an initial model m that enables *only* the premises [prems]:
  atoms [l + k] in [prems] are defined such that m[l] >= k. We then check if, in
  the (minimal) model that is inferred from the clauses [cls], the atom [concl + k] is satisfied.
  If so, the clause is valid: any possible valid valuation [v] of the clauses implies that
  [ ⟦ prems ⟧_v >= ⟦ concl ⟧_v ]. It implies that in any extension of the clauses [cls], the
  clause will remain valid.
```

## `common/theories/LoopChecking/PartialLoopChecking.v` — Loop checking on partial integer models.

Original source comment at line 2:

```text
This module defines the main loop-checking algorithm on a partial model in 𝐙.
  This algorithm is based on two nested well-founded recursive functions with separate measures.

  The main arguments developed here concern the termination of the algorithms, defining
  the two measures and showing the termination lemmas. It relies on the theory developped in
  Model.v about the properties of the [check_model]. The functions are dependently-typed:
  we know by construction that they return either a loop or a valid model.
  This is necessary to avoid fuel, as the termination argument relies on semantic arguments
  on the shapes of the model and clauses involved.

  To allow for incremental update of models, the notion of valid model of a set of clauses [cls]
  returned by the algorithm is parameterized by an initial model [m].
  - The [V] parameter represents the levels in the model, defined or undefined.
  - The clauses must have conclusions in [V].
  - The valid model ([model_model]) returned by the algorithm always results from a
    (possibly empty) sequence of strict updates from the initial model.
  - It is provably a model of the clauses ([model_ok]).

  The algorithm works by first checking if the model [m] validates all clauses, or
  requires a sequence of updates to validate some of the clauses. We track the updated
  values in a set [U], initially [U ⊂ V].

  - If it is a model we return it.
  - Otherwise we have a set [W] with [U ⊂ W] of levels that required updates to validate some of the clauses.

    + If [W = V], then actually all levels required a strict update from [m] to [m']:
      as we have an entailment [cls ⊢ m → m'] and all atoms in [m'] are strictly greater than [m],
      we can turn it into an entailment [cls ⊢ of_level_map m → of_level_map m + 1], resulting in a loop.
      Note that [m] must have at least one defined element here, otherwise no strict update could have
      happened (all clauses would be vacuously true).
    + Otherwise, [#|W| < #|V|].
      We then launch the inner loop on the set of clauses [cls ↓ W] (i.e. clauses with conclusions in W only),
      which will call loop-checking again on the smaller set [W].
      This returns either a loop which we return directly or a model of [cls ↓ W].
      In case we have a model of [cls ↓ W], we check if the new model validates the rest of the clauses
      (i.e. [cls \ cls ↓ W]). As our [check_model] function can accumulate a sequence of updates,
      we actually relaunch it on the whole set of clauses to gather more potential updates.

      + Again, if we have a model we return it, and need to check again for a loop.
      + Otherwise some strict updates were necessary and the new working set [W'] is such that
        [#|W'| < #|V|].
        At least one of those updates must be on a level [l] not in W, so we are entitled to do
        a recursive call to loop checking, as the cardinal of the set [U ∪ {l}] increased strictly
        without equating [V], so [#|V| - #|U ∪ {l}] < #|V| - #|U|].

  The inner loop takes V, W, cls ↓ W and the current model [m].
  This model [m] is a defined model for all of W as their values were strictly updated.
  It then works as follows:
  - We start by partitionning the clauses (cls ↓ W) depending on the fact that all premises are in W or not.
    We get a set (cls ⇂ W) of clauses restricted to W and the rest.
    We launch the loop checking algorithm on the restricted clauses and the restriction of the
    model to W: this satisfies the preconditions of the main loop as all the levels in the clauses
    we give are in W and the model only gives potential values to levels in W.
    It returns either a loop that we return or a model [m'] of (cls ⇂ W).
    We then update the initial model [m] with [m'], returning to a model of all of V.
    By invariant, we have that [m'] is an extension of [m] on W and does not have values for l ∉ W,
    in which case we keep the values from [m].
    We now test if this new model [m ∪ m'] is a model of the rest of the clauses with conclusions in W.
    If it is we return it. Otherwise, a sequence of strict updates was necessary on some set W' ⊂ W.
    We are entitled to do a recursive call to the inner loop again. The justification here relies
    on the fact that the levels in W can only be strictly updated a finite number of times by the clauses
    in (cls ↓ W \ cls ⇂ W). Intuitively, this is because the levels in [V - W] stay unchanged during the
    inner loop as we focus on [cls ↓ W]. We can hence give a bound on the maximal values the
    levels in [W] can reach. The bound is the maximal value [max {v | l := v ∈ m, l ∉ W}] + the maximal
    gain of the clauses in (cls ↓ W \ cls ⇂ W), which corresponds to the maximal amount by which a
    conclusion (in W) can be increased by those clauses due to levels in V - W, seen as a natural number.
    For a given level l ∈ W, we define the measure of l to be: [bound - m[l]] (remember m[l]
    is necessarily defined). The measure of a level hence decreases strictly when the model
    gets a strict update of l. If a clause in (cls ↓ W \ cls ⇂ W) is invalid, then
    the measure of its conclusion is necessarily strictly positive.
* Gain

    The gain of a clause [prems -> concl + k] is defined as [Z.to_nat (k - min_premise prems)].
    For example, the gain of downward closure clauses like [l + 1 -> l] is [Z.to_nat (0 + -1) = 0]:
    they cannot incur an update.

    The gain of clauses that might lift the value of a level upward like
    [l + 1 -> l' + 2] is [Z.to_nat (2 - 1) = 1]: they can incur an update by 1.

    The gain of clauses with negative premises can also incur lifts, e.g:
    [gain(l - 1 -> k) = Z.to_nat (0 - (-1)) = 1]: they also incur an update by 1.

    Crucially, the gain of clauses is invariant by shifting upwards *or downwards*, i.e.
    gain (l + k -> l' + k') = gain (l + k + z -> l' + k' + z) (k, k', z ∈ Ƶ)

    If the bounds were ever reached for all levels in l, then the clauses would be valid,
    contradicting the fact that [m ∪ m'] is not a model of (cls ↓ W \ cls ⇂ W)
    (see lemma [measure_model], which is actually not necessary for the proof).

    The reasonning for invalid clauses to force a positive measure for their conclusion is
    subtle. It goes as follows: if the clause [prems = premsW, premsNW -> concl + k] (concl, premwW ∈ W, premsnW ∉ W) is invalid,
    then its minimal premise min { m[l] - k) | (l, k) ∈ prems} must be equal to [Some z] and we must have that the
    conclusion does not hold, so m[concl] < k + z (i). By definition of the maximal gain,
    gain(premsNW -> concl + k) <= max_gain. Note that we focus on the premises not mentionning W here.
    We can strenthen the inequality we need to show to:

    m[concl] < max { m[l] | l ∈ V / W } + (k - premise_min premsNW) (in 𝐙)

    by transitivity with (i) it suffices to show:
    k + z <= max { m[l] | l ∈ V / W } + (k - premise_min premsNW)

    by cancellation we get to

    min {m[l] - k | (l, k) ∈ prems} <= max { m[l] | l ∈ V / W } - premise_min premsNW

    we can again strengthen to consider only premises not mentioning W.

    min {m[l] - k | (l, k) ∈ premsNW} <= max { m[l] | l ∈ V / W } - premise_min premsNW

    which is equivalent to

    min {m[l] - k | (l, k) ∈ premsNW} <= max { m[l] | l ∈ V / W } - min {k | (l, k) ∈ premsNW}

    We have the lemma that:

    min {m[l] - k | (l, k) ∈ premsNW} <= max {m[l] | (l, k) ∈ premsNW} - min {k | (l, k) ∈ premsNW}

    I.e. instead of looking at the minimal premise value, we take the maximum of the levels minus
    the minimum of the increments. To see why this holds:
    Assume (minl, mink) is such that min {m[l] - k | (l, k) ∈ premsNW} = m[minl] - mink.
    We have both min {k | (l, k) ∈ premsNW} <= mink and m[minl] <= max {m[l] | (l, k) ∈ premsNW},
    so the inequality holds.

    We can hence strengthen again by looking at the maximal value of a level in the premises:

    max {m[l] | (l, k) ∈ premsNW} - min {k | (l, k) ∈ premsNW} <= max { m[l] | l ∈ V / W } - min {k | (l, k) ∈ premsNW}

    This simplifies now to

    max {m[l] | (l, k) ∈ premsNW} <= max { m[l] | l ∈ V / W }

    As the (l, k) range over atoms not mentionniong W, this is provable.

    Coming back to the inner_loop measure: the measure is defined by taking the sum of the bounds
    of all levels in W. So at the recursive call, it suffices to show that for at least
    one level in W, this sum strictly decreased. This is the case because we found an invalid
    clause in (cls ↓ W \ cls ⇂ W) that required an update, and hence for its conclusion, the
    term in the sum decreased, the other terms just need to be shown to decrease largely, which
    easily follows from the fact that the new model [m ∪ m'] is an extension of the previous one hence
    has greater or equal values.

    This completes the termination proofs.
```

## `common/theories/LoopChecking/UnivLoopChecking.v` — Universe constraints embedded in the loop-checking model.

Original source comment at line 2:

```text
This module provides an instantiation of the deciders for universe checking,
  i.e. for constraints on non-empty level expressions (l, k) where k ∈ 𝐍, by embedding
  into constraints on expressions where k ∈ 𝐙.
  The checking algorithm on partial models is sound and complete for
  entailment in the Horn Clauses system, which is equivalent to the equational theory
  of the free semilattice (InitialSemilattice) which itself implies the typing boundary
  of le/eq constraints over universes in [𝐙+∞] and [𝐙], but is *not* equivalent to
  it (see counterexamples in [Deciders]).
  To get a sound and complete algorithm for [𝐙], we use satisfiability checking of
  the inverse clause.
  For [(𝐍, 0, S, Nat.max)], we impose invariants on constraints and the model so that
  it always includes the distinguished [0] level and each other level is bounded below
  by [0] (1 for global levels). One can shift valuations from [𝐙] to [𝐍], with the guarantee
  that the [0] level is always mapped to [0%nat].
  The same checking algorithm as for [𝐙] provides decidable entailment for
  the [𝐍] theory.
```

## `pcuic/theories/Conversion/PCUICAlgoConvInversion.v` — Recover conversion of subjects from equal normal forms.

Original source comment at line 768:

```text
** [toConv]

    What equal normal forms say about the subjects of two derivations. The
    right derivation lives in any context [Δ] the left context is below; the
    conclusion is a conversion in the left context, at the left derivation's
    own type and sort. Neutrals conclude a declarative neutral relation when
    the right neutral is known neutral in the left context, which the
    consumers of that relation supply and its inversions propagate. Term
    judgments carry a second component comparing the expected types, which
    the first one reads the retyping of the right side off. Spines relate
    the two argument lists along the left telescope only: the recorded
    domain normal forms replace injectivity of products. Contexts of
    assumptions produce the context relation the binders need.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Split a telescope substitution at its index block.

Original source comment at line 131:

```text
** The index half

    [subslet_app] glues a substitution for a telescope's outer block to one for
    its inner block, and it asks for the inner block SUBSTITUTED by the outer
    one.  The constructor's conclusion instantiates the parameters by their own
    de Bruijn indices, so the outer block is [to_extended_list_k], and what the
    index telescope then meets is a substitution of a context by its own
    variables.  That is a LIFT: the telescope is closed over the parameters, so
    every variable it mentions is replaced by itself, displaced by whatever the
    substitution was lifted past.  With that identity [cstr_indices_spine]
    which is stated over the LIFTED telescope, fits [subslet_app]
    exactly, and the constructor's conclusion gets its spine substitution.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Recover spine congruence from two-context substitution conversion.

Original source comment at line 2668:

```text
The inverse of [conv_spine_conv_subslet2_gen]: a [conv_subslet2] over two
    let-free telescopes, plus the LEFT side's own [arity_spine], is the
    congruence.  The two hypotheses divide the work exactly: the [arity_spine]
    supplies every sort premise, so nothing about the typing boundary is needed here, and
    the relation supplies every argument conversion, at the type the LEFT
    telescope prescribes.  The accumulator is the one that lemma uses, the
    already-consumed OUTER part of the telescope.

    The walk is done in the TWO-context form because that is the one a prover
    at two instances has, and because it costs nothing: the right-hand
    arguments' typings are never looked at, so the right telescope is only
    ever peeled alongside the left.  The one-context form is the corollary,
    through [conv_subslet2_diag].
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Convert the declared index context into a context instance.

Original source comment at line 3324:

```text
** The [ctx_inst] bridge

    [on_cindices] presents the declared indices as a [ctx_inst] over the
    REVERSED index telescope, and that walk substitutes the preceding entries one
    at a time, by [subst_telescope].  What a consumer of an index's TYPE needs is
    the other presentation: the telescope's own declaration with the whole
    accumulated substitution applied, which is what [subslet_nth_error] reads off
    a [subslet].  [PCUICCasePredicate.ctx_inst_context_subst] and
    [ctx_inst_subslet] are the bridge between the two, and the one thing they ask
    for that this branch did not have is the [wf_local] of the index telescope
    LIFTED over the constructor's arguments, which is [weakening_wf_local] of the
    standing hypothesis past [cstr_args].
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Turn typed weak-head reduction into conversion.

Original source comment at line 3593:

```text
** Collapsing a weak-head reduction

    A [whred] between TYPED terms IS a conversion, at the type the subject has.
    Each step is (O2), [Whred1CumulSpecAtStatement], and subject reduction (O1)
    carries the type to the next, so the index never moves and [cumul_Trans]
    composes.  This is the ONE shape of chain that collapses, and it is why:
    a chain's steps carry sorts of their own, a reduction's do not.

    Both statements are named open statements of this development, and both are
    taken here as explicit hypotheses of the lemma rather than of the section, so
    that the file's own debt is unchanged; (O1) is moreover DERIVED, not assumed,
    from the hypotheses this file already carries
    (formerly [whred1_sr_from_named_debt] of the removed legacy progress
    module).
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Compose the two routes through the constructor index spine.

Original source comment at line 4432:

```text
** The composition

    Sections 166 and 167's plan, carried out.  Write [I0] for the constructor's
    own index spine, [I1] for the branch type's, and [Ξ_A], [Ξ_A'], [Ξ_P] for
    the inductive's index telescope at the constructor's parameters and
    instance, at the case's parameters and the constructor's instance, and at
    the case's parameters and instance.  Route A relates [I0] to the case's
    indices over [Ξ_A] and [Ξ_A'], route B relates [I0] to [I1] over [Ξ_A] and
    [Ξ_P]; symmetry on the first and transitivity compose them into a relation
    over [Ξ_A'] and [Ξ_P], and the narrowing along [pred_ctx_indices_rel_ui]
    puts the left context at [Ξ_P] too, which is where the predicate's own
    [arity_spine] reads it.
```

## `pcuic/theories/Conversion/PCUICConvCheckProps.v` — Both subjects of a sorted comparison have the indexed sort.

Original source comment at line 462:

```text
BOTH subjects of a comparison AT A SORT are typed at that very sort, and
      this costs nothing at all: no (O2), unlike [conv_check_subject_typed]
      above, and no conversion boundary.  The reason is the one the previous lemma
      states.  [cc_red] reduces the type before it reduces the subjects, and
      carries the typing of each subject at the REDUCED type; when the type is
      a sort that reduction is the identity, so the carried witnesses are
      already at the sort the comparison names, and no retyping backwards along
      the type's reduction is needed.

      This is what lets a client decorate the paths it BUILDS out of an
      algorithmic comparison, rather than recovering the decoration afterwards
      from the specification's boundary theorem.
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Build the substitution used by irrelevant iota.

Original source comment at line 2:

```text
The substitution that irrelevant iota reduces with.

    [cumul_iota_irrel] instantiates its branch with [make_projections], one
    entry per assumption of the branch context. Each entry is a MATCH on the
    scrutinee, not a projection, so there is no constructor application to
    invert and no appeal to [cumul_proj]: every entry is typed by
    [type_Case] outright. That is what separates this obligation from
    [proj_arg_typing_stmt], which had to invert one and is proved at a bound
    instead, in PCUICBoundedProj.v.

    The rule's new [ind_relevance] premise is what makes the entries
    typeable. [case_side_conditions.elim_relevance] asks that the motive of
    each generated match, which is a FIELD's type, live at a sort of
    relevance [Irrelevant]; [ind_relevance_compat] turns the premise into
    [ind_sort = sSProp] and [prop_record_ctor_sorts_gen] then puts every field
    in [sSProp].
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Match each earlier field variable with its emitted projection.

Original source comment at line 362:

```text
** The matches and the variables they stand for

    A field's type mentions the EARLIER fields.  Under the branch context
    those are variables; under the substitution the rule reduces with they
    are the emitted matches.  The two substitutions are compared entry by
    entry: each pair proves the same field, and the field is a proposition,
    so [cumul_PI] relates them.  [typing_subst_congr_list] then carries the
    comparison through any type over the telescope, which is what retypes
    the next entry and, in the end, the branch's body.

    The ambient context is not [Γ ,,, cbctx] but any context alpha-equivalent
    to it, because the match the rule emits carries the CONSTRUCTOR's binders
    where the rule's own branch carries its own. Alpha-equality leaves every
    declaration's type alone, so nothing in the argument sees the
    difference.
```

## `pcuic/theories/Conversion/PCUICNormal.v` — Keep the irrelevant-match decision stable under new witnesses.

Original source comment at line 923:

```text
The local obligation at an irrelevant singleton match: changing its
    typing data and normalization witnesses must not change the boolean
    decision. In particular the sorting universes and scrutinee indices may
    differ. This is an explicit premise, not an axiom or normalization field.
    The former cumulativity counterexample is excluded by conversion-only
    typing and universe equality. [PCUICNormalCaseConversionTests] checks the
    corresponding successful case. The fixpoint/application overlap is also
    excluded: [dn_neutral_app] rejects fixpoint heads, and
    [PCUICNormalFixTests] checks the retained spine normalization and case
    reduction. General consistency is a THEOREM,
    Conversion/PCUICNormalDet.irrelevant_case_test_consistent, on [wf] alone:
    it follows from uniqueness of normal forms, and every consumer applies it.
    The statement survives only where it must: Conversion/PCUICWeakHead.v,
    Conversion/PCUICConvCheckProps.v and Conversion/PCUICNormalReduction.v are
    what the proof itself is built on, so they cannot require the file that
    proves it and take it as a premise instead.
```

## `pcuic/theories/Conversion/PCUICNormalClosure.v` — Relate closures to prove deep-comparison completeness.

Original source comment at line 2:

```text
Related closures.

   The completeness of the deep comparator is proved without a logical
   relation: the finite normalization derivations that [DeepNormalizationIn]
   provides are the well-founded structure. This file defines the syntactic
   relation the closure lemma of [COMPLETENESS_PLAN.md] (section 3) is about.

   Two terms are RELATED CLOSURES when they are instances [g.[σ]] and
   [g'.[σ']] of two open terms whose deep normal forms are equal for the
   comparator, under two substitutions that are pointwise related closures.
   Applications of related closures are related, which avoids merging the
   source contexts of a neutral head and of its arguments. The relation is
   finite data. It contains equality of normal forms (take the identity
   substitutions), it is symmetric, and it is closed under further
   instantiation by construction; none of this inverts a declarative
   conversion. The two sides live in their own contexts, since going under a
   binder produces [Δ ,, vass na A.[σ]] on one side and
   [Δ' ,, vass na' A'.[σ']] on the other.
```

## `pcuic/theories/Conversion/PCUICNormalClosureModel.v` — Model the closure lemma for completeness of deep comparison.

Original source comment at line 2:

```text
A checked model of the closure lemma.

   [COMPLETENESS_PLAN.md] (section 3) proves completeness of the deep
   comparator from normalization derivations alone, through a closure lemma:
   equality of normal forms is stable under related closures. This file
   proves that lemma for a small model, to fix the architecture before the
   development for the full calculus: the lambda fragment of the PCUIC
   syntax, an untyped weak-head step ([wh1]: beta and its congruence), and a
   deep normalization derivation ([nfd], [nfne]) that reduces to weak-head
   normal form and then normalizes under the binder or along the spine.

   [clos] relates a variable to itself, two instances [g.[σ]] and [g'.[σ']]
   of sources with the same normal form under pointwise related
   substitutions, and two applications of related closures. The proof has
   the shape planned for the real judgments.

   - [sim], the one-step simulation, by induction on the closure alone: a
     weak-head step of the left closure is matched by a reduction of the right
     one to a related closure, and an abstraction on the left applied to a
     related argument is matched likewise. No derivation is measured. A
     variable of the source is replaced by its closure without any step being
     taken, and an argument met along a neutral source becomes a closure.
   - [closure_red], the reduction case, from [sim] along the reduction and
     [whn_lrel]: a closure whose left side is a weak-head normal form is
     LEFT-STRUCTURED ([lrel]), the right side being reduced only as far as
     its head: a variable; an abstraction that is an instance of a source,
     against the unreduced right closure; or a neutral application, against an
     application of the right side.
   - [closure_nf], the normal forms, by induction on the size of the left
     derivation, from the reduction case: the right derivation, which is never
     measured, is transported along the reduction the reduction case returns,
     and a neutral on the left forces a neutral on the right ([lrel_wne],
     [lrel_nfne]).

   Arguments are never normalized before they are used; they stay closures.
   No conversion is inverted. The model has no typing, no eta, no irrelevant
   test and no neutral type inference.
```

## `pcuic/theories/Conversion/PCUICNormalDet.v` — Normal forms are unique up to comparator equality.

Original source comment at line 2:

```text
Uniqueness of normal forms, by induction on derivations.

    Two normalization derivations of the same judgment produce normal forms
    the comparator identifies, and the sorts they compute are equal modulo
    the ambient constraints. The proof is a single induction on one
    derivation, the other being inverted, and it is mutual with the absence
    of weak head steps from weak head normal forms: an irrelevant match is
    stuck exactly when the test on its two compared types fails, and the
    test is consistent across derivations because the normal forms of those
    types are unique. The type of a neutral is inferred, so two derivations
    agree on it up to weak head reduction; the same holds of the end of a
    spine.

    This is the artifact's [Det] (DecideConv/theories/Normal.v). It replaces
    the derivation of the test's consistency from constructor injectivity,
    and it is what the comparator's soundness and completeness rest on.
```

## `pcuic/theories/Conversion/PCUICSortRelevance.v` — Invert sort conversion to recover relevance constraints.

Original source comment at line 89:

```text
** 3. Inversion of a conversion between two sorts at a sort index.

    Exactly five rules survive: [cumul_Refl] and [cumul_Sort] (which settle
    the relevance outright), [cumul_Trans], [cumul_Sym], [cumul_Cumul], and
    [cumul_PI].  Everything else is excluded syntactically: the congruences
    and the reduction rules by the shape of their left-hand side, the eta
    rules and the case-shaped rules by the shape of their type index.

    Note what the two surviving structural rules cost:
      - [cumul_Trans] introduces an intermediate term [v] about which nothing
        is known: it need not be a sort;
      - [cumul_Cumul] moves the judgement to a type index [A] that need not be
        a sort either.
    Those two are the whole difficulty.  The [cumul_PI] disjunct is literally
    the statement being proved.
```

## `pcuic/theories/PCUICBoundedConstructSpine.v` — Recover a constructor argument spine from bounded conversion boundary.

Original source comment at line 2:

```text
Constructor-spine inversion inside the proof of conversion boundary.

    Given a TYPING derivation of a constructor application, this recovers the
    declaration, the instance's consistency, the arguments as an
    [arity_spine] along the constructor's declared type, and a SORTED
    conversion from the type that spine lands at to the assigned type.

    PCUICConstructSpine.construct_app_arity_spine_sorted already does this and
    returns a [typed_cumul_path] instead of a sorted conversion. That
    difference is the whole point. A path has to be collapsed before Property
    1 can be applied to its two ends, collapsing it needs each node typed at
    the next edge's sort, and that is conversion boundary, which a case of
    [cumul_typing] may not assume. Here the walk never holds a path: every
    [type_Cumul] step of the derivation is turned into a sorted conversion
    straight away by BOUNDED conversion boundary, legitimate because such a step
    is a sub-derivation of the derivation being analysed, and consecutive
    steps are composed by [sconv_trans].

    So the recursion is on the SIZE of the typing derivation, [typing_size']
    of PCUICCumulSize.v, which is the measure the simultaneous recursion
    [typing_cumulSpec0_size_ind] decreases. The three cases that survive
    [ctor_clash] are the three of [construct_app_type]: an application, the
    constructor itself, and a type change.
```

## `pcuic/theories/PCUICBoundedEndpoint.v` — Conversion boundary and cumulative conversion bounded by derivation size.

Original source comment at line 2:

```text
Conversion boundary bounded by a derivation size, and the collapse of the
    [type_Cumul] steps of a typing derivation into a single conversion.

    Conversion/PCUICCumulTyping.cumul_typing proves [CumulTypingStatement] by
    induction on [cumulSpec0]. Three of its cases ([cumul_iota_rel],
    [cumul_proj] and [cumul_Case]) have to invert a TYPING premise of the
    rule, and every inversion of that kind ends up needing conversion boundary:
    the assigned type and the type the head's declaration gives are related
    by the derivation's [type_Cumul] steps, and using such a step to move a
    term or a conversion needs its two ends typed. Assuming an unrestricted
    [CumulTypingStatement] there closes a loop that type-checks and proves
    nothing. What those cases may assume is [GapsBelow] of
    PCUICOpenStatementsCore.v: conversion boundary at derivations strictly
    smaller than the one being analysed, which is what
    [PCUICCumulSize.typing_cumulSpec0_size_ind] hands out.

    [cumul_step_collapse] is the workhorse. The [type_Cumul] steps of a
    typing derivation are SUB-DERIVATIONS, so bounded conversion boundary types
    both ends of each one, and sort coherence reindexes it at the sort the
    caller works at. Collapsing the path step by step, as the derivation is
    walked, is what avoids handing an undecorated [Chain] to a later stage:
    recovering the sortings of such a chain after the fact is exactly what
    needed unrestricted conversion boundary before.

    Sort coherence is [PCUICTypeJoin.SortCoherence], and it is APPLIED rather
    than assumed: Conversion/PCUICDeepTypeJoin.sort_coherence_deep proves it
    from [wf] and unary normalization, so the sections below take
    [DeepNormalizationIn] and read the coherence off it.
```

## `pcuic/theories/PCUICBoundedIota.v` — Constructor-spine inversion at an assigned inductive type for bounded iota.

Original source comment at line 2:

```text
Inverting a constructor application AT AN ASSIGNED INDUCTIVE TYPE, inside
    the proof of conversion boundary.

    PCUICBoundedConstructSpine.v walks the typing derivation and returns the
    arguments as an [arity_spine] along the declared constructor type,
    together with a sorted conversion from the type that spine lands at to
    the assigned one. Two things are still missing before relevant iota can
    use it, and this file supplies them, and then carries the result through
    [branch_spine_subst_stmt] of PCUICIotaTyping.v to the iota case itself:
    [iota_rhs_typing_below] types the relevant iota reduct at a bound, which
    is the form the case of [cumul_typing] may use.

    The spine has consumed every argument. The rule's own length premise says
    so, and with the constructor telescope let-free, which is the standing
    [ctor_args_let_free] and [ind_telescope_let_free] restriction, the spine
    therefore lands exactly at the telescope's conclusion, substituted. That
    is [arity_spine_ass_concl]; without let-freeness the residue could be a
    block of definitions, the conclusion would be a [tLetIn], and injectivity
    would not apply to it, a [tLetIn] not being in weak-head normal form.

    The parameters and the indices agree with the assigned type's. That is
    sorted Property 1 at the inductive shape, which applies because both
    sides are now applications of the inductive, both are typed (the sorted
    conversion carries their sortings) and both are in weak-head normal form.
    What comes back is the universe instance comparison and the argument
    comparisons along the declared arity, which is what the case's branch
    context needs in order to be reached from the constructor's own
    parameters.
```

## `pcuic/theories/PCUICBoundedIota.v` — Relate constructor parameters at their two universe instances.

Original source comment at line 199:

```text
The PARAMETER relation, at the two instances, inside conversion boundary.

    This is the field of [PCUICChainProdInj.construct_ind_spine_data2] that no
    other route reaches from here: the package's other fields are read off the
    inversion above, while this one relates the constructor's parameters to
    the ones the assigned type carries, at the two instances they are written
    at.

    Everything it needs is already in the inversion's output. The spine
    [construct_at_ind_below] returns walks the inductive's declared arity, so
    [conv_spine_firstn] cuts it at the parameter block, which is that arity's
    outermost binders; the LEFT typings come from the constructor's own
    argument subslet, whose outer half IS the parameters at [u] once the
    telescope is split at the branch context ([ctor_telescope_split]); and the
    RIGHT typings are the caller's, since the case's side conditions type its
    parameters at [puinst] and asking for them at [u] instead is the instance
    move the two-instance form exists to avoid.
```

## `pcuic/theories/PCUICBoundedIota.v` — Assemble the branch substitution from parameter and index relations.

Original source comment at line 345:

```text
** How [branch_spine_subst_stmt] is reached from here

    Of the statement's three components, the first is
    [PCUICChainProdInj.branch_ctx_subslet_alpha_of_spine] applied to
    [construct_spine_data2_below], and it asks for nothing else. The second,
    the predicate applied to the indices and the scrutinee, is
    [PCUICChainProdInj.pred_spine_typed], which rests on [wfΣ] alone.

    The third is the branch type's conversion, and it is the one piece the
    package does not carry. [PCUICChainProdInj.branch_spine_subst_of] gets it
    from [pred_ctx_index_conv], which composes two relations between index
    spines: route A relates the constructor's own index spine to the case's,
    and route B relates it to the branch type's. Route B already takes the
    package ([branch_ctx_conv_subslet2_of_spine]), so it is bounded as it
    stands. Route A was not: it was cut out of the ONE-context relation over
    the whole declared telescope at the constructor's instance, which is the
    instance move the two-instance form exists to avoid, and the narrowing
    along [pred_ctx_indices_rel_ui] that follows it wanted the case's
    parameters typed at the constructor's instance for the same reason.

    In the two-instance form that composition is SHORTER, not longer, and
    nothing narrows: route A relates the constructor's index spine to the
    case's indices over the index telescope at the constructor's parameters
    and instance on the left and at the case's on the right, which is where
    route B already puts its two sides, so symmetry and transitivity compose
    them directly into the relation over the case's index telescope on both
    sides that [pred_ctx_index_conv] states.

    Route A is the index block of the spine, walked as the parameters were,
    and it is [construct_indices_conv_subslet2_below] below. Its three inputs
    are in hand, and each is where the parameter block's was:

    - the block itself, with the type it lands at named:
      [PCUICChainProdInj.conv_spine_ass_block] cuts the spine at the
      parameters and says that what is left is the index telescope at the
      arguments the parameters were given, which is where the relation is
      stated. [conv_spine_firstn] performs the same cut but leaves that type
      abstract, which route A cannot use.

    - the RIGHT subslet of the block: the case's indices at [puinst], which
      is the second half of the [ctx_inst] this file's package already asks
      its caller for, split off as [construct_spine_data2_below] splits off
      the parameters.

    - the LEFT subslet: the constructor's own index spine over that
      telescope. This costs nothing new. Route B's own conclusion,
      [PCUICChainProdInj.cstr_indices_conv_rel], relates that spine to the
      branch type's over the very same context, so its LEFT PROJECTION
      through [conv_subslet2_left] is the subslet, and the
      [cstr_concl_spine] composition that produces it has already been paid
      for inside that theorem. Route B's own input is package-based too: it
      is the telescope relation that [branch_ctx_conv_subslet2_of_spine]
      reads off the package, extended by [conv_subslet2_inds], which asks
      only for the two instances' consistency and their comparison.

    [conv_spine_conv_subslet2] on those two subslets gives route A, and
    [pred_ctx_index_conv_below] composes the two routes. They are stated over
    the same pair of contexts, so symmetry on route A and transitivity with
    route B land at the case's index telescope on both sides, which is what
    [pred_ctx_index_conv] states, and nothing narrows afterwards. Both steps
    are taken along the conversion between those two contexts, which
    [PCUICChainProdInj.ind_indices_rel_gen2] builds from the parameter
    relation proved here; that lemma is the two-context form of
    [ind_indices_rel_gen], which asks for its parameters as a ONE-context
    [conv_subslet] at the constructor's instance and so could not be used
    from here.

    The other half of the predicate's spine is the scrutinee's entry:
    [construct_app_conv_ambient_below] below is the bounded form of the
    reindexing [PCUICChainProdInj.branch_spine_subst_of] closes that spine
    with, and it is SHORTER than the unbounded one, because the walk's own
    sorted conversion is already the evidence [cumul_Cumul] asks for, so the
    weak-head collapse that costs (O2) and subject reduction there is not
    needed here.

    [branch_spine_subst_below] is then that theorem redone against these
    results, with nothing else changed: the predicate's own spine, the split
    of the predicate context at the scrutinee's declaration and the branch
    type's shape all rest on [wfΣ] alone. [branch_spine_subst_of_endpoint]
    reads it at the caller's own derivation, so the statement itself follows
    from conversion boundary.
```

## `pcuic/theories/PCUICBoundedIota.v` — Relate the constructor indices to the branch type indices.

Original source comment at line 427:

```text
Route B inside conversion boundary: the constructor's own index spine against
    the BRANCH TYPE's, over the inductive's index telescope at the two
    parameter spines and the two instances.

    [PCUICChainProdInj.cstr_indices_conv_rel] proves this from a relation
    between the two substitutions over the declaration's full context, and the
    package carries that relation: [branch_ctx_conv_subslet2_of_spine] reads
    the constructor telescope's half off it, and [conv_subslet2_inds] supplies
    the arities' block, asking only for the two instances' consistency and
    their comparison.

    Both index spines are written at the canonical branch substitution, which
    is the package's by [context_subst_fun].
```

## `pcuic/theories/PCUICBoundedIota.v` — Relate constructor indices to case indices at two instances.

Original source comment at line 556:

```text
The INDEX relation, at the two instances, inside conversion boundary: route A.

    The parameter block's counterpart, one block further in. The spine
    [construct_at_ind_below] returns walks the inductive's declared arity, so
    cutting it at the parameters with [conv_spine_ass_block] leaves a walk of
    the index telescope AT THE PARAMETERS THE CONSTRUCTOR GAVE, which is the
    context the relation is stated over on the left; the right context is the
    same telescope at the case's parameters and instance, where the caller's
    own [ctx_inst] puts the assigned type's indices.

    The two subslets the walk needs come from the two sides it relates. The
    right one is the second half of that [ctx_inst], split off as
    [construct_spine_data2_below] splits off the first. The left one is the
    left projection of route B above, which relates the constructor's index
    spine to the branch type's over exactly this context, so it costs nothing
    that has not been paid for already.

    The left list is the constructor's own index spine, written at the
    canonical substitution the branch context's arguments form: the
    inversion's own substitution is that one, [context_subst] being
    functional.
```

## `pcuic/theories/PCUICBoundedIota.v` — Compose the two index routes for the branch substitution.

Original source comment at line 693:

```text
The composition, and with it the index relation [branch_spine_subst_stmt]
    waits on: the assigned type's own indices against the branch type's index
    spine, over the case's index telescope on both sides.

    This is [PCUICChainProdInj.pred_ctx_index_conv], reached inside endpoint
    typing and without the instance move. Route A and route B are stated over
    the SAME pair of contexts, the index telescope at the constructor's
    parameters and instance on the left and at the case's on the right, so
    symmetry on the first and transitivity with the second land directly at
    the case's telescope on both sides, and nothing narrows afterwards.

    Both steps are taken along the conversion between those two contexts,
    which [PCUICChainProdInj.ind_indices_rel_gen2] produces from the parameter
    relation [construct_params_conv_subslet2_below] proves, moving the
    parameters and the instance at once.
```

## `pcuic/theories/PCUICBoundedIota.v` — Compare the constructor application with the case scrutinee.

Original source comment at line 781:

```text
The scrutinee's own entry: the constructor application against the one the
    case's parameters and instance give it, at the AMBIENT type.

    [PCUICChainProdInj.construct_app_conv_ambient] reaches this by sorting both
    result types at the inductive's declared sort and collapsing a weak-head
    reduction, which costs it (O2) and subject reduction. Inside endpoint
    typing none of that is needed: the walk's own output already carries the
    sorted conversion from the type the constructor spine lands at to the
    assigned one, with both sides typed at one sort, and that IS what
    [cumul_Cumul] asks for. So only the congruence at the spine's own type has
    to be built here.

    That congruence is the parameter block moved and the rest left alone:
    [conv_arity_spine_of_conv_subslet2] walks the constructor's telescope, cut
    at the parameters, taking its argument conversions from the parameter
    relation in the two-context form this file proves it in, and the head is
    [cumul_Construct] at the declared constructor type.
```

## `pcuic/theories/PCUICBoundedIota.v` — Assemble the bounded branch-spine substitution.

Original source comment at line 886:

```text
** The assembly

    [branch_spine_subst_stmt] of PCUICIotaTyping.v, proved inside endpoint
    typing. This is [PCUICChainProdInj.branch_spine_subst_of] with its three
    calls into the algorithmic layer replaced by this file's results, and
    nothing else changed: the predicate's own spine, the split of the
    predicate context at the scrutinee's declaration and the branch type's
    shape are all unconditional, resting on [wfΣ] alone.

    What the three replacements cost is the two premises this file's results
    ask their caller for, and the case rule supplies both: the assigned
    instance's consistency is the [cons] field of [case_side_conditions], and
    the arguments of the assigned type are its [ind_inst], which is a
    [ctx_inst] over the declared telescope and therefore the [subslet] the
    package wants, the telescope being let-free.
```

## `pcuic/theories/PCUICBoundedIota.v` — Type the relevant iota reduct from bounded conversion boundary.

Original source comment at line 1129:

```text
** The iota case of conversion boundary

    [IotaRhsStatement] for ONE instance, at a bound. This is what a case of
    [Conversion/PCUICCumulTyping.cumul_typing] may use: [cumul_iota_rel]
    carries the scrutinee's typing as a premise, and
    [PCUICCumulSize.cumul_size] of the node is [S] of a maximum that includes
    that premise's [typing_size'], so the bound the assembly asks for is the
    size of the very derivation being analysed, and [GapsBelow] at it is what
    [PCUICCumulSize.typing_cumulSpec0_size_ind] hands the case.

    The proof is [PCUICIotaTyping.iota_rhs_typing] with its one use of
    [branch_spine_subst_stmt] replaced by [branch_spine_subst_below]; the
    rest, reading the branch's data off the [case_branch_typing] premise and
    recognising [iota_red] as the substitution, is unconditional.
```

## `pcuic/theories/PCUICBoundedProj.v` — Recover the type of a projected constructor argument.

Original source comment at line 2:

```text
The projected argument of a constructor application, inside the proof of
    conversion boundary.

    [cumul_proj] carries the typing of the whole projection
    [tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)] as its only premise,
    and conversion boundary has to type the projected argument at the same type.
    Two inversions stand between the two, and both are bounded by that
    premise's [typing_size'], which is under the node's
    [PCUICCumulSize.cumul_size]:

    - the projection's own, which reads the scrutinee's typing at an applied
      inductive off the derivation. That one needs no conversion boundary at all,
      only the size bookkeeping PCUICIotaTyping.inversion_Proj does not carry;
    - the constructor application's, which is
      PCUICBoundedConstructSpine.construct_spine_of_typing, exactly as for
      relevant iota.

    What comes out of them is the projected argument typed at the
    constructor's DECLARED field type, under the preceding ARGUMENTS, where
    [pdecl.(proj_type)] is the same declared type under the preceding
    PROJECTIONS of the scrutinee. Those are the two obstacles
    COMPLETENESS_PLAN.md section 3b records; the bounded construct spine
    removes the first, and the second is an induction on the projection
    index, not a circle: the substitution at index [j] mentions the
    projections BELOW [j] and never the one being typed, so what it asks for
    is the statement at every smaller index. [proj_args_conv_subslet2_below]
    is that induction, as a [conv_subslet2] between the two substitutions
    over the declaration's own context at the two universe instances, and
    [proj_arg_typing_below] reads the conclusion off it.
```

## `pcuic/theories/PCUICBoundedProj.v` — Type the projected argument at its declared field type.

Original source comment at line 253:

```text
The projected argument, at the constructor's DECLARED field type.

    The declaration it is read at is the [j]-th constructor argument counted
    from the INSIDE, which is the one the [on_projection] invariant stores the
    [j]-th projection's type from; under [ctor_args_let_free] the smashing
    that invariant applies to the argument context is the identity, so the two
    lookups agree on the nose.

    What the type carries is the difference this does not close: the preceding
    arguments have been substituted for the preceding binders, where
    [pdecl.(proj_type)] has the preceding PROJECTIONS of the scrutinee
    substituted instead.
```

## `pcuic/theories/PCUICBoundedProj.v` — Identify field types with stored projection types by index induction.

Original source comment at line 374:

```text
Why identifying the constructor's field types with the stored projection
    types is an INDUCTION on the projection index and not a circle.

    COMPLETENESS_PLAN.md section 3b records the second obstacle as follows:
    the type the constructor spine gives the projected argument mentions the
    PRECEDING ARGUMENTS, while [pdecl.(proj_type)] mentions the preceding
    PROJECTIONS of the scrutinee, and moving between the two is rule
    [cumul_proj], whose right endpoint is what is being typed.

    It is a circle only if the projection whose conversion is used is the one
    being typed. It is not: the substitution at index [j] mentions the
    projections at indices strictly below [j]. This is that conversion, at any
    index, and it costs nothing beyond the typing above: the rule's only
    premise is the projection's own typing, which [proj_typed] supplies from
    the scrutinee's. What a caller must bring is the typing of the ARGUMENT at
    the same type, so that the conversion has both ends typed and can carry a
    term or a type along; at index [j] that is the statement of the induction
    at every index below [j]. [proj_args_conv_subslet2_below] runs that
    induction.
```

## `pcuic/theories/PCUICBoundedProj.v` — Walk constructor arguments against projections in the declared context.

Original source comment at line 426:

```text
The walk this file exists for: the constructor's own arguments and the
    scrutinee's projections, related as two substitutions for the DECLARATION'S
    OWN context, at the constructor's universe instance on one side and the
    assigned type's on the other.

    The context is [arities ,,, ind_params ,,, skipn _ cstr_args], cut at the
    [j]-th field counted from the inside, and the two substitutions are
    [inds] at the two instances underneath, the parameters above it, and the
    fields against the projections on top. The base case is the parameter
    relation of PCUICBoundedIota.v composed with
    PCUICChainProdInj.conv_subslet2_inds; the step is where the induction on
    the projection index pays off, [proj_step_conv] providing the conversion
    at the index below and the induction hypothesis its right endpoint's
    typing.
```

## `pcuic/theories/PCUICCaseRight.v` — Type the right endpoint of case congruence.

Original source comment at line 2:

```text
The right endpoint of the case congruence, [CaseRightStatement].

    The rule compares the two predicates' parameters and indices down the
    inductive's DECLARED telescope, at the left predicate's instance, which is
    the telescope the two [case_side_conditions] walk with their [ctx_inst].
    PCUICCaseWalk.v reads that walk in the two shapes everything here is
    stated over, and nothing in this file needs type agreement or endpoint
    typing at the arguments: what it takes from conversion boundary is exactly two
    judgements about the rule's own premises, the right scrutinee's typing and
    the right return type's sorting, both at derivations strictly smaller than
    the case node's, so the [cumul_Case] case of conversion boundary can supply
    them from the bound it is given.

    The three components of the obligation are reached as follows. The right
    scrutinee is retyped at the right parameter spine by the congruence
    [PCUICCaseWalk.ind_app_conv_of_walk] at the inductive's declared sort. The
    left case type is sorted by [PCUICChainProdInj.pred_spine_typed], which is
    also where both predicate spines come from. And the two case types are
    related by reducing each to its own substituted return type
    ([PCUICCaseDiscriminator.beta_telescope]) and composing three steps in the
    middle: the return types' own comparison substituted, the move of the
    substitution, and the alignment of the two predicate contexts.
```

## `pcuic/theories/PCUICCaseWalk.v` — Read paired arguments along the declared inductive telescope.

Original source comment at line 2:

```text
Reading the two-sided walk down a declared telescope.

    [cumul_ctx_inst] compares two argument lists along ONE telescope, each
    pair at the type that telescope prescribes once the left-hand arguments
    so far have been substituted into it. It is what [cumul_Case] pins its
    predicate's parameter and index comparisons to, and what the two
    [case_side_conditions] walk with their [ctx_inst].

    Two readings of that walk are needed, and both are unconditional: as a
    [conv_arity_spine], which is the walk seen as a spine and is what a
    congruence at an application of the inductive consumes, and as a
    [conv_subslet2] over the declared context at the two instances, which is
    what the transports between the two predicate contexts consume. Each
    reading is the telescope's induction with one constructor per step; the
    substitution reading additionally takes the two [ctx_inst]s, since
    [conv_subslet2] carries a typing on each side and the walk carries
    none.
```

## `pcuic/theories/PCUICIndSpine.v` — Use decorated paths to retain sorting at every conversion step.

Original source comment at line 259:

```text
The DECORATED form, and the one to prefer.  The two occurrences of [Chain]
    become [typed_cumul_path], so the sorting of every step's target travels
    with the relation instead of being recovered from it, which is what made
    the undecorated form consume the specification's conversion-boundary theorem.
    The decoration covers TARGETS only, so the telescope's own sorting is an
    extra premise; every caller has it, the telescope being the declared type
    the arguments are applied to.

    [PCUICTelescopeChain.telescope_chain_app_sorted_of] proves this with no
    conversion boundary and no normalization, from rigid-head no-confusion and the
    decorated product injectivity [TypedProductPathInjectivity].

    The RESULT is sorted too, which the undecorated form has no reason to say.
    A client that applies several arguments in a row feeds this statement its
    own previous result as the next telescope, so without that the next source
    sorting would have to be recovered from the path, and recovering anything
    about a path's SOURCE is exactly what conversion boundary is for. With it the
    statement propagates, and
    [PCUICConstructSpine.construct_app_arity_spine_sorted] walks a whole
    constructor application on it.
```

## `pcuic/theories/PCUICIotaTyping.v` — Invert projection typing through a possible final conversion.

Original source comment at line 106:

```text
** The half that is not about the spine: inversion of [tProj].

    Only [type_Proj] and [type_Cumul] can conclude at a [tProj] subject, so
    the declaration, the scrutinee's inductive type and the passage from the
    projection's own type to the ambient one are read off the derivation by a
    plain induction, exactly as [PCUICCumulTypingCore.inversion_Const_consistent]
    does for [tConst].

    The last component is stated as a RETYPING FUNCTION rather than as a
    [cumulSpec0] derivation.  That is what the client needs, and it is also
    what makes the induction go through without any reflexivity lemma for
    typed conversion: the [type_Proj] case returns the identity, and the
    [type_Cumul] case post-composes one [type_Cumul] step.  Nothing is
    assumed.
```

## `pcuic/theories/PCUICOpenStatementsCore.v` — Retype the right case from mirrored predicate and branch premises.

Original source comment at line 76:

```text
Retype the right case using its mirrored predicate and branch premises,
   transporting the scrutinee to the right parameter spine and converting the
   resulting motive type to the left one.

   This is a THEOREM, PCUICCaseRight.case_right_of_endpoint_typing, and it is
   no longer an argument of [cumul_typing]: that file's [cumul_Case] case uses
   PCUICCaseRight.case_right_of_endpoints, which asks for two judgements about
   the rule's own premises instead, and reads them off the bound the size
   induction hands it. The statement is kept here because it is what the
   theorem's unbounded form proves, and because a caller with conversion boundary
   in hand may want it.

   The predicate's arguments are compared along the INDUCTIVE'S DECLARED
   telescope, at the left predicate's instance, which is the telescope
   [cumul_Case] pins its own comparison to and the one the two
   [case_side_conditions] walk with their [ctx_inst]. A free list of types
   here would leave each argument with two unrelated types, and moving the
   comparison from one to the other is type agreement, which is itself
   proved from conversion boundary.
```

## `pcuic/theories/PCUICSortedInjectivity.v` — Derive sorted constructor injectivity from Property 1.

Original source comment at line 2:

```text
Property 1 with its component conversions SORTED.

    [PCUICInjectivity.TypeCtorInjStatement] returns, for two products, an
    [eq_binder_annot], a domain conversion at some sort [s1] and a codomain
    conversion at some sort [s2], and nothing that types the components at
    those sorts. Every consumer needs that typing: [type_Cumul],
    [cumul_Cumul], reindexing a conversion at another sort and composing two
    conversions all take the target's typing at the conversion's own sort.
    Inverting the two products types the components at THEIR own sorts, which
    are not [s1] and [s2], and relating the two needs conversion boundary applied
    to a conversion injectivity produced, which is not a sub-derivation of
    anything and so is out of reach of the bounded conversion boundary of
    PCUICBoundedEndpoint.v. That is the whole reason this file exists.

    So the sorted form is assumed instead, as [SortedTypeCtorInjStatement].
    Three things about its status.

    It is a genuine strengthening of the assumption, and it is recorded in
    TO_REVIEW.md for review: under conversion boundary the two forms are
    equivalent, exactly as [PCUICTypeJoin.sort_coherence_of_type_agreement]
    makes sort coherence and type agreement equivalent, so it must not be
    counted as a weaker or independently established hypothesis.

    It is the form the semantics gives. The components of a logical relation
    at a product come with their typings; it is the passage through a bare
    [cumulSpec0] conclusion that forgets them.

    It is not assumed on top of the old form: [type_ctor_inj_of_sorted]
    recovers [TypeCtorInjStatement] from it by forgetting the decorations, so
    consumers of the old statement keep working and the development has ONE
    injectivity assumption, not two.

    Two of the four cases are repeated verbatim, and two are strengthened.
    The inductive case needs nothing: [conv_spine] already carries each
    product's sorting along the declared arity, so the parameter and index
    comparisons it returns are usable as they stand. Neither does the sort
    case, whose conclusion is a [compare_sort] and carries no conversion at
    all. The product case is the one this file is for, and the NEUTRAL case
    is strengthened in the same way, asking the two sides to be typed at the
    conversion's own sort rather than at sorts of their own.
```

## `pcuic/theories/PCUICSortedTelescope.v` — Applying an argument to a rigid telescope through sorted conversion.

Original source comment at line 2:

```text
Applying one argument to a rigid telescope that is convertible to a
    product, with every conversion SORTED.

    This is PCUICIndSpine.telescope_chain_app_sorted rephrased on
    PCUICBoundedEndpoint.sconv instead of on [typed_cumul_path], and proved
    from the sorted Property 1 of PCUICSortedInjectivity.v rather than from
    the decorated product injectivity that the algorithmic layer supplies.

    Why the change of vehicle. A [typed_cumul_path] decorates TARGETS only, so
    composing two of its edges at different sorts needs a sorting of the
    shared node at the second edge's sort, and that is conversion boundary. The
    walk over a constructor application composes such steps at every
    argument, which is why the path form of this statement could only be
    proved from the legacy algorithmic premises, and why the conversion-boundary
    residues that rest on it stayed open. A sorted conversion carries both of
    its endpoints, so composition costs only [SortCoherence] and injectivity's
    output is immediately usable.

    Two places would otherwise still want conversion boundary, and neither does
    here:

    - moving the argument from the application's domain to the TELESCOPE's
      domain, which is [typing_along_sconv] on the domain comparison that
      sorted injectivity returns;
    - sorting the result, which is the codomain comparison's own endpoint
      typings with the argument substituted, rather than a sorting recovered
      from a path afterwards.

    The definition branch is unchanged in substance: a let in the telescope is
    a zeta step, whose two ends are the [tLetIn] itself, typed by
    [type_LetIn_sort], and its reduct, typed by [substitution_let]. Both at
    the BODY's sort, not at the caller's, which is why the sort is generalized
    along with the telescope.
```

## `pcuic/theories/PCUICTelescopeChain.v` — Walk a telescope along decorated conversion paths.

Original source comment at line 433:

```text
The same walk on DECORATED paths, and with no [gaps].  Three differences
    from [telescope_chain_app_of], and they are the whole point:

    - the telescope's sorting is a PREMISE rather than something recovered
      from the path by [chain_left_typed], which is where conversion boundary
      entered; the induction threads it, the [tLetIn] branch replacing it by
      the zeta-reduct's sorting and the assumption branch not needing it
      again;
    - the [tLetIn] branch's fresh zeta step has the OLD source as its target,
      so that target must be sorted at the body's sort [sB], which is
      [type_LetIn_sort]; and the new source is sorted by [substitution_let]
      applied to the body's own judgement;
    - the argument's retyping at the telescope's domain is
      [typing_along_cumul_path] on the decorated domain path, not [type_chain].

    [letin_sort_inv_of] is now a theorem rather than a [gaps] consumer, so the
    definition branch costs nothing either, and the rigid-head fact is taken in
    its [wf_local] form, which its prover discharges without conversion boundary.
    Both premises are supplied, with no [gaps] and no normalization, by
    Conversion/PCUICChainProdInj.v.
```

## `pcuic/theories/PCUICTypeJoin.v` — Join two case-result types using the scrutinee index relation.

Original source comment at line 729:

```text
[case_type_join].  A match reads its conclusion type off the scrutinee's
    type, so two derivations read an index spine each; the parameters and the
    instance are the predicate's own and are shared.  Property 1 relates the
    two spines by [tca_Ind]'s [conv_spine] over the whole declared arity;
    [conv_spine_conv_subslet] makes it a [conv_subslet] over the parameters
    and indices together, and [conv_subslet_index_split] cuts off the index
    block under the parameter substitution.  The rest is
    [PCUICChainProdInj.branch_spine_subst_of]'s carrying of an index relation
    under the predicate: [case_predicate_spine_subst_split] cuts the predicate
    context at the scrutinee's binder, [conv_arity_spine_of_conv_subslet] walks
    the index block, the scrutinee is related to itself, and
    [cumul_mkApps_conv_arity_spine] applies the predicate to both.
```

## `pcuic/theories/PCUICValidity.v` — The typing boundary of types read from global declarations is handled separately.

Original source comment at line 135:

```text
** The five cases, named

    [validity_global] parks the five rules whose conclusion type is read off a
    global declaration.  Naming them one by one instead lets the induction take
    them as arguments, which matters for ONE of them: [type_Proj] can be closed
    from the induction hypothesis at the scrutinee, and a bundle stated over
    arbitrary well typed terms cannot express that.  See [ValidityProjStatement]
    below.

    All five are proved downstream, in PCUICValidityDecl.v, PCUICValidityCtor.v,
    PCUICValidityCase.v and PCUICValidityProj.v; they are stated here so that
    those files conclude at the name rather than at a copy of it.
```

## `pcuic/theories/PCUICValidityProj.v` — Instantiate projection parameters while retaining the record binder.

Original source comment at line 259:

```text
The same construction stopped ONE substitution short: the parameters go in,
    the record value does not, so the stored projection type becomes a type
    under the record binder.

    This is what symmetry of the record eta rule needs.  The removed legacy
    substitution audit had to move a projection comparison from the
    index [subst0 (t :: List.rev args) pdecl.(proj_type)@[u]] to the same with
    [u] in the head slot, and it does so by exhibiting both as instances of ONE
    term under a binder, which is exactly the term below.  [validity_Proj] is
    this lemma followed by [substitution0] at the scrutinee, and nothing here is
    new: the ingredients are the same [hProjType], [hIndParams] and
    [subst_instance_projection_context_gen].
```

## `pcuic/theories/Typing/PCUICRenameTyp.v` — Relate declared and instantiated case predicate contexts.

Original source comment at line 349:

```text
** [case_predicate_context] versus [inst_case_predicate_context]

    [type_Case] and the [case_*] records state the predicate/branch contexts as
    [case_predicate_context] / [case_branch_context], built from the global
    declaration, whereas [cumul_predicate] and [cumul_branches] state them as
    [inst_case_predicate_context] / [inst_case_branch_context], built from the
    predicate's own [pcontext].  Upstream only relates the two up to
    [eq_context_upto_names] ([PCUICAlpha.inst_case_predicate_context_eq]) and
    then transports [wf_local] along alpha, which needs [typing_alpha], i.e. a
    theorem downstream of renaming.  In fact the two contexts are *equal*: both
    take their binder names from [pcontext] and their types from the (equal, by
    [conv_pctx]) declaration types, so no alpha transport is needed.
```

## `pcuic/theories/Conversion/PCUICCumulTyping.v` — Conversion boundary for every conversion derivation, by size induction.

Original source comment at line 2:

```text
Conversion conversion boundary: every [cumulSpec0] derivation types both of
    its endpoints.

    This file merges what used to be three. Typing/PCUICCumulTypingProof.v
    carried the induction, PCUICCumulTyping.v the public wrappers that
    ASSUMED its conclusion, and Conversion/PCUICCumulTypingAssembly.v the
    application of the obligations that had become theorems. Keeping them
    apart forced the proved obligations to travel as hypotheses across the
    file boundary; merged here, below every one of their proofs, they are
    simply applied.

    [cumul_typing] closes every case of [cumulSpec0], and it takes NO
    reduction obligation at all: only unary normalization, sorted Property 1
    and the two declaration-telescope restrictions the conversion development
    already carries. The sort coherence the iota and projection routes are
    read with is applied rather than assumed, being
    Conversion/PCUICDeepTypeJoin.sort_coherence_deep from normalization.

    The recursion is on [PCUICCumulSize.cumul_size] rather than on the
    derivation, so a case may use conversion boundary at the derivations strictly
    below the one it analyses, which is [PCUICBoundedEndpoint.GapsBelow].
    Three cases do: [cumul_iota_rel], where
    [PCUICBoundedIota.iota_rhs_typing_below] types the reduct; [cumul_Case],
    where PCUICCaseRight.case_right_of_endpoints retypes the right match once
    the scrutinee premise's two ends and the right return type's sorting are
    read off the bound; and [cumul_proj], where
    [PCUICBoundedProj.proj_rhs_typing_below] types the projected argument.
    That is the whole reason for the change of induction: no other case needs
    it, and each of them takes its premises' conversion boundaries just as an
    ordinary induction would have handed them over.

    Everything else is applied rather than assumed. [cumul_fix] uses
    PCUICFixTyping.fix_rhs_typing; the irrelevant iota reduct comes from
    Conversion/PCUICIotaIrrelSubslet.iota_irrel_rhs through
    PCUICIotaTyping.iota_irrel_rhs_typing; the cofixpoint under a projection
    from Conversion/PCUICCoFixTyping.cofix_proj_rhs_typing; the cofixpoint
    under a match from PCUICCoFixCaseTyping.cofix_case_rhs_typing; and the
    projection type's substitution congruence from
    Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params, fed by
    [deep_ind_params_subslet].

    The irrelevant iota obligation takes the sorting of the case's result
    type as a premise rather than proving it, and the [cumul_iota_irrel]
    case below supplies it from the induction hypothesis on the rule's own
    conversion premise.
```

## `pcuic/theories/PCUICCumulSize.v` — Measure typing derivations through nested conversion premises.

Original source comment at line 196:

```text
** A size on [typing] that *does* descend into the [cumulSpec0] argument of
       [type_Cumul].

    [typing_size'] and [cumulSpec0_size] are morally mutually recursive, but
    they cannot be declared with [Fixpoint ... with ...]: [typing] and
    [cumulSpec0] are not a mutual inductive block -- [cumulSpec0] is a
separate* inductive that takes [typing] as a parameter, and [typing]
    mentions [cumulSpec0 typing] in [type_Cumul], i.e. [typing] is a NESTED
    inductive.  The knot is therefore broken by parameterisation:
    [cumulSpec0_size] takes the size on [typing] as an argument, and
    [typing_size'] instantiates it with itself.  Rocq's guard checker accepts
    this because it unfolds [cumulSpec0_size] and tracks nested subterms --
    the same mechanism that already makes [ctx_inst_size] / [branches_size]
    work inside the repo's [typing_size].
```

## `pcuic/theories/Conversion/PCUICConvCheck.v` — The neutral variable rule infers its type from a typing premise.

Original source comment at line 320:

```text
logrel-mltt's [var-refl], verbatim:

     var-refl : Γ ⊢ var x ∷ A -> x ≡ y -> Γ ⊢ var x ~ var y ↑ A

   The type comes from a TYPING premise and not from [nth_error Γ n].  That is
   the reference's own choice and it is kept deliberately; see the discussion
   at (O14), which records why reading the type off the context is the wrong
   repair for the non-principality it causes.  Two things it buys here.  The
   inferred type does not move under context conversion, so (O12) can be
   stated with the inferred type fixed, and the [cn_Rel] case of (O12) closes
   by [context_cumulativity_typing] alone, a typing premise being closed under
   conversion of its type by [type_Cumul].
```

## `pcuic/theories/PCUICBoundedEndpoint.v` — Use smaller conversion derivations as conversion-boundary induction hypotheses.

Original source comment at line 20:

```text
Conversion boundary, restricted to conversion derivations STRICTLY SMALLER
    than a bound. It is stated here rather than in PCUICOpenStatementsCore.v,
    the file that collects the development's open obligations, because it is
    not one: it is the form in which a case of [cumul_typing] may legitimately
    use the very theorem being proved. Consumers import it from here, so it is
    still written once.

    The bound is on [cumul_size], the measure of PCUICCumulSize.v that counts
    the conversion premise of [type_Cumul] and so decreases across both
    judgments.
```

## `pcuic/theories/PCUICBoundedIota.v` — Build the constructor-spine package from bounded conversion boundary.

Original source comment at line 224:

```text
The package itself, from inside conversion boundary.

    [PCUICChainProdInj.construct_ind_spine_conv] produces the same package
    from the algorithmic layer, on hypotheses that carry no size bound. This
    is the second producer, and it rests only on sorted Property 1, the two
    let-freeness restrictions and the caller's own side conditions: the
    instance's consistency and the arguments of the assigned type, which the
    case rule's [ctx_inst] supplies at [puinst]. Every consumer takes the
    package, so neither prover's hypotheses travel with it.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — The predicate context inherits telescope let-freeness.

Original source comment at line 4722:

```text
The predicate context is let-free when the declared telescope is.

    Stated on the telescope FACT at the one declaration rather than on the
    standing restriction, so that it needs neither [declared_inductive] nor
    [ind_telescope_let_free], and so that it can sit here, below both of the
    files that want it: Conversion/PCUICNormalDeep.v, which proves the deep
    normalization results, and Conversion/PCUICIotaIrrelSubslet.v, which
    must stay below the conversion-boundary assembly.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Package route A against the constructor-spine inversion.

Original source comment at line 4311:

```text
And route A, packaged against [construct_ind_spine_conv]: the constructor's
    own index spine, written in the form route B produces it, against the case's.
    In the DEGENERATE branch of that theorem's disjunction the two spines and
    the two instances are equal, so there is nothing to relate and the
    composition uses route B alone; the branch is returned as the equations it
    is, and not as a reflexive relation, because reflexivity would ask for a
    [subslet] of the index spine over the inductive's telescope that nothing in
    that branch supplies.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Split the predicate spine into indices and scrutinee.

Original source comment at line 4198:

```text
** Splitting a spine at a block

    The predicate's spine is the case's indices followed by the scrutinee, and
    the two blocks move for different reasons: the indices by the relation over
    the index telescope, the scrutinee by [construct_app_conv_ambient].  So the
    [arity_spine] has to be cut in two, and for a LET-FREE block the cut is
    canonical: the walk consumes one argument per declaration, so when the
    arguments of the first block run out the telescope is exhausted.  (With lets
    it would not be: a definition is consumed without an argument, so where the
    walk stands after a given number of arguments is not determined.)
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Sort the inductive application at the full constructor spine.

Original source comment at line 3902:

```text
** The inductive applied to a full spine, and its sort

    The other side of the scrutinee's entry: the type the ambient judgement
    gives the scrutinee is the inductive applied to the case's parameters and
    indices, and it too is sorted at the inductive's own sort.  The telescope is
    let-free by the standing restriction, so the [context_subst] any spine of the
    right length needs is [context_subst_assumption], and the [subslet] is the
    one the relation already carries.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Assemble the constructor conclusion over the inductive telescope.

Original source comment at line 3674:

```text
** The constructor's conclusion over the inductive's telescope

    Gluing the two halves.  The conclusion's spine is the parameters' own
    variables followed by the declared indices, and the inductive's telescope is
    the parameters followed by the indices, so the substitution [subslet_app]
    builds is the declared indices' substitution on top of the reversed extended
    list.  The parameter half is [subslet_to_extended_list_k], the index half is
    [cstr_indices_spine], and they meet because substituting a context by its own
    variables is the lift that [cstr_indices_spine] already carries.  This is the
    input that sorts the conclusion, and through it the scrutinee's entry of the
    predicate context.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Identify the two substituted index-telescope presentations.

Original source comment at line 3371:

```text
** The arithmetic

    Two cancellations identify the two presentations of the index telescope's
    types, and they cancel for two different reasons.  The ARGUMENT block of the
    substitution cancels against the [lift_context #|cstr_args|] that
    [on_cindices] carries: the lift is exactly what that block jumps over, which
    is why the invariant lifts at all.  The [inds] block cancels by CLOSEDNESS:
    [ind_indices] is typed under [ind_params] alone, so it mentions no inductive
    body and the block sits above every variable it has.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Relate predicate index contexts at two parameter spines.

Original source comment at line 3182:

```text
Relate the predicate's index context at two parameter lists and universe
   instances. The inductive telescope is typed without an arities context, so
   this transport needs no [inds] substitution.

   The parameters are asked for in the TWO-context form, which is what
   [conv_ctx_rel_subst] consumes and what a prover working at two instances
   has: its two parameter lists are typed one per instance, and moving either
   to the other's telescope is the step the two-context form exists to avoid.
   The one-context form is the corollary below, not the other way round.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Use the typed shape of the predicate for congruence.

Original source comment at line 3069:

```text
** The congruence at the shape a TYPING gives

    The outer assembly compares two applications of the case's [ptm], and what
    is in hand about [ptm] is a TYPING of the whole application, which
    [PCUICCongrRight.typing_spine_inv] inverts to a [typing_spine].  Unlike
    [arity_spine] that relation may change the type by a [tsp_cumul] step, so
    the conversion analogue has to mirror it, which it does with [cumul_Cumul],
    the rule [tsp_cumul] IS on the conversion side.  The final type is then the
    one the typing ends at, not one recomputed from a telescope, which is what
    the consumer needs: [branch_spine_subst_stmt] compares at the sort its
    caller supplies.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Transport a term from the declared context along the spine.

Original source comment at line 2866:

```text
** Moving a term of the declaration's own context

    The composition [conv_spine] calls for, in one lemma.  A term the
    DECLARATION types in a context of its own travels to [Γ] in two steps: the
    universe instance moves first, at the declaration's own context instantiated
    ([conv_typed2_ui_rel]), and the substitution moves second, along a relation
    between the two instantiations ([typing_subst_congr_list2]).  The first step
    is then pushed through the substitution by [conv_subslet_subst_conv] and
    [cumul_Trans] composes.  Both steps keep the type the UNPRIMED side
    prescribes, which is what makes the composition legal at a fixed index.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Relate the inductive substitution at two instances.

Original source comment at line 2760:

```text
** The [inds] substitution at two related instances

    [PCUICValidityCtor.subslet_inds] is this branch's plain [subslet] for
    [inds]; what the branch type's INDICES need is the two-context relation, the
    same substitution at two instances.  Nothing but [cumul_Ind] and the
    closedness of an arity enters: every entry is a [tInd] and every type is a
    closed arity, so the accumulated substitution does nothing to it, and the
    two sides never have to be retyped against each other.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — State the package relation over both universe instances.

Original source comment at line 1810:

```text
The same package with its argument relation stated over the telescope at
    BOTH instances. This is the form the branch context's transport actually
    consumes, and the form a prover that reads the right-hand arguments off
    the case's own [ctx_inst] can supply: those arguments come typed at the
    RIGHT instance, and asking for them at the left one would mean walking the
    assigned type's typing, which carries no size bound. [spine_data2_of_data]
    is the one-way bridge; the chain prover pays the instance move once, here,
    instead of leaving it to every consumer.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Package constructor-spine inversion at an assigned inductive type.

Original source comment at line 1771:

```text
What inverting a constructor application at an assigned inductive type
    yields, as a NAMED package. Two proofs produce it and they rest on
    different hypotheses: [construct_ind_spine_conv] below, from the
    algorithmic layer, and
    PCUICBoundedIota.construct_spine_data_below, from bounded conversion boundary
    and sorted Property 1. Everything downstream consumes the package, so
    neither prover's hypotheses travel with it; that is what lets the branch
    context's subslet be reached from inside the proof of conversion boundary.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Type the right instance using its own substitution.

Original source comment at line 1429:

```text
The RIGHT instance's typing, and this one needs no conversion boundary.
    Instance substitution types [t@[u1]] in its own context at its own type;
    the PREFIX's relation moves the context to [u0], and the type's own
    congruence moves the type.  Both are what the induction of
    [conv_ctx_rel_subst_instance] already has when it reaches a declaration:
    the prefix's relation is its induction hypothesis, and the type's
    congruence is a sort comparison at an assumption and the declaration
    type's own congruence at a definition.
```

## `pcuic/theories/Conversion/PCUICChainProdInj.v` — Instantiate a let-free context with its own variables.

Original source comment at line 87:

```text
** A context's own variables instantiate it

    The parameter half of what [cstr_concl_spine] below is missing.  Smashing
    does nothing to a let-free context, so
    [PCUICProjTypeValid.spine_subst_smash_inv] already says that such a context
    is instantiated by its OWN de Bruijn indices, and
    [context_subst_assumption_rev] identifies the substitution it produces with
    the reversed extended list.  Weakening underneath and lifting past an
    extension then put it where a consumer meets it, the lift being the identity
    on the context itself because the context is closed.
```

## `pcuic/theories/Conversion/PCUICCumulTyping.v` — Prove conversion boundary by induction on conversion size.

Original source comment at line 640:

```text
The step of the induction: conversion boundary at a bound, given it at every
    smaller bound.

    The recursion is on [PCUICCumulSize.cumul_size] rather than on the
    derivation, so that each case may use conversion boundary at the derivations
    STRICTLY BELOW the one it analyses, which is [GapsBelow]. Only
    [cumul_iota_rel] needs it; every other case takes its premises' endpoint
    typings, which is what an ordinary induction would have given it, and the
    size obligations are all [S] of a maximum over the premises.
```

## `pcuic/theories/PCUICBoundedIota.v` — Discharge the branch-spine statement using conversion boundary.

Original source comment at line 900:

```text
And the statement itself, from conversion boundary. [GapsBelow] holds at every
    bound once conversion boundary does, so the assembly applies to the caller's
    own derivation at its own size, and the bound never has to be tracked.

    What this file's route costs is visible in the hypotheses that are left:
    sorted Property 1, unary normalization, and the two let-freeness
    restrictions on the declared telescope. The sort coherence the route is
    read with is applied rather than assumed, being
    Conversion/PCUICDeepTypeJoin.sort_coherence_deep from that normalization.
    (O2), subject reduction and the sorted telescope chain, which
    [PCUICChainProdInj.branch_spine_subst_of] takes, are gone.
```

## `common/theories/Environment.v` — Environment extension varies in declaration order and universe strictness.

Original source comment at line 496:

```text
We define four notions of environment extension.  The two
      configurable bits are: is universe and retroknowledge extension
      strict ([Logic.eq]) or loose ([⊂_cs] / [Retroknowledge.extends]);
      and is declaration extension strict (fully order-preserving,
      i.e., new declarations are added only at the front) or lax
      (declarations may be reordered and added freely, as long as all
      new declarations with existing names come before the old ones
      with the same names, and the relative order of declarations with
      identical names is preserved).

      In most cases, we are actually interested only in duplicate-free
      environments, where the lax construction is equivalent to merely
      requiring that the lookup function agrees on all existing
      delcarations.  However, we formulate the property in a way that
      makes sense for duplicative environments so that strict
      declaration extension will always imply lax declaration
      extension.  (The lookup function prefers earlier / newer
      declarations over older ones.)

      We thus have the following implication structure:
<<<
┌-----------------------------┬------------------------┬---------------------------┐
|    univ/retro extension is: |        strict          |  lax                      |
├ declaration exension is ----┼------------------------┼---------------------------┤
|    lax                      |     extends_decls      →         extends           |
|                             |            ↑           ↗            ↑              |
|   strict                    | strictly_extends_decls → extends_strictly_on_decls |
└-----------------------------┴------------------------┴---------------------------┘
>>>
```

## `common/theories/EnvironmentTyping.v` — Projection types correspond to non-let constructor arguments.

Original source comment at line 1492:

```text
Each projection type corresponds to a non-let argument of the
        corresponding constructor. It is parameterized over the
        parameters of the inductive type and all the preceding arguments
        of the constructor. When computing the type of a projection for argument
        [n] at a given instance of the parameters and a given term [t] in the inductive
        type, we instantiate the argument context by corresponsping projections
        [t.π1 ... t.πn-1]. This is essential for subject reduction to hold: each
        projections type can only refer to the record object through projections.

      Projection types have their parameter and argument contexts smashed to avoid
      costly computations during type-checking and reduction: we can just substitute
      the instances of parameters and the inductive value without considering the
      presence of let bindings.
```

## `common/theories/EnvironmentTyping.v` — A positive constructor argument has a zeta-normalized inductive conclusion.

Original source comment at line 1334:

```text
A constructor argument type [t] is positive w.r.t. an inductive block [mdecl]
        when it's zeta-normal form is of the shape Π Δ. concl and:
        - [t] does not refer to any inductive in the block.
          In that case [t] must be a closed type under the context of parameters and
          previous arguments.
        - None of the variable assumptions in Δ refer to any inductive in the block,
          but the conclusion [concl] is of the form [mkApps (tRel k) args] for k
          refering to an inductive in the block, and none of the arguments [args]
          refer to the inductive. #|args| must be the length of the full inductive application.

      Let-in assumptions in Δ are systematically unfolded, i.e. we really consider:
      the zeta-reduction of [t].
```

## `common/theories/Kernames.v` — Identifiers and qualified names follow Rocq kernel conventions.

Original source comment at line 13:

```text
[Comment taken from Rocq's code]
    - Id.t is the type of identifiers, that is morally a subset of strings which
      only contains Unicode characters of the Letter kind (and a few more).
      => [ident]
    - Name.t is an ad-hoc variant of Id.t option allowing to handle optionally
      named objects.
      => [name]
    - DirPath.t represents generic paths as sequences of identifiers.
      => [dirpath]
    - Label.t is an equivalent of Id.t made distinct for semantical purposes.
      => [ident]
    - ModPath.t are module paths.
      => [modpath]
    - KerName.t are absolute names of objects in Rocq.
      => [kername]

    And also :
    - Constant.t => [kername]
    - variable => [ident]
    - MutInd.t => [kername]
    - inductive => [inductive]
    - constructor => [inductive * nat]
    - Projection.t => [projection]
    - GlobRef.t => global_reference

    Finally, we define the models of primitive types (uint63 and floats64).
```

## `pcuic/theories/PCUICAst.v` — Mutual inductive bodies follow the kernel entry representation.

Original source comment at line 1470:

```text
This is the representation of mutual inductives.
    nearly copied from [kernel/entries.mli]

  Assume the following definition in concrete syntax:

[[
  Inductive I1 (x1:X1) ... (xn:Xn) : A1 := c11 : T11 | ... | c1n1 : T1n1
  ...
  with      Ip (x1:X1) ... (xn:Xn) : Ap := cp1 : Tp1  ... | cpnp : Tpnp.
]]

  then, in [i]th block, [mind_entry_params] is [xn:Xn;...;x1:X1];
  [mind_entry_arity] is [Ai], defined in context [x1:X1;...;xn:Xn];
  [mind_entry_lc] is [Ti1;...;Tini], defined in context
  [A'1;...;A'p;x1:X1;...;xn:Xn] where [A'i] is [Ai] generalized over
  [x1:X1;...;xn:Xn].
```

## `utils/theories/canonicaltries/CanonicalTries.v` — Case analysis views a trie as empty or as a node.

Original source comment at line 311:

```text
We can view canonical tries as being of one of two (non-exclusive)
       cases: either [Empty] for an empty trie, or [Node l o r] for a
       possibly nonempty trie, with [l] and [r] the left and right subtrees
       and [o] an optional value.  These are exactly the two cases of
       the original implementation of tries (module [Original]).

       The [Empty] constructor and the [Node] smart function defined above
       provide one half of the view: the one that lets us construct values
       of type [tree A].

       We now define the other half of the view: the one that lets us
       inspect and recurse over values of type [tree A].  This is achieved
       by defining appropriate principles for case analysis and induction.
```

## `common/theories/EnvironmentTyping.v` — Fold over declarations to compute environment constraints.

Original source comment at line 220:

```text
One can compute the constraints associated to a global environment or its
      extension by folding over its constituent definitions.

      We make *only* the second of these computations an implicit coercion
      for more readability. Note that [fst_ctx] is also a coercion which goes
      from a [global_env_ext] to a [global_env]: coercion coherence would *not*
      be ensured if we added [global_constraints] as well as a coercion, as it
      would forget the extension's constraints.
```

## `common/theories/LoopChecking/Deciders.v` — Interpret valuations in the integers extended with infinity.

Original source comment at line 2715:

```text
The valution here is in 𝐙 + ∞:
  - clauses max (∞, ...) >= x are trivially valid.
  - clauses max ... >= ∞ are invalid.

  This corresponds  the fact that typing-boundary checking does compute
  all the "downward" consequences of its premises (say [x, y]),
  but will not consider unrelated max(v, x) expressions if [v] is
  not entailed by [x] or [y].
  I.e. such expressions can live arbitrarily high.
```

## `pcuic/theories/Conversion/PCUICAlgoConvCompleteness.v` — Transport weak-head judgments across context conversion.

Original source comment at line 899:

```text
The weak head judgments move along a conversion of the context. The
    normal forms of a derivation do not move on the nose (the type of a
    neutral is inferred from the context), but neutrality, weak head
    normality and weak head steps do, because the test of an irrelevant
    match is stable under the move. That stability is a consequence of the
    soundness of the deep comparison, proved in
    [PCUICAlgoConvInversion]; the completeness proof takes the move as
    a parameter.
```

## `pcuic/theories/Conversion/PCUICAlgoConvSpineTests.v` — State the index obligation through conversion boundary.

Original source comment at line 199:

```text
The same obligation through CONVERSION BOUNDARY instead, which is what
    PCUICBoundedIota.v's route buys: the interface above takes the algorithmic
    layer ((O8) at a sort, (O3)), the weak-head premises ((O2) and subject
    reduction) and the sorted telescope chain; this one takes conversion boundary,
    sorted Property 1, unary normalization, and the two let-freeness
    restrictions on the declared telescope. The sort coherence that route is
    read with is not on the list: PCUICBoundedIota.v applies
    Conversion/PCUICDeepTypeJoin.sort_coherence_deep to the normalization it
    now takes. Neither list contains the other, and both are recorded here so
    that a change on either side is visible.
```

## `pcuic/theories/Conversion/PCUICConvCheck.v` — Turn one weak-head strategy step into declarative conversion.

Original source comment at line 568:

```text
(O2) One STRATEGY step is a conversion in the declarative system: the
      workhorse of the easy direction.  Not free: every [whred1] rule has a
      matching [cumulSpec0] rule, but the [cumulSpec0] one carries typing
      premises that [whred1] does not, and concludes at the natural type of the
      redex rather than at an arbitrary [A].

      Stated at [whred1] rather than at [red1], which is what [red_typed_check] now
      carries.  That is strictly easier: [whred1] has no congruence under a
      binder and none inside a fixpoint's definitions, so the four cases
      ([fix_red_ty], [fix_red_body], [cofix_red_ty], [cofix_red_body]) that
      needed subject reduction simply do not arise.
```

## `pcuic/theories/Conversion/PCUICConvCheck.v` — Derive reflexivity of the shape-directed comparator.

Original source comment at line 523:

```text
Reflexivity is a THEOREM of this system and not a rule, and no statement
    parametric in [typing] can give it: every rule of [check_whnf] constrains
    the SHAPE of the type or of the subject, so reflexivity has to case on a
    weak head normal form, and producing one needs normalisation of the
    concrete [typing].

    It is [AlgoReflStatement] of Conversion/PCUICConvStatements.v, at the
    concrete [typing] and under [NormalizationIn Σ].
```

## `pcuic/theories/Conversion/PCUICConvCheckProps.v` — Classify neutral comparisons at a sort.

Original source comment at line 740:

```text
At a SORT type, a comparison of two neutral terms can only come from
      [cd_ne_type] or from proof irrelevance: nothing else at a sort type takes
      two neutral subjects.  [cd_ne_type] leaves its inferred type existential,
      which is the [M] below, so this is the case analysis (O4) performs at a
      sort.  Pinning that inferred type to the conclusion type instead BLOCKS
      (O4) here: moving the conclusion from [tSort s] to a strictly larger
      [tSort s'] means reapplying the rule, which then wants the comparison to
      be at [tSort s'] already.
```

## `pcuic/theories/Conversion/PCUICConvCheckProps.v` — Type the right subject of a comparison after reduction.

Original source comment at line 241:

```text
The RIGHT subject, at the same price.  [cc_red] reduces both subjects
      from the same reduced type and carries a typing for each, so the mirror
      of the proof above reads the right one off [r1] where that one reads the
      left off [r0].  This is what a client needs when it takes an algorithmic
      spine back to the specification and wants the entries' typings without
      the boundary theorem: the entries are compared at the declared
      telescope's types, which are not sorts, so [conv_check_at_sort_typed]
      does not apply and (O2) is the price.
```

## `pcuic/theories/Conversion/PCUICConvCheckSound.v` — Expand spine conversion into application congruence steps.

Original source comment at line 500:

```text
The chain of [cumul_App] steps that a [conv_spine] over the
    SPECIFICATION's conversion unfolds to.

    [cd_Ind] and [cd_Construct] cannot map one-to-one onto the
    specification's rules, which carry no spine: the head is compared bare and
    every argument is one [cumul_App] step.  [cs_cons] carries exactly what
    that rule asks for, the
    sorting of the product (which is [cumul_App]'s own paranoid premise,
    kept for the same reason [type_App] keeps it) and the argument comparison
    at its domain, and it recurses at the substituted codomain, which is
    [cumul_App]'s conclusion type.
```

## `pcuic/theories/Conversion/PCUICDeepNormalize.v` — Normalize well-typed terms with deep derivations.

Original source comment at line 2:

```text
Deep normalization as a function on well typed terms.

   [DeepNormalizationIn] supplies, for a term typed at a type whose sort is
   known, a normal form of the term and one of its type. The typing boundary supplies
   the sort, so [deep_normalize] needs a typing derivation and nothing else.
   Uniqueness of normal forms makes the result independent of the derivation,
   and [normal_derivation_to_conv] turns equal normal forms back into a
   conversion, given conversion boundary. Rejection additionally requires the
   explicit, still-open [DeepTypeComparisonComplete] obligation.
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Convert an emitted match to its field type.

Original source comment at line 768:

```text
The emitted match, typed at the field's type.

    [type_Case] gives it the motive APPLIED to the index spine; the
    substitution wants the motive's body. The two are related by
    [beta_telescope], whose spine comes from [case_predicate_spine_subst]
    and whose let-freeness is the standing telescope restriction. The
    predicate context is unchanged, since it depends only on the
    parameters, the instance and the binder names, all of which the emitted
    predicate shares with the rule's own.
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Identify the emitted match's branch context.

Original source comment at line 516:

```text
** The branch context of an emitted match

    [make_projections] builds each match with [cstr_branch_context] as its
    branch context, where the rule's own branch carries the branch's
    binders. The two are alpha-equivalent: both are [inst_case_context] of
    alpha-equivalent contexts, by [case_branch_context_eq] on each side.
    Neither well-formedness nor a declaration's TYPE sees binder names, so
    the comparison of section [Subst] can be read in either.
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Type an emitted match at the motive body.

Original source comment at line 461:

```text
** One entry, typed

    [type_Case] gives the emitted match its type at the motive APPLIED to
    the index spine; the substitution wants the motive's body. The two are
    related by [beta_telescope], whose spine comes from
    [case_predicate_spine_subst] and whose let-freeness is the standing
    telescope restriction. The predicate context is unchanged, since it
    depends only on the parameters, the instance and the binder names, all
    of which the emitted predicate shares with the rule's own.
```

## `pcuic/theories/Conversion/PCUICIotaIrrelSubslet.v` — Build the projection substitution from newest declarations first.

Original source comment at line 284:

```text
** The substitution

    [subslet] and [make_projections] peel the same end of the context, the
    most recent declaration, so the substitution is built by a plain
    induction and no telescope reversal is needed. Each step needs the entry
    typed at the field's type under the entries already built; by
    [context_subst_subst_expand_lets] that is exactly the type
    [make_projections] gives the entry, so the only thing not settled by the
    bookkeeping is the typing of one generated match.
```

## `pcuic/theories/Conversion/PCUICNormal.v` — Complete deep type comparison at weak-head normal types.

Original source comment at line 889:

```text
[DeepTypeComparisonComplete] restricted to WEAK HEAD NORMAL types.  The
    reduction phase of [deep_type] is free for this direction: [dn_red_type]
    carries the conversion between a type and its weak head reduct as a
    decoration, so the two reducts are convertible whenever the two sources
    are, and neither reduction sequence has to be inspected.  In particular
    the irrelevant iota steps inside those sequences are never looked at,
    which is what would otherwise make the statement circular: firing
    [dn_iota_irrel] needs the deep test to ACCEPT, while [cumul_iota_irrel]
    only supplies the declarative guard.
```

## `pcuic/theories/Conversion/PCUICNormal.v` — Assume finite deep normalizations for well-typed terms.

Original source comment at line 651:

```text
This is the new normalization assumption, stated independently of
    accessibility of the old reduction. It gives finite deep derivations,
    including the recursive normalization calls needed by irrelevant iota.
    Types and inhabitants have separate operations, as in the artifact's
    normalization judgments. The term operation returns both normal forms.
    Explicit sortings avoid assuming the typing boundary of typing at this stage.
    This asserts existence of normal forms only. In particular, it does not
    assume that declaratively convertible terms have equal normal forms.
    Type-constructor injectivity (Property 1) is a separate hypothesis,
    [PCUICNormalInjectivity.DeepTypeCtorInjStatement].
```

## `pcuic/theories/Conversion/PCUICNormal.v` — Record the typed singleton-elimination situation.

Original source comment at line 64:

```text
The well-typed singleton-elimination situation, before deciding the
    conversion side condition. In particular, this record contains neither
    a conversion proof between the two types nor its negation. Both lists
    are explicitly singletons; merely finding their zeroth element does not
    express uniqueness. The sortings are the preconditions for normalization.
    [case_comparison_left] lives under the BRANCH context, as in cumul_iota_irrel.
    [ic_relevance] is the operational selector; [ic_irrelevant] remains a
    typing certificate for the unchanged declarative iota rule.
```

## `pcuic/theories/Conversion/PCUICNormalComparison.v` — Reduce term comparison to type comparison.

Original source comment at line 2:

```text
Reduction of term-comparison completeness to type-comparison completeness.
    A fresh variable [P : A -> SProp] turns a conversion [t = u : A] into
    [P t = P u : Prop]. The normal forms of these neutral types retain the
    normal forms of their arguments. Injectivity of weakening then recovers
    the original comparison. No normalization-existence or conversion-boundary
    assumption is used in this bridge: the caller supplies both derivations.

    This does not prove type-comparison completeness from Property 1. That
    remaining obligation is stated explicitly in the theorem's signature.
```

## `pcuic/theories/Conversion/PCUICNormalCompleteness.v` — Prove normal-form comparison complete from the closure lemma.

Original source comment at line 3:

```text
Completeness of the comparison of normal forms, from the closure lemma
    (section 3.3 of [COMPLETENESS_PLAN.md]). The cases are proved one by one
    here, and assembled by induction on the declarative derivation once they
    are all available. The computation rules are weak-head steps, which
    normalization is deterministic under; the congruences of the formers go
    through related closures ([complete_app] of PCUICNormalDeep.v); the
    congruences of binders compare the two bodies in the two extended
    contexts, which the closure lemma relates.
```

## `pcuic/theories/Conversion/PCUICNormalDeep.v` — Relate inferred types of related neutral terms.

Original source comment at line 3200:

```text
The link between the inferred types of two related neutrals whose types
    are reducts of related ones. A derivation may end at a REDUCT of the
    type it computes, and [clos_rel] is not stable under reduction; but a
    term and its weak-head reduct have the same normal form, so the deep
    lemma at the two unreduced types gives the equality that
    [clos_rel_of_nf] turns back into a closure from the left reduct. The
    right end of the link is weak-head agreement, which its own reduction
    supplies.
```

## `pcuic/theories/Conversion/PCUICNormalDeep.v` — Instantiate a related body under lifted substitutions.

Original source comment at line 3134:

```text
A body related in a context extended by [Ξ], lifted past an extension
    [Θ] and instantiated by two related substitutions of the lifted [Ξ],
    stays related. This is the step that takes the two return types of two
    related matches to the two reducts of their branch types: [Ξ] is the
    predicate context, [Θ] the branch context, and the substitution the one
    [branch_type_spine_subst] supplies. The renaming that inserts [Θ]
    between [Δ] and [Ξ] is the same on both sides, which is what
    [clos_rel_rename] asks for.
```

## `pcuic/theories/Conversion/PCUICNormalDeep.v` — Relate telescope applications argument by argument.

Original source comment at line 287:

```text
Related telescopes along related arguments: at each argument the two
    types reduce to products with related domains and codomains, and the
    tails are the codomains instantiated with the arguments. The tails are
    only asked to be related once the arguments are known to be related
    closures, which the deep lemma establishes from their normal forms. For
    the spine of data this is read off the two source derivations, component
    by component, so that no comparison of universe instances of a declared
    type is needed.
```

## `pcuic/theories/Conversion/PCUICNormalEta.v` — Build the eta body of a source at a product type.

Original source comment at line 2:

```text
The eta-body of a source at a product type.

   A relevant term at a product type has an eta-long normal form whose body
   is the normal form of the term applied to the bound variable. So such a
   source absorbs an argument: [tApp g.[σ] a] is the instance
   [(tApp (lift0 1 g) (tRel 0)).[a ⋅ σ]] of a source whose normal form is
   that body ([COMPLETENESS_PLAN.md], section 3.2, granularity forced by
   eta). The derivation stores the body for the weak-head normal form of the
   term; it is expanded along the lifted reduction.
```

## `pcuic/theories/Conversion/PCUICNormalEval.v` — Reduce inside weak-head evaluation positions.

Original source comment at line 2:

```text
Reductions inside evaluation positions.

   When a term is stuck on an eliminator, the steps the machine takes inside
   the principal position are collected into a reduction of that position,
   whose size is bounded by the size of the whole reduction. The closure
   lemma ([COMPLETENESS_PLAN.md], section 3.2) applies its induction
   hypothesis to the collected reduction. This file treats the function
   position of an application.
```

## `pcuic/theories/Conversion/PCUICNormalHeadRel.v` — Present weak-head normal closures of related terms.

Original source comment at line 2:

```text
Presentation of a weak-head normal closure.

   If the left term of a related pair is weak-head normal, at a rigid type,
   the right term reduces to a weak-head normal form with the same head: an
   equal sort, a product with related domain and codomain, or a neutral
   spine with related arguments ([COMPLETENESS_PLAN.md], section 3.2). This
   is the second instance of the closure analysis of
   [PCUICNormalSimTerm.v]; the deep lemma consumes it rule by rule.
```

## `pcuic/theories/Conversion/PCUICNormalInjectivity.v` — Sort both component conversions of a product.

Original source comment at line 42:

```text
The product's components come SORTED: each conversion carries its two
   endpoints, typed at the sort it is indexed by. Without that the
   conclusion is unusable by a proof that runs inside conversion boundary,
   since [type_Cumul], [cumul_Cumul] and reindexing all want the target
   typed at the conversion's own sort, and inverting the two products
   types the components at THEIRS. This is a strengthening of the
   assumption, recorded in TO_REVIEW.md; it is the form the semantics
   gives, the components of a logical relation at a product coming
   typed.
```

## `pcuic/theories/Conversion/PCUICNormalInst.v` — Instantiate weak-head reductions under a typed substitution.

Original source comment at line 2:

```text
Instantiation of the weak-head machine.

   A weak-head step of the deep machine is preserved by a well-typed
   substitution, except that unfolding a local definition may be absorbed by
   the substitution ([usubst] lets it send a let-bound variable to the
   instance of its body), in which case the two instances are equal. The
   irrelevant-match step depends on a comparison of normal forms; its
   instance is a hypothesis here, discharged by the closure lemma
   ([COMPLETENESS_PLAN.md], section 3.2, step 2).
```

## `pcuic/theories/Conversion/PCUICNormalRename.v` — Preserve context well-formedness under binder renaming.

Original source comment at line 410:

```text
** Binder names

    A context that differs from a well formed one only in its binder names is
    itself well formed. Upstream this is a corollary of [typing_alpha], which
    this branch does not have; here it is the IDENTITY renaming, applied
    declaration by declaration, which is why it belongs with the renaming
    hypothesis rather than with the deep normalization results that first
    needed it.
```

## `pcuic/theories/Conversion/PCUICNormalSim.v` — Simulate a weak-head step between related closures.

Original source comment at line 2:

```text
One-step simulation between related closures.

   If the left closure, applied to a spine of related arguments, takes a
   weak-head step, the right one reduces to a closure related to the reduct
   ([COMPLETENESS_PLAN.md], section 3.2). The statement measures nothing. It
   is proved by induction on the closure of the HEAD: when the head is an
   instance of a neutral source, the variable at the head of the source is
   looked up in the substitution and the arguments of the source join the
   spine, so the left term does not change and the entry closure, a
   sub-derivation, takes over.
```

## `pcuic/theories/Conversion/PCUICNormalSimTerm.v` — Analyze a closure at a rigid type.

Original source comment at line 496:

```text
* Analysis of a closure at a rigid type

    The induction on the closure of the head, with the lookup of head
    variables, the absorption of arguments at product types and the reduction
    of sources, for an abstract conclusion [Q] about the two terms. The
    leaves are hypotheses: the left term steps to a related one, the right
    term may be reduced, the head is a variable of the context, or the head
    is an instance of a canonical source. The one-step simulation and the
    presentation of weak-head normal forms are instances.
```

## `pcuic/theories/Conversion/PCUICNormalSimTerm.v` — Simulate a related term source and its argument spine.

Original source comment at line 2:

```text
Simulation for an instance of a term source.

   A weak-head neutral source at a product type absorbs the arguments of the
   spine one by one ([PCUICNormalEta.v]) until its type is not a product;
   there its normal form is a neutral one, the right source reduces to a
   neutral with the same head variable, and [sim_neutral] applies. The
   variable at the head of the source is never an absorbed one, so only the
   entries of the original substitution have to simulate.
```

## `pcuic/theories/Conversion/PCUICNormalSize.v` — Measure normalization derivations for the closure proof.

Original source comment at line 2:

```text
The size of a normalization derivation.

   The closure lemma ([COMPLETENESS_PLAN.md], section 3.2) is proved by
   induction on the size of the derivation of the left instance, then on the
   closure of the head, then on the source derivation. The size counts the
   rules of the derivation. It is defined by tactic, one successor plus the
   sizes of the premises that are derivations, so that it follows the rules of
   [normal_derivation] without listing them.
```

## `pcuic/theories/Conversion/PCUICNormalSource.v` — Replace related sources by their weak-head reducts.

Original source comment at line 2:

```text
Sources of related closures.

   A source may be replaced by a weak-head reduct of itself: the reduct has
   the same deep normal form ([PCUICNormalTransport]), and it is typed because
   a step of the machine is a declarative conversion ([HeadSound], a theorem
   of the final assembly, taken here as a hypothesis to avoid an import
   cycle) whose endpoints are typed ([CumulTypingStatement]). A neutral
   source does not step. Every source has a weak-head normal form, recorded
   in its derivation.
```

## `pcuic/theories/Conversion/PCUICNormalTransport.v` — Transport deep derivations along weak-head reduction.

Original source comment at line 2:

```text
Transport of deep derivations along weak-head reduction of the subject.

   A term and its weak-head reducts have the same deep normal form: the
   derivation starts by reducing to the weak-head normal form, which is unique.
   The closure lemma ([COMPLETENESS_PLAN.md], section 3.2) measures only the
   left derivation, and moves the right-hand side freely along reductions
   with these lemmas. The reduct or the expansion is typed by the caller (it
   is an instance of a typed source), so no subject reduction is used: the
   conversion decoration of the new reduction phase comes from
   [deep_whred_typed_sound].
```

## `pcuic/theories/Conversion/PCUICNormalUnivDet.v` — Compare reductions along certified paths.

Original source comment at line 649:

```text
* Reductions along certified paths

    A step of one side cannot be mirrored on the other: steps carry typing
    premises, and typing does not transfer along [ueq]. Reductions are
    therefore compared along paths whose steps are certified: the term that
    steps has no weak-head normal form equal to it up to universes. The
    certificates come from the derivations, and determinism of the reduct
    then follows from [udet_step] alone.
```

## `pcuic/theories/Conversion/PCUICNormalUnivDet.v` — Normalization is deterministic up to universe equivalence.

Original source comment at line 2:

```text
* Determinism of normalization up to universes

    Two terms that are equal up to equivalent universes have normal forms
    that are equal as normal forms. The proof follows the determinism of
    normalization ([normal_derivation_det]), with the two derivations about
    related terms rather than identical ones. This is what relates two
    instances of a declared term at universe instances with equal normal
    forms, which the closure lemma needs for the types of constants and the
    types of projections.
```

## `pcuic/theories/Conversion/PCUICOnFreeVarsSpec.v` — Track free variables in each part of a case term.

Original source comment at line 221:

```text
** openness of the pieces of a [tCase] node

    Shared by cases 13 ([cumul_Case]), 20 ([cumul_iota_rel]) and 21
    ([cumul_iota_irrel]), which all carry the full [type_Case] premise set.
    The two [test_context_k] conjuncts of [on_free_vars] on [tCase] are facts
    about the global environment ([ind_predicate_context] /
    [cstr_branch_context] are closed w.r.t. the number of parameters),
    transported along the [eq_context_upto_names]es of [conv_pctx] / [brs_ty]
    by [closedn_ctx_alpha].
```

## `pcuic/theories/Conversion/PCUICSortRelevance.v` — Pair each conversion chain with its sorting decoration.

Original source comment at line 296:

```text
A chain paired with its decoration. This is the form clients should take
    and return: the decoration is exactly what [type_Cumul] hands out when a
    chain is read off a typing derivation, and carrying it means no consumer
    has to recover the target sortings from the chain alone, which is what
    would need the specification's conversion-boundary theorem.

    The definition and its structural lemmas live here, beside [Chain] and
    [chain_target_sortings] they wrap. The two operations that need
    substitution, and the injectivity statement phrased on these paths, are in
    PCUICTelescopeChain.v, where the corresponding chain lemmas live.
```

## `pcuic/theories/Conversion/PCUICValueShape.v` — The irrelevant-match case requires singleton elimination.

Original source comment at line 212:

```text
The irrelevant match.  Missing: that a well typed match on an IRRELEVANT
    inductive is a singleton elimination, so that its typing derivation
    assembles into an [irrelevant_case_data]; with that, the deep test decides
    it, by [PCUICNormal.decide_irrelevant_case].  This is the same kind of
    residue as [case_ctor_fires]: what an inversion of the [tCase]'s typing
    plus the singleton condition on an [SProp] inductive supply.  It is stated
    with the data existential rather than as a [whne], so that the blocked
    outcome stays the syntactic [irrel_block].
```

## `pcuic/theories/Conversion/PCUICWeakHead.v` — Global well-formedness makes constant lookup unique.

Original source comment at line 528:

```text
[wf Σ] is needed only for [wh_delta]: [declared_constant] is membership in
    the declaration list, so two declarations for the same name coincide only
    because a well formed environment has no duplicate names.

    Nothing else is needed, and in particular not [relevance_exclusive]:
    [wh_iota] and [wh_iota_irrel] are separated by the OPERATIONAL selector
    [inductive_relevance], a function of the case info alone that needs no
    typing argument, rather than by the relevance of the scrutinee's TYPE.
    This is the same trade
    [PCUICNormalReduction.normal_derivation_step_deterministic] makes.
```

## `pcuic/theories/Conversion/PCUICWeakHead.v` — Classify the ways a fixpoint can remain stuck.

Original source comment at line 47:

```text
A stuck fixpoint, in the four ways it can be stuck: no unfolding, too few
    arguments, a recursive argument that is itself neutral, or an IRRELEVANT
    recursive declaration.  The fourth reads its relevance where
    [PCUICNormal.dn_whne_fix_irrel] reads it, off the inductive of the
    recursive argument in the fixpoint's declared telescope, so it is a
    function of [mfix] and [idx] alone.  It needs no normal form premise on
    the argument: [wh_fix] and [wh_fix_arg] both select on the SAME selector
    at [Some Relevant], so neither fires here whatever the argument does.
```

## `pcuic/theories/Conversion/PCUICWhnfTypeShape.v` — Discharge the cofixpoint residue using its arity and typing.

Original source comment at line 317:

```text
And that residue is discharged from the SAME two hypotheses the
    constructor case already uses.  [wf_cofixpoint_ind_arity] of
    Conversion/PCUICTypeShape.v reads the [ind_arity] shape of a cofixpoint's
    declared type off [check_one_cofix], which is the exact analogue of
    [ind_arity_type_of_constructor] at the other head, and the rest of the
    argument is [no_ctor_spine_type_at_sort_from] line for line.  So the
    cofixpoint half of [whnf_type_shape] costs NOTHING new: it rests on
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv], which
    Conversion/PCUICTypeShape.v already parks for the constructor half.
```

## `pcuic/theories/Conversion/PCUICWhnfTypeShape.v` — Map cofixpoint spine shapes to arity reachability.

Original source comment at line 281:

```text
** The cofixpoint residue costs nothing new either

    The three constructors of [cofix_spine_type] map one to one onto the three
    of [arity_reach] of PCUICRecordEta.v, exactly as [ctor_spine_type]'s do,
    and the base case goes through [wf_cofixpoint_ind_arity] of
    Conversion/PCUICTypeShape.v where the constructor case goes through
    [ind_arity_type_of_constructor].  So the cofixpoint half of
    [whnf_type_shape] reduces to [arity_reach_not_sort], the SAME single
    residue the constructor half already reduces to, rather than to the pair
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv].
```

## `pcuic/theories/Conversion/PCUICWhnfTypeShape.v` — Handle heads typed at their declared types.

Original source comment at line 182:

```text
** The three heads whose rule concludes at the DECLARATION's own type

    [cn_Const], [cn_Fix] and [cn_CoFix] conclude at [cst_type@[u]] and at
    [decl.(dtype)], which is exactly where [type_Const], [type_Fix] and
    [type_CoFix] conclude.  So reflexivity at these heads needs the BASE of the
    chain and nothing about its endpoint: no residue, unlike [cd_Sort] and
    [cd_Prod], whose rules conclude at an arbitrary [tSort S] under a bound.

    Each is the same two case induction as [typing_prod_type]: only the
    head's own rule can introduce it and only [type_Cumul] can re-index it,
    and here the [type_Cumul] case simply passes the base through.
```

## `pcuic/theories/Conversion/PCUICWhnfTypeShape.v` — Recover product component sorts from a product typing.

Original source comment at line 135:

```text
** The typing half at a PRODUCT

    Reflexivity's [cd_Prod] branch needs, from [Σ ;;; Γ |- tProd na A B : tSort S],
    the two sorts of the domain and the codomain WITH their typing premises, and
    the bound [compare_sort Σ Conv (Sort.sort_of_product s1 s2) S].  Only
    [type_Prod] can introduce a product and only [type_Cumul] can re-index it,
    so the same two case induction applies, and the base of the chain carries
    exactly [type_Prod]'s premises, which are exactly [cd_Prod]'s.  That is the
    mirroring between the two systems paying off: nothing has to be
    reconstructed, only carried.
```

## `pcuic/theories/PCUICCaseWalk.v` — Form the predicate context in the declaration's environment.

Original source comment at line 222:

```text
The predicate context is well formed in the DECLARATION's own environment,
    parameters included. This is [PCUICProjTypeValid.wf_projection_context_gen]
    with the indices kept: the [as] binder's type is the inductive applied to
    the whole telescope's own variables, which is typed by the telescope's
    spine against its own [to_extended_list]
    ([PCUICProjTypeValid.spine_subst_smash_inv]) at the abstract instance. The
    let-freeness of the telescope is what makes the smashing and the
    let-expansion in [ind_predicate_context] disappear, so that the context is
    the telescope with one declaration on top.
```

## `pcuic/theories/PCUICConstructSpine.v` — Exclude impossible heads at an inductive type.

Original source comment at line 819:

```text
The second is [no_junk_at_ind] of Conversion/PCUICValueShape.v (a sort, a
    product, a lambda and an inductive application do not inhabit an inductive
    type) together with the one shape that file's [elim_scrutinee] leaves
    open here, a COFIXPOINT at an inductive type: [wh_cofix_case] and
    [wh_cofix_proj] consume it at a [tCase] and a [tProj], but the fixpoint
    rule has no such escape, so it has to be excluded outright.  Upstream that
    is [PCUICClassification]'s "a cofixpoint's type is coinductive" plus
    [not_isCoFinite]; neither file is on this branch.
```

## `pcuic/theories/PCUICConstructSpine.v` — Use the constructor spine to type the projected field.

Original source comment at line 770:

```text
** Projection.

    Here the spine fact is used twice: to know that the constructor is one of
    the record's, hence (the record having a single constructor) the zeroth,
    and to know that its spine is long enough for the projected argument to be
    there.  [on_declared_projection] supplies both record invariants,
    [ind_ctors idecl = [cdecl]] and [proj_arg < context_assumptions
    (cstr_args cdecl)].  [wh_proj] has no relevance premise, so the escape of
    the statement is not used.
```

## `pcuic/theories/PCUICConstructSpine.v` — Read constructor indices from the case's context instance.

Original source comment at line 591:

```text
Everything upstream's [Construct_Ind_ind_eq] reads off the typing of a
    constructor application at an applied inductive type, except the
    identification of the INDICES, which needs the [ctx_inst] premise of
    whatever consumes it and is not part of this statement.

    [nindices] is the length of the spine of the TYPE; [args] is the spine of
    the TERM.  The two are counted separately because they count different
    things: the type carries the parameters and the constructor's indices, the
    term carries the parameters and the constructor's arguments.
```

## `pcuic/theories/PCUICConstructSpine.v` — Track the substitution built by the constructor spine.

Original source comment at line 453:

```text
** Tracking the substitution the spine builds

    [arity_spine_ind_concl] records only the LENGTH of the residual conclusion
    spine.  What the constructor's parameters need is its CONTENT: the residual
    is the declared conclusion with the telescope substituted, and the
    substitution is the one [context_subst] names.  These two build a
    [context_subst] at the OUTERMOST declaration, which is the direction the
    spine is consumed in and the opposite of the one [context_subst] recurses
    in.
```

## `pcuic/theories/PCUICConstructSpine.v` — The decorated spine walk carries each endpoint's sorting.

Original source comment at line 295:

```text
The same walk on the DECORATED statement, and the reason that statement
   returns a sorting: this induction has to hand its own previous endpoint back
   to [telescope_chain_app_sorted] as the next telescope, so it carries that
   endpoint's sorting as part of its invariant. Nothing else is needed. The
   path is decorated by the relation's own premises, [cat_cumul] carrying the
   typing of the new type at the step's sort, which is exactly what a
   [type_Cumul] supplies; and the first endpoint, the constructor's declared
   type, is sorted by [PCUICValidityCtor.validity_Construct]. So no endpoint
   typing is used here either.
```

## `pcuic/theories/PCUICConstructSpine.v` — The substituted constructor argument telescope is the branch context.

Original source comment at line 229:

```text
The constructor's ARGUMENT telescope, once its own parameters are
    substituted, IS the branch context that [case_branch_context] builds, at
    those parameters and that instance.  Both sides are
    [cstr_args cdecl] with the [inds] substitution and the instance applied;
    what separates them is that [cstr_branch_context] expands the parameters'
    lets first and carries the declaration's ABSTRACT instance, which
    [subst_instance_id_mdecl] turns back into [u].

    The [assumption_context] on the parameters is the restriction already in
    force upstream of here: [conv_spine] cannot walk past a let in the declared
    telescope either.
```

## `pcuic/theories/PCUICCumulSize.v` — Use the fixpoint context induction premise at the conjoined relation.

Original source comment at line 378:

```text
[typing_ind_env] hands [PΓ Σ (Γ ,,, fix_context mfix)] over in its two
      fixpoint cases; this is that premise at the conjoined relation.  It comes
      from exactly the same place: [typing_wf_local] of the first [on_def_body]
      derivation, whose size is below the [all_size] of the whole [All].  The
      empty [mfix] has no such derivation, and is covered instead by the
      [wf_local] of [Γ] itself, since [fix_context [] = []]; that case is what
      the [mfix = [] -> types = []] premise is for (the caller discharges it by
      computation, [types] being [fix_context mfix] at all four call sites).
```

## `pcuic/theories/PCUICIndSpine.v` — The one-instance parameter lemma includes a sorting premise.

Original source comment at line 537:

```text
The primitive form, at ONE instance.  Not a restatement of
    [IndParamsStatement]: it carries a premise that statement does not, the
    sort of [c]'s type, and it is stated at an instance because that is how the
    [type_Proj] case of [typing_ind_env] can supply it.  That case hands over

      [P Σ Γ c (mkApps (tInd p.(proj_ind) u) args)]

    for the very [Γ], [u], [c] and [args] of its conclusion, so with [P] taken
    to be [isType] the induction hypothesis IS this premise, at exactly this
    instance and no other.
```

## `pcuic/theories/PCUICIndSpine.v` — Reduce the telescope walk to conversion properties.

Original source comment at line 250:

```text
PCUICTelescopeChain.v reduces this to THREE facts about the conversion
    relation alone, none of which mentions a telescope, a spine or a
    declaration: injectivity of [tProd] along a chain, that a rigid codomain
    does not chain-convert to a product, and that a [tLetIn] typed at a sort
    has its body sorted.  Everything else the statement asks for, the typings
    the two [arity_spine] binder constructors carry, the retyping of the
    argument at the domain the telescope presents, the substitution of the
    codomain relation and the [tLetIn] step, is discharged there.
```

## `pcuic/theories/PCUICInjectivity.v` — The shape assumption subsumes the separate head-shape obligation.

Original source comment at line 425:

```text
** What the assumption subsumes

    [WhnfTypeShapeStatement] of Conversion/PCUICConvStatements.v, which
    Conversion/PCUICWhnfTypeShape.v derives from [arity_reach_not_sort] and
    [no_prod_chain_to_sort], is the REFLEXIVE instance of this assumption: read
    it at [T' := T] with [cumul_Refl] supplying the conversion, and the four
    constructors of [type_ctor_agree] give the four shapes directly.

    So a consumer that assumes Property 1 does not have to assume the shape
    statement as well, and the two residues the shape statement reduces to are
    subsumed by it, not additional to it.
```

## `pcuic/theories/PCUICInjectivity.v` — Compare weak-head and deep constructor-injectivity statements.

Original source comment at line 106:

```text
The statement is the counterpart, over the weak-head normal forms of
    [PCUICWeakHead], of [DeepTypeCtorInjStatement] over the active ones.
    The two presentations coincide rule by rule ([whnf_to_deep],
    [deep_to_whne]), and the two agreement predicates differ only in the
    presentation their neutral case names, so the assumed deep statement
    gives this one. Direct injectivity and no-confusion below take only
    [TypeCtorInjStatement]; later chain consumers retain their explicit
    additional hypotheses.
```

## `pcuic/theories/PCUICIotaTyping.v` — Invert case typing through a possible final conversion.

Original source comment at line 175:

```text
** Inversion of [tCase].

    As for [tProj]: only [type_Case] and [type_Cumul] conclude at a [tCase]
    subject, so all of [type_Case]'s premises are read off the derivation by a
    plain induction, and the passage from the type [type_Case] concludes at to
    the ambient one is returned as a retyping function rather than as a
    [cumulSpec0] derivation, which is what makes the induction go through with
    no reflexivity lemma.  Nothing is assumed.
```

## `pcuic/theories/PCUICOpenStatementsCore.v` — Retype beta reducts at the application type.

Original source comment at line 106:

```text
(G9) Beta, as a RETYPING rather than a conversion.  Under induction on
    typing the redex arrives as [type_App]'s conclusion, so the lambda is
    typed at the application's product and not at one of its own, and closing
    the case needs inversion of a [tLambda] typing, injectivity of [tProd] for
    [cumulSpec0] and congruence of substitution.  The note on
    [beta_obligation] in Conversion/PCUICConvCheckSound.v says why none of the
    three is available; this is that obligation with the conversion replaced
    by the retyping it is used for.
```

## `pcuic/theories/PCUICOpenStatementsCore.v` — Projection conversion boundary follows by constructor-spine inversion.

Original source comment at line 54:

```text
(G2e) Projection.  This one IS an inversion: the argument's type has to
    be read off the constructor spine.  It is a THEOREM,
    PCUICBoundedProj.proj_rhs_of_endpoint, and it is no longer an argument of
    [cumul_typing]: that file's [cumul_proj] case uses
    PCUICBoundedProj.proj_rhs_typing_below, which reads the spine off the
    bound the size induction hands it, exactly as the relevant iota case
    does.  The statement is kept here because it is what the theorem's
    unbounded form proves, and because a caller with conversion boundary in hand
    may want it.
```

## `pcuic/theories/PCUICProjFieldSort.v` — Propositional records have propositional constructor arguments.

Original source comment at line 61:

```text
Singleton elimination: the single constructor of a propositional record
    has propositional arguments.

    Stated on the declaration data directly, rather than on a projection
    declaration. A rule that MATCHES on the inductive forces
    [case_side_conditions.no_projs], that is [ind_projs = []], so it can
    never produce a [declared_projection] for it; and the projection
    declaration was only ever used here to read off [ind_kelim = IntoAny]
    and the single constructor, which such a rule has of its own.
```

## `pcuic/theories/PCUICRecordEta.v` — Track terms reachable from an inductive telescope.

Original source comment at line 280:

```text
The terms reachable from a telescope over an inductive spine by the two
    moves the typing rules make on a constructor spine: converting at a sort,
    and instantiating a head product.

    This is [ind_arity_upto] of Conversion/PCUICTypeShape.v with the product
    instantiation moved INSIDE the closure instead of being demanded of it
    from outside.  That is the whole point: [ind_arity_upto] has to reach into
    a chain that ended at a [tProd] and take that product apart, which is what
    [ind_arity_upto_tProd_inv] assumes; here the instantiation is one more
    constructor and there is nothing to invert.
```

## `pcuic/theories/PCUICTypeJoin.v` — Join projection types using their scrutinee parameter spines.

Original source comment at line 607:

```text
[proj_type_join].  A projection reads its conclusion type off the
    scrutinee's type, so two derivations read a universe instance and a
    parameter spine each.  Property 1 relates both: [tca_Ind] carries the
    instance comparison and a [conv_spine] between the two spines, walked
    against the declared arity.  A record has no indices, so the arity IS the
    parameter telescope, and [conv_spine_conv_subslet] turns the spine into a
    [conv_subslet] over it.  The scrutinee completes that substitution for the
    whole projection context, exactly as [projection_subslet] completes the
    plain one, and [decl_term_conv_subst] then moves the declared projection
    type along both at once.
```

## `pcuic/theories/PCUICValidity.v` — Global-declaration rules require a separate typing-boundary argument.

Original source comment at line 112:

```text
** The obligation this branch cannot discharge.

    Every case of [typing_ind_env] whose conclusion type is read off a global
    declaration stays open: [type_Const], [type_Ind] and [type_Construct] need
    universe-instance substitution for typing (was
    [Typing/PCUICUnivSubstitutionTyp.v]), [type_Case] and [type_Proj] need the
    spine machinery (was [PCUICArities.v], [PCUICSpine.v], [PCUICInductives.v]).
    They are exactly the terms with the following head formers, so the whole
    residue is one statement: the typing boundary at those five heads.
```

## `pcuic/theories/PCUICValidity.v` — Invert a well-typed let-in declaration in subject position.

Original source comment at line 73:

```text
The DECLARATION of a well-typed [tLetIn], in SUBJECT position.  Same
    two-case induction again.  Note this is inversion on the SUBJECT: what is
    not available on this branch is inversion of a typing whose TYPE is a
    [tLetIn], which is what PCUICRecordEta.v's [pt_letin] carries its premises
    for.  The BODY's sort is not here either, and cannot be: [type_LetIn]
    concludes at [tLetIn na b B A], so a sorting of the [tLetIn] is only
    chain-connected to the body's type, never equal to it.  That fact is
    [letin_sort_inv], proved as [letin_sort_inv_of] in PCUICTelescopeChain.v.
```

## `pcuic/theories/PCUICValidityCase.v` — Typing an argument spine preserves the telescope result.

Original source comment at line 72:

```text
** Applying a telescope.

    [arity_spine Γ T args T'] says: [T] is a product-or-let telescope which,
    applied to [args], lands in [T'].  This is upstream's [arity_spine] minus
    its [arity_spine_conv] constructor (the codomain here is reached on the
    nose, never up to cumulativity, because [type_Case]'s codomain is a sort)
    and plus, in each binder case, the typing witness that this branch's
    [type_App] and [type_Cumul] demand.  Upstream recovers those from the typing boundary,
    which is exactly what is being proved; here they are carried in the
    relation and produced by its introduction lemma below.
```

## `pcuic/theories/PCUICValidityCase.v` — A well-formed telescope ending in a sort forms a type.

Original source comment at line 27:

```text
** Telescopes of a sort are types.

    [it_mkProd_or_LetIn Δ (tSort s)] is a type in [Γ] as soon as [Γ ,,, Δ] is
    well formed and [s] is a well formed sort.  Both binders are handled by a
    single typing rule: [type_Prod] for an assumption, and
    [PCUICValidity.type_LetIn_sort] (a [type_LetIn] followed by [cumul_zeta])
    for a definition.  Upstream this is [type_it_mkProd_or_LetIn_sorts], which
    threads a [sorts_local_ctx]; the sorts are already in the [wf_local], so
    threading them is unnecessary and the existential suffices.
```

## `pcuic/theories/PCUICValidityDecl.v` — Read inductive arity the typing boundary from its declaration.

Original source comment at line 62:

```text
** [type_Ind]

    The same chain one level down.  The arity of an inductive is required to
    be well-typed in the empty context by [onArity], a field of the
    [on_ind_body] record that [on_declared_inductive] produces, and the
    universe context it is typed under is the block's [ind_universes], which
    is also the one [type_Ind] checks [u] against.  So the instantiation and
    the two weakenings apply verbatim.
```

## `pcuic/theories/Syntax/PCUICInstDef.v` — Track declaration types in instantiated local contexts.

Original source comment at line 46:

```text
The last conjunct of the left disjunct, on [decl_type], has no counterpart
    upstream, where the cumulativity relation is untyped.  Here [cumul_rel]
    concludes at [lift0 (S i) decl.(decl_type)], so instantiating a [cumul_rel]
    derivation that lands in the left disjunct has to produce the *same* type
    at the target index; that is exactly this equation, and it is the analogue
    of the [decl_type] equation [urenaming] (PCUICRenameDef) already carries.
    It cannot be stated outside the disjunct: a substitution list may send a
    let-bound variable to a term that happens to be a [tRel] whose declared
    type is only convertible, not equal, to the substituted one, and there
    [subslet_usubst] takes the right disjunct instead.
```

## `pcuic/theories/Typing/PCUICContextConversionTyp.v` — Lift context-instance transports to conjoined derivations.

Original source comment at line 844:

```text
** The same transports for a client that has PLAIN derivations

    [ctx_inst_cc], [csc_cc] and [cbt_cc] above take the CONJOINED predicate
    the induction hands over, so they serve that induction and nothing else.
    These three are the same transports for a client that has the derivations
    at [Γ] and the context relation, and nothing more; they go through
    [context_cumulativity_typing] and [context_cumulativity_wf_local], which
    are theorems by this point.  Typing/PCUICUnivInstanceCongr.v needs them at
    [cumul_Case]'s MIRROR premises, which arrive at the [u'] instance of the
    context while the rule states them at the [u] one.
```

## `pcuic/theories/Typing/PCUICContextConversionTyp.v` — Transport a referenced declaration through context conversion.

Original source comment at line 334:

```text
** [type_Rel] and [cumul_rel]: the declaration found at index [n]

    Both rules read a declaration out of the source context, so both have to
    move to the corresponding declaration of the target one and pay for the
    difference with the conversion the context relation stores.  That
    conversion lives in the tail [skipn (S n) Γ'] and has to be weakened back
    into [Γ'], which is why this file is downstream of
    [Typing/PCUICWeakeningTyp.v].
```

## `pcuic/theories/Typing/PCUICSubstCongr.v` — Symmetry transports the declaration type across contexts.

Original source comment at line 1927:

```text
The two-context relation is SYMMETRIC.  As for [conv_ctx_rel_sym], what has
    to move is the TYPE: the conversion is stated at the unprimed context's
    declaration substituted by the unprimed list, and the reverse relation wants
    it at the primed one's substituted by the primed list.  The two are
    convertible in two steps, the declaration's own conversion substituted
    ([conv_subslet_subst_conv]) and then the substitution moved
    ([typing_subst_congr_list2]), which is the same pair of steps
    [conv_subslet2_of_ctx_rel] takes.
```

## `pcuic/theories/Typing/PCUICSubstCongr.v` — Split a one-context relation at a telescope block.

Original source comment at line 1786:

```text
Splitting a one-context relation at a block, the inverse of
    [conv_subslet2_app] and the analogue of [PCUICSubslet.subslet_app_inv].  The
    outer block CANNOT come back as a one-context relation: the two sides'
    entries are typed at the same declaration, but once the inner block is
    substituted the left uses the left substitution and the right the right, so
    the two types part company and what is left is a [conv_subslet2].  The
    conversion stays at the LEFT type, which is exactly the index that relation
    prescribes.
```

## `pcuic/theories/Typing/PCUICSubstCongr.v` — Align the two presentations of case predicate contexts.

Original source comment at line 600:

```text
T10. type_Case.  The one case where the contexts of [typing] and of
     [cumulSpec0] differ: [type_Case] states them as [case_predicate_context]
     and [case_branch_context], built from the global declaration, while
     [cumul_predicate] and [cumul_branches] state them as
     [inst_case_predicate_context] and [inst_case_branch_context], built from
     the predicate's own [pcontext].  [case_predicate_context_eq] and
     [case_branch_context_eq] say the two are equal, given exactly the
     [conv_pctx] field of [case_side_conditions] and the per-branch
     [eq_context_upto_names] of [case_branch_typing].
```

## `pcuic/theories/Typing/PCUICUnivInstanceCongr.v` — Align the two presentations of case predicate contexts.

Original source comment at line 522:

```text
T10. type_Case.  The one case where the contexts of [typing] and of
     [cumulSpec0] differ: [type_Case] states them as [case_predicate_context]
     and [case_branch_context], built from the global declaration, while
     [cumul_predicate] and [cumul_branches] state them as
     [inst_case_predicate_context] and [inst_case_branch_context], built from
     the predicate's own [pcontext].  [case_predicate_context_eq] and
     [case_branch_context_eq] (Typing/PCUICRenameTyp.v) say the two are equal,
     given exactly the [conv_pctx] field of [case_side_conditions] and the
     per-branch [eq_context_upto_names] of [case_branch_typing].
```

## `utils/theories/All_Forall.v` — The generated All3 principle is a unary parametricity translation.

Original source comment at line 91:

```text
NOTE. [Scheme All for All3.] above gives [All3_all], the unary
parametricity* translation:
      All3_all A PA B PB C PC R PR
        : forall l, list_all A PA l -> forall l', list_all B PB l' ->
          forall l'', list_all C PC l'' -> All3 R l l' l'' -> Type
    Using it forces manufacturing [list_all _ (fun _ => unit) _] witnesses for
    all three carriers.  The [All2_dep]-style lifting below (indexed over the
    proof, carriers untouched) is the right fit -- which is exactly why
    [All2_dep] is hand-written above even though [All2_all] exists.
```
