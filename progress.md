# Progress report

## 1. The specification: annotated PCUIC

PCUIC is used with a fully annotated syntax: every node stores what its
typing rule needs (both sorts of a product, a lambda or an application, binder
relevance, the predicate data of a case, the sort of each fixpoint
definition). Inductive types and constructors (`tInd`, `tConstruct`) are
always fully applied.

The specification is "paranoid": typing rules carry premises that could in
principle be derived, such as the sorting of the product in `type_App`, and
the typed conversion judgment `cumulSpec0` (`Σ ;;; Γ ⊢ t ≤ u : A`) mirrors
the typing rules one for one.

## 2. Deep normal forms, soundness and completeness

Deep normal forms are first defined as a typed judgment,
`TypingCertificates.deep_normal`, in the style of the DecideConv artifact of
*Consolidating Equality in a Proof Irrelevant Universe*. Comparing two normal
forms is `normal_form_eqb`.

- **Soundness** (`deep_normal_comparison_sound`): if the deep normal forms of
  `t` and `u` are equal, then `t` and `u` are convertible. It assumes only
  `wf Σ`.
- **Completeness** (`certified_normal_comparison_iff_from_injectivity`): the
  converse, under three assumptions:
  - `DeepNormalizationIn`: every well-typed term and type has a deep normal
    form;
  - `Property1`, i.e. `DeepTypeCtorInjStatement`: convertible weak-head normal
    types have agreeing type constructors;
  - `DeclarativeComparisonInjectivity`, which says two things:
    - convertible neutrals at a positive type agree structurally
      (`DeclarativeNeutralInjectivity`);
    - constructors of nonrecord coinductive families are injective
      (`CoinductiveConstructorInjectivity`).

For finite inductive families, constructor injectivity is *proved*, through
the families' case eliminators. Coinductive families have no eliminator to
observe a constructor, so for them it is part of the assumption.

The checker takes exactly these three assumptions, all under squash (`∥ _ ∥`).

## 3. A self-contained normal form

`PCUICDeepNormal.normal_derivation` is a deep normal form judgment with no
typing or conversion premises, which brings it close to an algorithm.
`normalize_with_fuel` (in `PCUICNormalization.v`) computes it.

The same equivalence holds for these computed forms
(`normal_derivation_comparison_iff_from_injectivity`). One difference from the
typed version: its soundness half uses `Property1`, to recover typed
certificates from computed ones (`computational_normal_certification`). So
soundness is assumption-free only for the typed form.

In both relations, the neutral rules type a term the way an algorithm that
infers types does, rather than from the annotations it stores:

- an application `f a` (`dn_neutral_app`) is typed at the codomain of the
  product that the head's own type is, and its argument is also normalized
  at that product's domain;
- a projection (`dn_neutral_proj`) is typed at the field type instantiated
  by the scrutinee's own inferred instance and parameters
  (`PCUICProjectionRetyping.v` proves the node is typed there);
- each step of a fixpoint or cofixpoint spine (`dn_spine_cons`) continues at
  the codomain of the product its incoming type reduces to.

The recorded normal forms are unchanged and no new assumption is needed. The
cost is that the normalizer normalizes these arguments and field types a
second time.

## 4. Unannotated syntax and annotation recovery

TemplateRocq is the unannotated syntax: n-ary applications, and inductives
and constructors that need not be fully applied. A bidirectional typing
algorithm (`TemplateBidirectional.v`, `TemplateAnnotationSearch.v`, following
MetaRocq's bidirectional typing) recovers the missing annotations and
produces a PCUIC term. Initially its conversion was "deep normalize both sides
and compare", and it exposed sorts and products by normalizing. It now uses the
checker of section 5 for conversion, and exposes a type's weak-head form with
the same certified head reduction (`principal_head_exposure`, in
`PCUICCertifiedHeadExposure.v`), so recovery uses no normalization function.

- **Soundness** (`annotation_recovery`, `inference_search_sound`,
  `checking_search_sound`): a successful run returns a PCUIC term with a
  typing derivation, together with a readback (`annotation_readback`):
  erasing the result gives back the input, up to removal of checked casts
  and eta expansion of bare inductive and constructor heads.
- **Completeness** (`typed_erasure_inference_complete`,
  `annotation_recovery_complete`): if `typing Σ Γ t A`, then inference on the
  erasure `trans t` eventually succeeds and returns a term convertible to `t`
  at `A`.

So "recovery succeeds iff the input is the erasure of a typable PCUIC term"
holds with four precisions:

- **Up to the adaptations:** casts are removed and bare heads are eta
  expanded.
- **Up to conversion:** the recovered annotations and inferred types may
  differ from the original term's.
- **Eventually:** the search is fuelled, so a failure at a given fuel does not
  prove the input untypable.
- **Recursive definitions:** they need a decision procedure for the abstract
  guard predicate, and `annotation_recursive_compatibility` (the guard is
  preserved by the adaptations).

## 5. Conversion by weak-head reduction and congruence

Algorithmic conversion (`isconv_term_view`, in
`PCUICSafeConversionComplete.v`) no longer normalizes deeply, and no longer
uses a computational normalizer at all.

- **Reflexivity and weak-head reduction.** It first checks reflexivity, then
  reduces both sides to weak-head normal form. This reduction is certified and
  unbounded; its termination comes from `DeepNormalizationIn`, through
  accessibility.
- **Congruence.** It then compares the two sides by congruence on their
  structure, with universe instances and sorts compared up to the universe
  constraints:
  - application spines and products;
  - inductive and constructor arguments;
  - cases and projections;
  - `let`;
  - fixpoint and cofixpoint blocks;
  - function and record eta, including eta between two stuck functions;
  - case elimination on singleton inductives, guarded by a type comparison.
- **Refutation.** It rejects without normalizing:
  - by distinct constructors, distinct neutral heads, and distinct type
    formers;
  - by propagating a refuted component back to the whole pair, through
    inversion lemmas.

The comparison is `try_isconv_term_view_congruence`. It has no fuel and no
size cutoff. Its recursion is well-founded on the normalization certificates
that `DeepNormalizationIn` provides: first on the left term's certificate,
retried with the two sides swapped, then on both sides' certificates
together.

**Totality is proved.** `try_isconv_term_view_congruence_total` shows that the
comparison always returns a certified answer on well-typed inputs, under the
same three assumptions as section 2. From it, `certified_view_comparison`
builds the complete comparator, and `isconv_term_view_iff` states
that the checker accepts exactly the convertible pairs. `Print Assumptions`
on the totality theorem lists, beyond Rocq's primitive types, only the
abstract guard checker, its correctness, and `proof_irrelevance`: exactly the
axioms of the completeness theorem of section 2.

`DeepNormalizationIn` is therefore used only logically: for termination and
to classify weak-head normal forms. Nothing in the conversion checker
computes a deep normal form.

Annotation recovery (section 4) no longer depends on a normalizer either: its
head exposure uses this reduction, and neither recovery nor environment
checking depends on the normalizer modules, and no conversion entry point takes
a normalization function. `normalize_with_fuel` and the deep comparator
`isconv_term` remain as a reference implementation, related to the checker by
`isconv_term_view_agrees`. Recovery has no head fuel either: types are exposed
by certified head reduction, and the hidden caches it rebuilds are head-reduced
by shallow steps run to the end, both terminating by accessibility from
`DeepNormalizationIn`.

## 6. Direct conversion on Template syntax

`TemplateConversion.v` defines a conversion checker that works directly on
unannotated Template terms (`isconv_template_direct`, with
`infer_template_conversion` for terms whose type is inferred). It does weak-head
reduction, type inference and comparison in one fuelled mutual fixpoint, and
answers `Some true`, `Some false` or `None` (out of fuel). It needs no
annotation recovery before comparing.

- **Verdicts are proved correct.** On the erasures of well-typed PCUIC terms,
  any answer it returns is the right one: `template_direct_verdict` (an answer
  `true` exactly when the terms are convertible), and
  `template_direct_certified_agreement` (the answer equals that of
  `isconv_term_view`). The typed and inferred entry points have the same
  theorems, and answers do not depend on the fuel at which they are obtained
  (`template_direct_fuel_consistent`).
- **Termination is open.** The remaining hypothesis in
  `TemplateConversionEntryProgress.v` is that every comparison of typed terms
  eventually answers (`comparisons`). There is no separate `type_heads`
  hypothesis: `template_ranked_head_body` covers all certified head reductions,
  including singleton guards, fixpoint arguments and flattened application
  congruence. The shared well-founded order derives head progress from
  comparison progress and logical deep normalization; type inference then
  obtains its type-head bounds from that theorem. General comparison progress
  still needs to be proved.
- **Comparison induction cases.** `TemplateConversionComparisonProgress.v`
  proves the proof-irrelevance and reflexivity branches, atomic type heads,
  product comparisons with a common domain, and rejection after a domain or
  binder-relevance mismatch. An atomic left normal form (sort, variable or
  constant) supplies its own head trace from its certificate. Function eta
  comparison is proved when both subjects are already weak-head normal:
  its two body certificates form a strictly smaller value task, and the
  product's sort has the codomain's relevance.
- **Neutral projections.** `TemplateConversionNeutralProgress.v` proves
  structural progress for projection chains. The general projection step
  retains strictly smaller scrutinee certificates, with their own inferred
  types and sorts. A neutral induction handles variables, constants,
  projections and changes of inferred type; its remaining premise concerns
  only applications, matches and fixpoint heads. The type- and value-comparison
  projection branches use the original subjects' head traces, including
  nonempty reduction prefixes. A projection-form certificate supplies the
  exposed type's metadata and rules out both function and record eta.
  `template_ranked_progress_from_comparisons`, now in
  `TemplateConversionComparisonProgress.v`, uses these branches, reflexivity
  and proof irrelevance before the remaining `comparisons` premise. The entry
  points use this integrated joint induction. Remaining cases include eta
  from subjects with reduction prefixes, dependent comparisons across
  differing contexts, and neutral applications' inferred type queries.
- **Application type queries.** `TemplateConversionApplicationProgress.v`
  retains the exact type read from a variable or constant declaration,
  together with a certified reduction to the application's actual inferred
  product. Composing type-reduction wrappers preserves a strict certificate
  bound. For `f a` versus `f b` with the same declaration head, determinism
  identifies both products, so the type query and the argument comparison
  are strictly smaller tasks. There is no type-reader progress premise.
  The joint induction uses this result for type and value comparisons whose
  two normalized forms are single-argument applications of the same variable
  or constant (with the same universe instance); the arguments and the input
  reduction prefixes may differ. `template_declared_spine_reader` also proves
  reader progress for arbitrary-length variable- and constant-headed spines:
  every product-exposure query is strictly smaller than the caller, and a
  retained trace connects the exact inferred type to the assigned type.
  Comparing general dependent spines, heads with different but convertible
  inferred types, and inferred types of projection heads still need their
  progress proofs.
- **Simulation through annotated requests.**
  `TemplateConversionOriginProgress.v` relates the direct value and neutral
  calls to the annotated checker's `origin_view_problem`. Its progress
  property uses the existing `origin_forest_lt` rather than choosing a new
  size for transported certificates. The compatible product branch is
  proved: after the domain decision accepts, the codomain call retains the
  right source's own binder context, including when the domains differ.
  For variable- and constant-headed applications, the actual inferred-domain
  argument certificate also decreases in this order; it need not be the
  cached-domain certificate used by the annotated driver. The paired
  selection permits different inferred domains and original contexts.
  `TemplateConversionTypeOrigins.v` extends requests to type comparisons
  whose operands have independent sorts. It reuses the annotated checker's
  certificate-forest order and embeds the original origin order. The product
  simulation then covers incompatible cached sorts too: domain acceptance
  establishes sort agreement and transports the right binder; rejection
  needs no common sorting judgment. Both returned outcomes agree with a
  proof-side certified decision.
  `TemplateConversionOriginPrefixes.v` carries logical subject reductions
  between direct calls and annotated endpoints. These reductions lift under
  eta expansion. The eta recursive step follows the annotated endpoint's
  smaller request, even when the direct subjects have reduction prefixes.
  These are branch proofs under the accessibility induction's recursive
  hypothesis, not yet a complete simulation or a proof of global progress.
  The remaining prefix invariant needs execution bounds for singleton guards:
  a prefix can contain guard certificates larger than its annotated endpoint,
  so endpoint accessibility alone cannot justify those guard calls. Their
  previously established computation bounds must survive weakening under
  eta. Evaluator/reader calls and application-spine scheduling also remain
  to be connected. The existing rank proofs remain available during this
  change.
- **Reduction never infers a type.** Two places used to call type
  inference inside head reduction, which no normalization certificate bounds:
  - Fixpoint unfolding needs the relevance of the recursive argument. It now
    reads it from the binder the declared type gives it
    (`PCUICFixArgumentRelevance.v` proves that this binder carries the
    argument's relevance).
  - The SProp singleton guard needs the indices of the scrutinee's type.
    Following Rocq's `CaseInvert` (rocq-prover/rocq#22150), a Template match
    now stores them (`pinvert`); the quoting plugin fills the field from Rocq's
    `CaseInvert`, and translation from PCUIC always fills it. The guard compares
    the motive at those indices with the branch's declared type.
    `template_compare_type_sort_irrelevant` proves that a type comparison
    does not inspect its assigned universe sort, so the guard needs no sort
    reader either. Singleton plans have no reader dependencies.
- **Typing a match** also uses the stored indices, so the scrutinee's type is
  not read. Without them, the reader reduces the scrutinee to a weak head and
  reads the indices off a constructor; only a neutral scrutinee is typed.

## 7. Use of rocq-partial

`TemplateConversionPartial.v` now defines the direct Template checker using
`orec` for its own recursive calls, rather than searching for sufficient fuel.
A dependent request type combines weak-head reduction, type inference, sort
reading, typed comparison and neutral comparison in one `computational_pfix`.
Both typed and inferred entry points use only Template syntax at runtime.
Divergence is represented by the partial function's domain; a defined result
of `None` instead reports unavailable syntax, metadata or universe decisions.

The positive shortcut compares structure and probes one surface step at each
original syntax node. Making the previous untyped beta shortcut unbounded
would be unsound as a termination strategy:
it could loop on proof arguments which normalization ignores by irrelevance.
Reduction and eta therefore follow typed recursive calls. Local call-graph
proofs cover reflexivity, irrelevance, function eta and sort reading
(`TemplateConversionPartialProgress.v`). The eta proof requires no subject
normalization premise and no common budget for its recursive calls.

The partial graph proofs now include:

- `PartialFixpointGraph.v`: compositional execution of intermediate helpers,
  proved equivalent to the library graph at recursive request boundaries.
- `TemplateConversionPartialReduction.v`: beta/zeta/delta, opaque heads,
  projection and cofix unfolding, blocked and reducing fixpoint arguments,
  relevant iota, and accepted/rejected singleton guards. These are local
  execution rules with precise metadata and recursive-call premises.
- `TemplateConversionPartialPrefixes.v`: prefixes transfer definedness and
  values of the actual partial function, and compose through applications,
  projections and relevant matches. Beta also supports a pending argument
  spine. `TemplateConversionPartialSimulation.v` connects these rules to
  erased source reductions and declaration readers.
- `TemplateConversionPartialTypes.v`: dependent product progress follows the
  existing retained-certificate order, under agreement for earlier calls.
  The two operands may have independently sorted domains and different
  original contexts; domain acceptance justifies extending those contexts.
- `TemplateConversionPartialRelevance.v`: induction on the partial library's
  accessible call relation proves that changing a sort while preserving its
  SProp status preserves the partial function, including its domain.
- `TemplateConversionPartialEta.v`: executable prefixes and guard evidence
  transport under admissible renaming, including branch contexts. Eta builds
  the executable child prefix and follows the annotated endpoint's smaller
  origin request. The two source contexts remain independent.
- `TemplateConversionPartialReader.v`: arbitrarily long variable- or
  constant-headed spines return their actual inferred type and a certified
  reduction to the assigned type. Every product exposure is a strictly
  smaller retained head task. `TemplateConversionPartialInference.v` proves
  the application-spine concatenation needed by Template's flattened syntax.

- `TemplateConversionPartialOrder.v` gives a shared accessibility induction
  for origin comparisons and head tasks. Its evidence is a retained
  certificate forest with a syntax tie breaker. Both operand head queries
  select their traces from that forest. Comparison recursion, head recursion,
  and the guards of reducing and stuck singleton cases embed into this order.
- `TemplateConversionPartialSingleton.v` connects those smaller guard calls
  to actual partial-checker executions. The proof-side type decision agrees
  with the retained forms' boolean, so the two singleton outcomes use the
  same induction as head evaluation. Rejection needs no continuation, and
  identical erased source/reduct syntax reuses the smaller continuation.

- `TemplateConversionPartialEndpoint.v` proves execution of every certified
  weak-head endpoint in the partial checker. This includes stuck fixpoints,
  irrelevant recursive arguments, and rejected singleton guards nested under
  matches, projections or recursive arguments. The shared-order corollary
  obtains the guard verdicts from earlier comparisons of their retained
  type certificates. No recursive head-termination premise or execution
  fuel is required by this endpoint theorem. Primitive contraction traces
  also transfer endpoint executions, using the composed prefix simulation
  in `TemplateConversionPartialSimulation.v` (local definitions, delta,
  zeta, beta and constructor/cofixpoint projection contractions).
- `TemplateConversionPartialReaderProgress.v` supplies primitive inference
  graph rules, including projection reading at the scrutinee's actual
  inferred instance and parameters.
- `TemplateConversionPartialReaderPlan.v` constructs finite query plans for
  every certified neutral and recursive application spine. Each query retains
  a normalization certificate for an actual inferred type and has strictly
  smaller normal-form size than the parent neutral or spine. The graph proof
  follows the partial reader, including flattened applications; each spine
  step substitutes into the actual inferred codomain. These plans follow from
  the existing normalization and injectivity assumptions. They replace the
  blanket sorted-type-head
  progress premise with progress for the input's smaller queries. The
  resulting reader theorem returns an actual inferred type, its typing, and
  conversion to the assigned type. It is still conditional on those queries.
- `TemplateConversionPrincipalReaderOrder.v` proves that principal readers
  use the existing certificate-forest order. It covers all neutral
  constructors and recursive spines, including cofixpoint spines.
  The traces used for execution are selected from the parent certificate;
  the separate exposure witnesses only identify their endpoints.
- `TemplateConversionPrincipalSources.v` proves that every certified neutral
  is its own principal source (`template_principal_source_exists`): the
  sources follow inferred types, so no cache is rewritten. The application
  and projection types come from exposing the recursively inferred head
  type. This uses only the existing normalization and injectivity
  hypotheses.
- `TemplateConversionPrincipalEta.v` proves preservation of principal-reader
  evidence under renaming and lifting, and through function eta. Eta may use
  a product that differs syntactically from the inferred one. Application
  clauses, including recursive spines, follow the inferred product: a spine
  step continues at the codomain of the product its incoming type reduces
  to, as `dn_spine_cons` now does; the execution trace is selected from the
  eta-body certificate. Projections follow the scrutinee's exposed inductive
  in the same way, since `dn_neutral_proj` now concludes at the projection
  type read off the scrutinee's own type (proved in
  `pcuic/theories/Conversion/PCUICProjectionRetyping.v`). No principal
  source requires a cached annotation to agree with the inferred type.
- `TemplateConversionCertifiedReader.v` removes the caller's source
  hypotheses: every retained neutral certificate supplies its inferred type,
  typing, a bounded trace to the assigned type, and an inference graph using
  only smaller head queries. Every retained spine supplies its own
  principal-spine witness and consumption graph. A spine-step selection
  lemma retains the next argument at the inferred domain and the remaining
  spine at the inferred codomain; their combined certificate size is
  strictly smaller than the parent, including for Fix/CoFix heads.
- `TemplateConversionPartialNeutral.v` proves projection comparison progress
  using independently typed scrutinee certificates. `partial_neutral` in the
  shared order permits these calls without requiring a common inferred type;
  common-type value requests do not suffice for this branch. Projection
  chains against supported neutral head shapes have a separate, unconditional
  termination theorem for the actual partial fixed point, with the constraint
  universe oracle. This family requires no inference or general comparison
  progress premise.
- `TemplateConversionPrincipalOrder.v` extends the shared obligations with
  inference and spine-consumption requests. Its order is well-founded, embeds
  every existing comparison and singleton-guard edge, and selects an
  application's head reader from its retained neutral certificate. Its
  induction theorem now reconstructs the reader and spine evidence from
  the represented certificates, rather than requiring it in the requests.
  Those two cases are discharged automatically; comparison and
  head-evaluation cases remain the caller's obligations.
  Its eta selection lemma embeds the eta reader in that same order.

These results do not yet close the global accessibility induction. Pending
work includes the remaining recursive comparison families, reducing
head frames beyond the primitive prefix simulation, context alignment
through convertible binders, and general declarative agreement for the new
implementation. Singleton guards at certified weak-head endpoints are now
connected to earlier comparison calls by
`template_partial_whnf_endpoint_shared`.

For the general reader, conversion of an inferred type to an assigned type
only identifies their normal forms; it does not bound a freshly chosen
normalization certificate by the retained parent certificate. The neutral
application, spine and projection rules of both normalization relations now
read their types off the inferred ones (projection reading instantiates a
field at the scrutinee's own parameters), so a term's own certificate
already follows the reader and no fresh reannotation is chosen. The
remaining integration must retain that evidence through recursive
comparisons and generated eta components. A reduction from an arbitrary
inferred type to its original cached type cannot be assumed.

There is also a runtime context mismatch: origin certificates retain the right
operand's context, but `p_compare_step` evaluates both operands in the left
context. Singleton guards can read assumption types through neutral
application inference, so context conversion does not supply a syntactic head
execution in the original context. A two-context comparator would address
this mismatch by evaluating and reading each operand in its own context and
retaining both types through dependent calls. It would still need a bound for
principal inferred-type queries; the two-context change alone does not prove
that bound.

### Two-context experiment

`TemplateConversionTwoContexts.v` is an executable experiment for projections,
application spines, products and function eta. It carries both contexts and
both types. Each side's head evaluation and inference run in its own context;
subsequent argument types substitute that side's own argument. Local
reduction and inference reuse the partial checker's operations, with singleton
guards embedded as diagonal comparisons in the local context. Record eta,
cases and recursive-block comparison remain unsupported in this experiment;
it does not replace the public checker.

`TemplateConversionTwoContextsOrder.v` selects the retained inferred-domain
argument certificates for general nonfix application heads, including
projection heads. It proves two-sided argument descent when each side has a
principal-reader trace. Declaration heads satisfy that contract. The file
also proves the contract cannot hold for an already exposed principal product
when a certificate assigns a syntactically different product, even if their
domains are convertible. Two contexts therefore fix context drift but not
principal-type alignment. That alignment now comes from the neutral rules of
section 3, which give a term's own certificate the exposed product. The
principal-reader order embeds inference and singleton guards in the same
certificate order, without combining the two numerical measures. General
termination still needs the recursive comparison cases to retain this
evidence.

`TemplateConversionTwoContextsTests.v` has ten execution tests, covering
projected functions in different contexts, convertible domains retained under
products, multiple arguments, acceptance, rejection, and dependent codomain
substitution. Graphs are checked by the test observer; an additional test
evaluates the partial fixed point using lazy reduction and an opaque graph
witness. These are raw syntax fixtures, not well-typed completeness proofs.

`TemplateConversionPartialParityTests.v` applies the same 115 shared fixtures
to this partial checker, retaining the documented erased-annotation collision.
Tests establish definedness and the verdict by proving the actual fixed-point
graph. Their bounded observer is a test-only reflection tool, not the checker.
`TemplateConversionPartialTests.v` also evaluates recursive beta reduction,
proof irrelevance with a divergent raw operand, and oracle failure through
opaque domain witnesses. General termination and declarative agreement of the
new partial implementation remain to be proved; the fuelled implementation
and its existing correctness theorems remain available as a reference.

`FuelSearch.v` still retries fuelled functions for the legacy normalizer
and environment checker. Those uses have not been changed.

The conversion checker of section 5 does not use rocq-partial at all. Its
recursions are well-founded fixpoints (`Fix` over `Acc`), whose accessibility
comes from the assumptions.

Every such accessibility proof, in both cases, is wrapped with
`Acc_intro_generator 1000` so that it computes inside Rocq. Past that depth,
kernel reduction stops. Extracted code is unaffected.

## 8. What next

- **Performance.**
  - Application-spine congruence used to be the steepest curve in
    `safechecker/benchmarks`. The cause was `eqb_term` joining its field
    comparisons with `andb`, which `vm_compute` evaluates strictly, so every
    equality test at every level walked the whole term. With each conjunction
    written as an `if`, 128 arguments take 0.091 seconds instead of 6.34, and
    512 take 1.28. Other boolean equalities written with `andb` may have the
    same cost under `vm_compute`; they have not been checked.
  - No benchmark yet exercises an undecided pair, which can cost up to three
    traversals (one-sided, swapped, paired).
  - Each contraction rebuilds the whole term for its certificate.
  - Application annotations could be derived from telescopes instead of being
    rebuilt.
- **Termination of the direct Template checker** (sections 6 and 7):
  discharge `comparisons`. The type-head bounds already follow from it, and
  every certified neutral is now its own principal source, with no cache
  agreement required. What remains is to carry that evidence through the
  recursive comparison families and the generated eta components, which also
  needs an argument against eta regress like the one for `isconv_term_view`
  (`PCUICRecursiveEtaOrder.v`). Once proved, the fuel can be hidden behind
  `FuelSearch.v`, as for the PCUIC side.
- **Benchmark the direct checker** against `isconv_term_view`; it has not
  been measured.
- **Prove the partial Template checker domain and declarative agreement**,
  using its recursive call graph and the annotated checker simulation.
- **Discharge the three assumptions with a logical relation in Prop.**
  - The checker uses them only under squash, so a Prop-valued proof suffices.
  - logrel-mltt proves the analogous properties (normalization, injectivity of
    type constructors, decidability of conversion) for a simpler theory.
  - Caveat: normalization of full PCUIC with the syntactic guard condition is
    not established in general, and MetaRocq assumes it too. A realistic first
    target is a fragment: without fixpoints and cofixpoints, or with a
    restricted guard.
  - Universes, general inductive types and records are the main extensions
    beyond logrel-mltt.
