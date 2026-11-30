# Locally nameless checker

Work branch: `ln-checker-m0`, based on published `405b40a01`.
The original design and unverified OCaml prototype remain on
`ln-checker-design` at `bb2402b9c`. This branch develops a separate Rocq implementation and an opt-in
extracted pilot.

## Implemented boundary

The new core has de Bruijn bound variables and positive free-variable names,
sorts, constants, inductive/constructor heads, natural literals, dependent
products, lambdas, lets, application spines and record projections. It has no
casts, evars, cases, recursive blocks, native metadata or memo tables. Applications
are canonicalized when closing to Template syntax; the internal core does not
yet enforce a canonical-spine invariant by construction.

`TemplateLNSyntax.v` defines this syntax, scoping/freshness, simultaneous
instantiation, abstraction and closing. A closing assignment maps each free
name to its de Bruijn position in the outer context. The syntactic theorems
work for any assignment; the future typing development must relate it to an
actual well-formed immutable local context.

`TemplateLNClosing.v` proves:

* Closing accounts exactly for lifting a locally scoped term under binders.
* Bulk instantiation commutes with `Ast.subst`, including canonical application
  spines. Values must have no loose bound indices; they may contain free names.
* Source-spine argument order corresponds to the reversed, newest-first
  reference substitution list.
* Abstraction/instantiation are inverse under the stated scoping/freshness
  conditions; opening with a fresh name and closing in the extended assignment
  recovers the body under its binder.
* Closed images are unchanged by the reference's empty substitution.

`TemplateLNScopes.v` defines the ordinary recursive loose-bound-variable
range and proves its equivalence to scoping. Instantiation outside that range
is an identity. This proves the future skip condition, not the correctness of
a cached native range field.

`TemplateLNBeta.v` proves exact computational agreement with the existing
`TemplateBetaSpine.beta_spine`, including its accumulation order and empty
substitution of earlier arguments. The single-substitution corollary also
matches the reference operation used for zeta.

`TemplateLNM0Tests.v` covers capture avoidance, binder offsets in lets and
lambdas, argument order, removal of an entire binder prefix, free-name
distinction, canonicalized spines, inert sorts, actual reference beta-spine
agreement and a counterexample showing why the local-closure premise cannot
be dropped. Every example is a Rocq proof; no checker success is assumed.

## Projection and type reduction validation

The refreshed pilot checked both workers on the same nine complete environments
and compared equal checked outputs. Both declined the malformed bound variable
fixture after import. It recorded nine direct LN successes among 141 constant
comparisons. The measured times remained comparable for the larger fixtures
in this run, with 74.74 s versus 76.98 s for S1.r5 and 52.56 s versus 51.63 s
for Int32. The source now has 88 regression examples. The projection and
binder correctness queries report only globals already present in the reference
audit. See [projection validation](../tools/benchmarks/ln-checker-m0/projection-validation.json).

## Validation

All five modules are registered in `safechecker/_RocqProject.in`. With the
repository's dependencies built under its configured Rocq toolchain:

```sh
make -C safechecker Makefile.safechecker
make -C safechecker -f Makefile.safechecker \
  theories/template-typechecker/TemplateLNM0Tests.vo
```

Use ordinary universe checking. This work needs neither `quick`/`vos` nor
extraction. The focused initial validation reuses compiled dependencies from
an existing checkout read-only and writes all five new objects in this
worktree; it does not rebuild or modify the CSLib agent's checkout.

The initial `Print Assumptions` audit covers eight range, closing and beta
theorems. The range theorems are closed under the global context; the closing
and reference-beta theorems mention only the existing primitive string,
integer and float *types* in Template syntax. No normalization, guard,
injectivity or additional axioms occur in these syntactic identities.

## Next proof boundary

This is **M0a**, not the complete M0 or a certified fast checker. In particular,
the closing target above is Template syntax, not a constructed annotated PCUIC
typing witness. The next slice should:

1. Define typed immutable free-variable declarations, their order/freshness
   invariant and the relation to closing assignments and reference contexts.
2. Prove the annotated-PCUIC beta/zeta `reaches` statements using the exact
   substitution boundary already established here, and the delta border.
3. Extend syntax and binder accounting for cases and recursive blocks before
   using them. Preserve the actual recursion guard and never evaluate SProp
   scrutinees/proofs as a computational shortcut.
4. Add the cache-free fuelled checker and positive constant-acceptance theorem;
   unsupported, negative and exhausted computations must defer to reference.
5. Only afterward add verified cache state/transport and explicit native
   interning/metadata invariants. The prototype's physical identity/node IDs
   cannot silently become trusted acceptance evidence.

The prototype's fail-open timeout/OOM continuation and failure-masking build
script are not used by this branch. Their hardening remains a separate task
before treating prototype runs as genuine complete-checking evidence. No
claim is made here to discharge the reference checker's existing guard,
normalization, injectivity, extraction or input-translation assumptions.


## M0b: immutable typed contexts and annotated steps

The second slice adds `TemplateLNContexts`, `TemplateLNTyping`,
`TemplateLNReduction`, and `TemplateLNContextTests`.

A free-variable context is a newest-first list of immutable declarations.
Each declaration stores a positive ID, its binder name/relevance, an optional
value, and its LN type. Its type/value may refer only to older declarations,
with no loose bound indices. The ordering predicate rejects shadowing,
self-reference and forward references. A logical positive counter above all
existing IDs supplies a fresh name, including for every supported term.
No machine-integer representation or cache lifetime assumption is added.

Closing each declaration uses the older tail, not the entire context. Closing
a supported term after adding a fresh declaration is proved to be exactly
one reference lift. Lookup returns the same positional declaration, and a
`realizes` witness relates this syntax to an actual well-formed annotated
PCUIC context with exactly the same Template erasure. Extending that witness
requires actual sorting, relevance and, for definitions, value typing.
Successful free-variable lookup has the actual reference `type_Rel` typing,
including the reference lifting of its declared type.

`annotated_step` records an annotated reference redex and reduct, **both**
typings, typed conversion, and their exact LN closing equations. The beta
and zeta lemmas derive these from actual reference typing premises and the
M0a substitution identity. The local-definition lemma carries actual
lookup/body evidence and a `Relevant` premise. For a newly introduced
relevant definition, its LN reduct is proved to be exactly its stored value;
freshness/support justify the closing shift. No evaluator or proof-scrutinee
dispatch is implemented here.

The added regressions include dependent declarations and definitions,
lookup/order and closing offsets, name reuse/self/forward-reference
rejection, fresh counters, a real annotated identity beta step, a zeta step
preserving a free argument, and an annotated dependent local-definition step.

This slice establishes the correspondence with explicitly supplied source
annotations and typings. The sections below describe the later inference and
constant-checking entries that build on it.

The M0b assumption audit queries seven context/step lemmas. The typed-step
witnesses reuse the existing PCUIC conversion-boundary theorem and its existing
primitive specifications; all printed global declarations are included in the
previous checker-root audit. Checker flags, the actual guard and its
correctness, positivity/stability, and the well-formed source environment
remain explicit parameters. No global normalization/injectivity premise,
new axiom or native realization is introduced by these lemmas.

## Typed readback and bounded comparison

Context and term readback check that closing reconstructs the original
Template syntax. The context reader processes declarations oldest first,
allocates fresh positive IDs and closes each stored type and body against
its own older tail. Lookup of an older declaration agrees with the lifted
type and body in the full context. Term readback proves scope, name support
and exact closing from its recursive checks. Relative lookup checks the
selected name's position, and application readback requires a nonempty
spine with a nonapplication head. Annotation reconstruction covers sorts,
variables, declared constants, products, lambdas, lets and applications
given their checked premises.

The bounded comparator performs beta and zeta reduction and unfolds relevant
local and global definitions under a supplied policy. It can expose an
application head and instantiate a syntactic lambda prefix in one
substitution. Both paths have annotated PCUIC correspondence proofs.
The comparator checks binder-name agreement up to renaming before reduction
and on the closed residuals. It compares binder relevance and projection
metadata explicitly, and requires exact syntax for forms outside its
recursive comparison. Positive results use the reference shortcut soundness
theorem at the actual common carrier. Unresolved comparisons and unsupported
readback defer to the reference comparison. The entry checks for SProp before reading or
reducing either operand.

`TemplateLNInferenceComparison.infer_completed` runs reference inference,
joining and sorting, then invokes the LN comparison with the reference
fallback. Its correctness theorem gives the reference Boolean agreement for
typed operands under the existing checker hypotheses. Integration tests run
both the positive and the negative paths through the completed reference
runner. This is a separate Rocq entry point for the binder fragment and is
available independently of the shipped pipeline.

The optional `infer_atomic_completed` entry also tries LN inference for the
two operands at the start of that pipeline. It handles sorts, local variables,
declared constants, native natural literals and inductive or constructor
heads when the reference builder produces the same bare head. A successful
atomic result has a typed reconstruction and agrees exactly with the
reference reader's erased result. The reference reader handles declined
atoms. The existing join and sort computations remain in the pipeline.


## Cache-free inference and constant checking

`TemplateLNBinderInference` infers dependent products, lambdas, lets and
application spines. It opens binders with fresh names in immutable contexts.
Applications check arguments in order and instantiate the dependent result
after each argument. They expose hidden products with bounded root reduction.
Type checking first compares closed erasures up to binder names, then
tries the same comparison on residual types after bounded reduction. Global unfolding for these attempts
respects the translated declaration's height.

Fully applied inductives and constructors use the actual declaration telescope.
The checker instantiates each domain with the preceding arguments. A telescope
definition contributes to the substitution without consuming a supplied
argument. The annotated proof constructs the original saturated head at its
computed type.

Projection inference uses the reference record metadata to instantiate the
dependent field type. Reduction can expose a relevant receiver and select a
field of an exposed constructor. Reduction also descends through nested receivers and projected function
heads, preserving the original application arguments. The proof derives
receiver relevance and selection correctness from the actual annotated
projection typing.

`TemplateLNConstantCheck` checks an ordinary constant's reference cast view
and declared relevance. Its positive result supplies a genuine annotated
PCUIC constant judgment with the exact checked erasure. The reference
constant worker handles unsupported syntax, exhausted fuel, bodyless
constants and quotients.

`TemplateLNEnvironment` provides an opt-in declaration walk. It checks
name freshness and universes, then runs the LN constant worker over the
actual checked prefix. It delegates inductive and registered primitive
checks to the existing workers. Its correctness theorem establishes a
well-formed annotated environment and reference adaptation for every
accepted environment, under the existing declaration worker and checker
contracts. The standard CLI continues to use its existing entry point.

## Extracted pilot

Build the reference dependencies and the registered LN modules with the
configured Rocq toolchain. The pilot builder also accepts a separate
checkout of compiled reference dependencies.

```sh
python3 tools/benchmarks/ln-checker-m0/native_pilot.py /tmp/ln-pilot
/tmp/ln-pilot/pilot.exe pipeline/fixtures/lean/DirectImport.ndjson --environment
```

The environment mode imports one Lean export and checks all of its
declarations through both workers. It compares their verdicts and the
serialized checked environments. The constant mode accepts the input path
and an optional exact exported constant name. It compares each constant
using the same canonical dependency views for both workers and reports
which constants used the positive LN path. The two modes exercise different
boundaries, so the per-constant results carry no claim about dependency
proofs. The native pilot uses the existing extraction configuration and
runtime hooks. The LN proof development adds no inference cache or native
interning invariant.

## Literal and sort exposure

The root reducer exposes a compact natural as zero or as one successor of
a compact predecessor. The proof uses the original annotated PCUIC literal
rule under its actual metadata and typing premises. Sort exposure in
inference uses the same certified bounded reduction. Binder domains,
product codomains and expected types can now reveal a sort through a
transparent definition. Scope and free-name checks use one traversal.

Set `ROCQ4ALL_LN_PILOT_FUEL` to choose the pilot's budget, which defaults to
8. Three runs of the 141-constant diagnostic at each budget gave 44 direct
LN accepts at 8 and 51 at 16, 32 and 64. All checked results agreed with the
reference worker. The constant diagnostic uses canonical dependency views.

## Checking relevant cases

The optional constant checker can check a case at the end of a leading
lambda or let prefix. The reference eliminator checker validates the
inductive and its universe instance, derives the motive and branch
contexts, and checks elimination shape. The LN callbacks infer the
scrutinee, motive and branches in those contexts. The successful inference
returns the original motive application as the case type.

A context extension reads added declarations against their older tails.
It keeps the free variable IDs of the parent context and assigns fresh IDs
to the added declarations. The block opening and closing theorem accounts
for their newest-first order. The case checker declines irrelevant cases
and declines SProp when checking against a sorted expected type. A failed
attempt leaves the original declaration checker in charge.

## Validation

All 24 LN modules compiled with normal universe checking, including 113
examples. Assumption queries for conversion, constant and environment
correctness reported only globals already present in the reference checker
audit. The explicit guard, normalization and environment correspondence
premises remain in the theorems.

The fuel-8 native pilot accepted nine complete environments through both
workers and compared the checked outputs declaration by declaration.
`bad_bvar` declined in both workers. Three further fixtures declined in the
shared Lean importer before checking. The separate constant diagnostic
matched 141 worker results, with 48 positive LN probes.

| Complete environment | LN entry | Reference entry |
| --- | ---: | ---: |
| S1.r5 | 91.28 s | 87.08 s |
| Int32 | 55.88 s | 53.30 s |

Each row times one run per entry. The LN entry was about 5% slower on each of these runs. The positive constant path still depends on
support for the syntax and the available type comparisons, so the benchmark
records its coverage alongside the timings. See the
[validation receipt](../tools/benchmarks/ln-checker-m0/case-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/case-assumptions.txt).

### Nested case checking

The case entry also follows relevant cases in motives, scrutinees and branches,
including leading lambdas and lets. The descent budget limits nesting depth.
Each sibling uses its own reference-derived context, preserving the parent
free-variable names. A nested Boolean case succeeds with budget two and
declines with budget one.

All 24 modules and 115 examples compiled. The pilot matched the reference
checked output on all nine accepted original environments. It measured
81.84 s versus 83.39 s for S1.r5 and 53.08 s versus 53.72 s for Int32.
Direct LN acceptance remained at 48 of 141 in the constant diagnostics.
See the [validation receipt](../tools/benchmarks/ln-checker-m0/nested-case-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/nested-case-assumptions.txt).

### Checking recursive blocks

The optional constant checker checks root fixpoints and cofixpoints through
the reference recursive-block checker. LN inference checks the declared
types and bodies in the actual reference contexts. A recursive body can
use the existing case entry. The reference checker verifies the selected
index and passes the original definitions to the caller's guard.
Ineligible or declined bodies use the original declaration checker.

All 25 modules and 120 examples compiled. The new tests exercise recursive
references in the extended context, guard decline, the cofix flag and a
missing definition index. The nine accepted original environments produced
identical checked output in both workers. Direct LN acceptance remained at
48 of 141 in the constant diagnostics. The recursor bodies in the fixture
set still require reference fallback.
See the [validation receipt](../tools/benchmarks/ln-checker-m0/recursive-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/recursive-assumptions.txt).

### Applications in case and recursive bodies

The bounded body checker follows canonical nonempty application spines. It
infers the head and uses the reference spine checker to validate arguments
against dependent domains. This also covers recursive calls that enclose a
case in an argument.

All 25 modules and 122 examples compiled with normal universe checking.
The pilot matched all 141 constant comparisons and accepted 52 directly
through LN, up from 48. The new successes include `Chain.rec` in DirectImport
and `Nat.rec` in DirectImport, NestedPipeline and QuotImport. Both workers
produced identical checked output on all nine accepted environments. S1.r5
took 81.52 s through the LN entry and 83.88 s through the reference entry.
Int32 took 51.25 s and 50.90 s respectively. Each timing is from one run.
See the [validation receipt](../tools/benchmarks/ln-checker-m0/application-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/application-assumptions.txt).

### Recursive blocks inside recursive bodies

The bounded checker now handles local fixpoints and cofixpoints in recursive
bodies, including blocks in application heads inside case branches. It checks
each signature and body in the reference contexts and passes the original
block and its enclosing context to the caller's guard. Nested blocks use the
remaining descent budget. The two added examples exercise guard calls in the
local context and fallback when the inner guard declines.

All 25 modules and 124 examples compiled with normal universe checking.
At fuel 64, the pilot matched all 141 constant comparisons and accepted 74
through LN. The application-spine milestone accepted 69 at the same fuel.
The five gains were the two original `PolyTree.rec` declarations and
`IndexedTree.rec`, `ListTree.rec`, and `RepeatedListTree.rec` in NestedPipeline.
Both workers produced identical checked output on the nine accepted
original environments.
S1.r5 took 83.67 s through the LN entry and 83.54 s through the reference
entry. Int32 took 54.86 s and 50.95 s respectively. Each timing is from one
run. The comparison used the pilot's fuel override. The default remains 8.
See the [validation receipt](../tools/benchmarks/ln-checker-m0/nested-block-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/nested-block-assumptions.txt).

### Exact comparison in the local context

Binder inference now compares locally nameless terms directly when both
types share an immutable context. The exact comparison checks free names,
bound indices, binder annotations, and the other syntax fields. On a
miss, it uses the existing comparison after closing. The equivalence lemma
proves that the two-stage Boolean returns the same result as the original
comparison for every pair of terms.

In three alternating samples over 2,464 Int32 declarations, median time in
the pure LN probe fell from 0.828 s to 0.791 s at fuel 8 and from 3.859 s to
3.575 s at fuel 64. These timings exclude import, declaration setup, and
reference fallback. The probes accepted 620 and 814 declarations at the
respective budgets in both builds. The complete pilot matched all 141
constant comparisons, with 74 direct LN accepts at fuel 64, and returned
equal checked output on the nine accepted original environments.
See the [validation receipt](../tools/benchmarks/ln-checker-m0/local-comparison-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/local-comparison-assumptions.txt).

## Products containing cases

Bounded inference now checks dependent products through the reference product
rule. It checks the original domain and its binder relevance, then checks the
codomain in the context extended by that domain. This lets the bounded checker
infer a product even when a case occurs in its codomain. The proof uses
`direct_product_correct` with the annotated typing evidence for both children.

Regular universe checking passed for 25 modules and 125 examples. The native
pilot at fuel 64 matched all 141 constant verdicts and retained 74 direct LN
accepts. Both entries produced identical checked output for all nine accepted
environments. The LN and reference entries took 76.51 s and 77.87 s on S1.r5,
and 54.10 s and 50.33 s on Int32. The assumption audit reports only globals
already present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/product-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/product-assumptions.txt).

### Application readback

Readback visits application arguments in order. It returns as soon as an
argument cannot be read. The Rocq equivalence lemma proves that this returns
the same result as the previous right fold.

The normal-universe rebuild passed for 25 LN modules and 125 examples. At
fuel 64, the native pilot retained all 74 direct LN accepts across 141
matching constant verdicts. The nine accepted environments produced the
same checked output through both entries. LN/reference checking took
76.35/82.18 s on S1.r5 and 53.73/51.94 s on Int32. Isolated Int32 LN probe
medians over three alternating runs per build were 0.814/0.789 s at fuel 8
and 3.647/3.595 s at fuel 64 for the previous and new readback. The two
builds accepted 620 and 814 of 2,464 declarations respectively at those
budgets. The assumption audit used only globals present in the reference
audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/readback-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/readback-assumptions.txt).

### Recursive blocks in case branches

The constant checker passes its configured recursive guard through case
inference. It checks a nested fixpoint or cofixpoint against the original
definition block in the reconstructed branch context. A declined guard
reaches the reference continuation. The standalone case entry still works
without a guard.

The normal-universe build passed for 25 LN modules and 127 examples. At
fuel 64, the native pilot retained 74 direct LN accepts across 141 matching
constant verdicts. All nine accepted environments produced identical
checked output through both entries. LN/reference checking took
75.48/75.43 s on S1.r5 and 53.07/51.32 s on Int32. The assumption audit used
only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/guarded-case-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/guarded-case-assumptions.txt).

### Numerals behind primitive projections

The arithmetic evaluator can now propose a numeral for a unary wrapper
that projects a field of an explicit constructor. It matches the
constructor's inductive family and skips its parameters before reading
the field. The proposal still sends the original projection application
to the existing numeral type and conversion checks.

In the original S1.r5 input, this allows the checker to validate
`Pw.x (Pw.mk 5 1)` as the exponent of `Nat.pow`. The subsequent
power comparison uses the existing checked arithmetic rule.

The fresh native build checked the original S1.r5 environment in
10.60/9.32 ms through the LN/reference entries at fuel 64, compared with
75.48/75.43 s on the parent commit. The default fuel of 8 took
9.85/9.00 ms. Both entries returned identical checked output. The
Int32 comparison also returned identical output and took 52.01/50.93 s.
The DTreeMap `balanceL._proof_12` spot check accepted through both staged
entries after the direct LN shortcut declined.

The normal-universe build passed 139 modules, including the 25 LN
modules and four arithmetic parsing examples. The fuel-64 pilot matched
141 constant verdicts, retained 74 direct LN accepts, and returned
identical checked output on nine accepted environments. The assumption
audit used only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/projected-scalar-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/projected-scalar-assumptions.txt).

## Final comparison for inferred lambda types

For a relevant lambda with a declared product type, a pure LN check can
infer the body type and still decline during bounded comparison. With
positive fuel, the checker can now use LN inference and the configured
typed comparison backend to finish that check. The rule keeps the
original declaration and calls the reference continuation on decline.

The normal-universe tests cover a lambda whose product codomain needs
conversion under a binder. At fuel 64, the native pilot matched all 141
constant verdicts and accepted 91 directly, up from 74 at matched fuel.
At the default fuel of 8, the three import fixtures matched all 134
verdicts and direct accepts rose from 47 to 51.

The nine accepted environments returned identical checked output.
The LN/reference times were 10.68/8.92 ms for S1.r5 and 52.65/50.09 s
for Int32. The DTreeMap `balanceL._proof_12` spot check still used the
reference continuation. The three assumption queries used only globals
present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/inferred-body-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/inferred-body-assumptions.txt).

## Bounded inference for expected types

When pure LN inference of an expected type declines, the elimination
checker now tries bounded inference before sorting the type and
checking the subject. Recursive and case checking supply the configured
guard. The standalone case entry retains its unguarded interface. The
final comparison still declines when the expected type has sort SProp.

The normal-universe build passed all 130 LN examples, including a case
constant checked against a type that is itself a case. At fuel 64, all
141 constant verdicts matched and the pilot retained 91 direct accepts.
The nine accepted environments returned identical checked output.
LN/reference checking took 10.78/8.97 ms for S1.r5 and 53.02/50.74 s
for Int32. The audit used only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/expected-sort-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/expected-sort-assumptions.txt).

## Applications at the constant boundary

When pure inference declines a relevant constant body with a nonempty
application spine, the constant checker can now use bounded inference
for the head and arguments. This path checks recursive heads with the
configured guard and compares the inferred type with the original
declared type. A declined check uses the original continuation.

All 131 LN examples passed under normal universe checking, including an
application with a recursive head. At fuel 64, the pilot increased
direct accepts from 91 to 98 across 141 matching constant verdicts.
At the default fuel of 8, the same seven NestedPipeline declarations
raised direct accepts from 51 to 58 across the three import fixtures.
All nine accepted environments produced identical checked output.
LN/reference checking took 10.62/8.92 ms for S1.r5 and 51.70/49.15 s
for Int32. The assumption audit used only globals present in the
reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/root-application-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/root-application-assumptions.txt).

## Projections in bounded inference

When a projection receiver needs bounded inference, the checker now
passes its inferred type to the reference projection rule. That rule
checks the original projection metadata and instantiates the field
type. The regression projects a dependent field from a Boolean case
whose branches construct the record.

All 132 LN examples passed under normal universe checking. At fuel 64,
all 141 constant verdicts matched, with 98 direct LN accepts. The nine
accepted environments produced identical checked output. LN/reference
checking took 10.95/9.05 ms for S1.r5 and 54.04/51.39 s for Int32. The
assumption audit used only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/bounded-projection-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/bounded-projection-assumptions.txt).

## Bounded inference under lambdas

The constant checker now retries bounded inference when pure inference
declines a relevant lambda with a declared product type. Recursive
blocks in the body use the configured guard in their local context.
The inferred type is checked against the original declaration, and a
decline uses the reference continuation.

All 133 LN examples passed under normal universe checking, including a
lambda that applies a recursive block under its binder. At fuel 64,
all 141 constant verdicts matched, and direct accepts rose from 98 to
107. At the default fuel of 8, direct accepts across the three import
fixtures rose from 58 to 79. The nine accepted environments produced
identical checked output. LN/reference checking took 12.94/9.04 ms for
S1.r5 and 53.04/50.77 s for Int32. The assumption audit used only globals
present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/lambda-retry-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/lambda-retry-assumptions.txt).

## Typed proof irrelevance and eta

The inferred-comparison entry uses the common carrier established by
inference, joining, and sorting. At an SProp carrier, proof irrelevance
certifies equality before the final comparison inspects either proof.
At a syntactic product, the checker can recognize a lambda as the eta
expansion of the other operand by comparing the two bodies modulo binder
names. For a zero-field eta record, it checks the carrier's constructor,
index, and projection metadata. Other comparisons use the bounded
comparison and its reference continuation.

All 137 LN examples passed under normal universe checking. The new
fixtures exercise distinct SProp proofs, function eta, distinct values
of a zero-field record, and rejection of a two-constructor inductive by
the unit rule. The four-query audit used only globals present in the
reference audit. These changes apply to the inferred-comparison entry.
The native environment pilot exercises a separate checking path.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/typed-comparison-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/typed-comparison-assumptions.txt).

## Bidirectional lambda checking

For a relevant lambda with a syntactic product as its declared type,
the constant checker can check the body against the expected codomain
under the original binder. It uses the reference rule to check domain
conversion and binder relevance. Body inference uses the configured
recursive guard in the extended context. If this attempt declines, the
checker tries its existing inference path and then the reference continuation.

All 138 LN examples passed under normal universe checking. At fuel 8,
direct accepts rose from 79 to 80 across the three import fixtures, with
`NestedPipeline.Tree.rec_1` newly accepted. At fuel 64, all 141 constant
verdicts matched and 107 used the direct path. The nine accepted
environments had identical checked outputs. S1.r5 took 13.70 ms with LN
and 8.93 ms with the reference. Int32 took 53.79 s with LN and 50.95 s
with the reference. The three-query assumption audit used only globals
present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/bidirectional-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/bidirectional-assumptions.txt).

## Bidirectional let checking

For a relevant let binding, the checker sorts the original annotation,
checks the bound value against it, and checks the body under the original
definition against the weakened expected type. Bounded inference within
the body receives the configured guard. The new fixture checks that a
recursive application sees the let definition in its guard context.

All 139 LN examples passed under normal universe checking. At fuel 64,
all 141 constant verdicts matched and 107 used the direct path. At
default fuel, 80 of 134 import declarations used the direct path, as in
the lambda milestone. The nine accepted environments had identical
checked outputs. S1.r5 took 13.87 ms with LN and 9.12 ms with the
reference. Int32 took 54.09 s with LN and 53.36 s with the reference.
The three-query audit used only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/bidirectional-let-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/bidirectional-let-assumptions.txt).

## Bidirectional checking through nested binders

A bounded checker follows consecutive lambdas and lets. Each lambda
checks its body against the declared product's codomain, and each let
weakens the expected type under the original definition. Beyond the
binder budget, the checker infers the remaining term and compares its
type. Recursive blocks reached under these binders use the configured
guard with the original local declarations.

All 140 LN examples passed under normal universe checking, including a
recursive application under two lambda binders and a let. At fuel 8,
direct accepts rose from 80 to 82 across 134 import declarations, adding
both `NestedPipeline.RepeatedTree` auxiliary recursors. At fuel 64,
107 of 141 declarations used the direct path and all verdicts matched.
The nine accepted environments had identical checked outputs.
S1.r5 took 16.04 ms with LN and 9.56 ms with the reference. Int32 took
53.94 s with LN and 50.44 s with the reference. The assumption audit used
only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/nested-bidirectional-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/nested-bidirectional-assumptions.txt).

## Local variables under case-typed binders

When pure LN inference declines a local variable, the bounded checker
can look up its declaration in the original reference context and lift
the declared type by the variable's index plus one. This lets
bidirectional checking continue when a binder annotation, such as a
case expression, cannot be read back into the LN context. The proof uses
the annotated variable rule and the original declaration's translated type.

All 141 LN examples passed under normal universe checking. Native
validation matched all 141 constant verdicts at fuel 64, with 107
direct accepts. At fuel 8, 82 of 134 import declarations used the direct
path. The nine accepted environments had identical checked output.
S1.r5 took 15.70 ms with LN and 9.43 ms with the reference. Int32 took
53.56 s with LN and 50.83 s with the reference. The assumption audit used
only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/relative-retry-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/relative-retry-assumptions.txt).

## Projections at the constant boundary

For a relevant constant with a projection body, bounded inference
checks the original receiver and field metadata before comparing the
inferred field type with the original declared type. A decline uses
the reference continuation. The new fixture checks a projection whose
receiver is a case returning parameterized records.

All 142 LN examples passed under normal universe checking. The native
pilot matched all 141 constant verdicts at fuel 64, with 107 direct
accepts. At fuel 8, 82 of 134 import declarations used the direct path.
The nine accepted environments had identical checked output. S1.r5
took 15.85 ms with LN and 9.51 ms with the reference. Int32 took
54.99 s with LN and 51.94 s with the reference. The assumption audit
used only globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/root-projection-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/root-projection-assumptions.txt).

## Local applications in the original context

When a binder declaration prevents LN context readback, bounded
inference can still check an application of local variables in the
original context. It looks up each relative variable with its original
lifted type and uses the certified reference spine checker on the
original arguments. The new fixture applies a local function to a
variable whose declared type is a case expression.

All 143 LN examples passed under normal universe checking. The native
pilot matched all 141 constant verdicts at fuel 64, with 107 direct
accepts. At fuel 8, 82 of 134 import declarations used the direct path.
The nine accepted environments had identical checked output. S1.r5
took 16.09 ms with LN and 9.48 ms with the reference. Int32 took 54.27 s
with LN and 51.05 s with the reference. The assumption audit used only
globals present in the reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/local-spine-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/local-spine-assumptions.txt).

## Reusing the context when inference retries

A successful context readback now serves both pure and bounded
inference. If readback declines, the retry uses the existing
original-context variable and application checks. The theorem
`infer_with_retry_spec` proves that the result is identical to the
previous computation.

All 143 LN examples passed under normal universe checking. At fuel 64
the pilot matched 141 constant verdicts, with 107 direct accepts.
At fuel 8 it retained 82 direct accepts across 134 import declarations.
All nine accepted environments had identical checked output. LN and
reference times were 16.30 and 9.35 ms for S1.r5, and 54.06 and 51.18 s
for Int32. The assumption audit used only globals present in the
reference audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/reuse-context-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/reuse-context-assumptions.txt).

## Typed eta for records with fields

The inferred comparison entry uses the declared record metadata to compare
the original field projections at a common sorted carrier. A projection from
constructor zero of the matching family can expose its field before alpha
comparison. The proof checks the paired field conversions under the
dependent constructor telescope and derives conversion of the original
records. The same rule covers zero-field records. Records with irrelevant
fields and fields that the shortcut cannot equate use the existing
comparison continuation.

All 145 LN examples passed with normal universe checking. The new examples
cover a parameterized record and a pair of records with different fields.
The three-query assumption audit used only globals present in the reference
audit. This rule is exercised through the inferred comparison entry. The
environment-pilot results are recorded in the preceding milestone.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/record-eta-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/record-eta-assumptions.txt).

### Verified cache for bounded type reduction

With caching enabled, the constant probe starts a fresh Rocq cache for each
declaration. A lookup checks the exact locally nameless term and local context,
including binder annotations, types, and optional definition bodies. The global
declarations and unfolding policy are fixed for the probe, and the reducer
always uses eight steps. The table retains up to 16 successful reductions and
starts a new table when full.

The cache invariant ties every stored result to the existing reducer.
`check_template_cached_spec` proves equality with the cache-free checker,
including declines. Both versions share the inference algorithm. The cache
regressions exercise a repeated lookup and two contexts that bind the same
positive name to different definitions.

The default checker uses the cache-free path. Set
`ROCQ4ALL_LN_PILOT_CACHE=1` to enable the verified cache in the native pilot.
Run `pilot.exe INPUT --probe` with the flag set to `0` and `1` to measure
the constant probe alone. The output gives the number of declarations
probed, the number accepted, and the accumulated probe time in seconds.

Three alternating pairs per input and fuel used the same native executable
with caching disabled and enabled. Median probe times in seconds were:

| Original export | Inference fuel | Cache disabled | Cache enabled |
| --- | ---: | ---: | ---: |
| Int32 | 8 | 0.802 | 0.788 |
| Int32 | 64 | 3.196 | 3.580 |
| DTreeMap | 8 | 0.384 | 0.384 |
| DTreeMap | 64 | 1.559 | 1.544 |

The probe acceptance counts matched in each pair. The cache remains opt-in
because it did not yield a consistent speedup on these inputs.

All 147 LN examples passed with ordinary universe checking. At fuel 64 the
pilot retained 107 direct accepts across 141 matching constant verdicts.
At fuel 8 both cache modes had 82 direct accepts across 134 import
declarations. The reference and cache-enabled checks produced identical
outputs for nine accepted environments, including the original S1.r5 and
Int32 exports. Checking times for those exports were 16.58/9.36 ms and
53.88/50.91 s for LN/reference, respectively. The DTreeMap
`balanceL._proof_12` shortcut declined in both cache modes and the staged
checks accepted it. The reported assumptions were a subset of the reference
audit.

See the [validation receipt](../tools/benchmarks/ln-checker-m0/verified-cache-validation.json)
and [assumption output](../tools/benchmarks/ln-checker-m0/verified-cache-assumptions.txt).

## Fuel-free checking for ordinary constants

`TemplateLNKernelReadback` uses binder depth to distinguish bound indices
from positive free names in full kernel syntax. It retains original case,
projection, recursion, and primitive metadata, and proves that closing a
read term recovers the original syntax. In-scope free names are stable
when the context grows.
Out-of-scope relative indices survive the round trip so checking can reject
them.

`TemplateLNComplete` traverses the encoded syntax by structural recursion
and invokes the certified direct rules on original rule inputs. Local weak-head
exposure and cumulativity use the configured reference backend. Its existing
deep-normalization and injectivity premises certify those requests, including
the reference proof-irrelevance path. The actual guard checks the original
fixpoint or cofixpoint block in its original context. The proof establishes
exact agreement with reference inference on raw inputs. It derives
definedness and annotated soundness in well-formed contexts, and acceptance
of typed erasures, including a sorted inferred type that raises to the source
type.

`ROCQ4ALL_LN_PILOT_COMPLETE=1` selects the fuel-free ordinary-constant
worker. It checks the original cast views and returns the same checked
constant view using the reference completeness assumptions, including guard
completeness. The environment entry retains the dedicated inductive,
registered-primitive, and quotient paths. The bounded pilot remains the
default.

The pilot ran with fuel set to zero and the cache disabled. It matched all
141 reference constant verdicts and produced identical checked output for
ten accepted environments. Both workers declined the dangling-index
environment. Complete and reference checking took 9.43/9.25 ms on S1.r5,
54.43/51.78 s on Int32, and 23.09/22.01 s on DTreeMap. The validation
includes 153 Rocq examples with normal universe checking and an assumptions
audit within the existing reference audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/completeness-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/completeness-assumptions.txt)

## Skip closed subtrees during kernel readback

The complete worker now uses the existing syntax summary to skip canonical
subtrees whose variables are bound at the current cutoff. The same traversal
handles encoding and decoding. `map_free_skipping_exact` proves equality
with the original traversal on every input, including noncanonical terms.

The complete pilot matched all 141 constant verdicts and produced identical
checked output on ten accepted environments. All 153 Rocq examples passed.
Complete/reference checking took 9.06/9.09 ms on S1.r5, 51.06/51.36 s on
Int32, and 21.42/22.37 s on DTreeMap. These are single-run timings.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/closed-summary-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/closed-summary-assumptions.txt)

## Route list equality through ordinary conversion

An explicit `BEq.beq` application at a `List` carrier now goes through
the ordinary converter without the speculative arithmetic inference pass.
The selector only controls whether to try that proposal. Conversion still
checks the original operands. Scalar requests keep their existing schedule.
The probe agreement and readiness proofs cover the new selector, and two
scheduling examples cover list deferral and scalar selection.

On a dependency-closed slice of the pinned CSLib export, the complete
checker checked `Lean.Grind.Ring.OfSemiring.mul_helper@0` in 62.22 s
after the change, compared with 99.39 s before it. Both runs accepted
and produced the same checked declaration as their reference run.
`CommRing.orzechProperty@0` took 130.17 s before and 128.49 s after
on the same slice. These are single-run timings.

The complete pilot matched 141 constant verdicts and returned identical
checked output on ten accepted environments. Both workers declined the
dangling-index fixture. Complete/reference checking took 9.26/9.08 ms
on S1.r5, 53.38/52.52 s on Int32, and 21.92/23.43 s on DTreeMap. The
45-module rebuild used normal universe checking. The assumptions audit
stayed within the reference audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/list-conversion-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/list-conversion-assumptions.txt)
