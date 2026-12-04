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

The extracted checker opens a telescope in one free-name traversal. The exactness proof
composes the individual binder openings and covers indices outside the
context as well as well-scoped terms.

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

## Return immediately for equal types in cumulativity

When the two original Template types are structurally equal, the direct
checker returns the conversion plan before constructing the cumulativity
graph. It uses the existing syntax equality, which can use physical equality
in the extracted checker. The soundness proof derives an annotated type chain
from exact equality of the erasures. Completeness and totality use the immediate
return on equal types and the existing certified policy otherwise. The
production fixtures exercise both the immediate return and the graph for
distinct beta-convertible types.

The complete pilot ran with fuel zero and the cache disabled. All 141
constant verdicts matched, and ten accepted environments produced identical
checked output. Both workers declined the dangling-index fixture.
The 160-module rebuild used normal universe checking. The assumptions audit
stayed within the reference audit.

On the same pinned Ring slice, complete checking of
`CommRing.orzechProperty@0` went from 135.08 s to 117.56 s.
`Lean.Grind.Ring.OfSemiring.mul_helper@0` took 65.28 s before and 65.15 s after.
Both declarations matched the reference checked output. The updated complete
and reference checkers took 8.28/8.25 ms on S1.r5, 46.70/50.59 s on Int32,
and 19.70/21.03 s on DTreeMap. These are single-run timings.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/cumul-equality-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/cumul-equality-assumptions.txt)

## Reduction on the full locally nameless encoding

Local declarations store their types and definitions under stable free names.
Reading a well-scoped term after context weakening produces the same encoded
term. The lookup proof relates the stored type to the lifted type in the
original context. Parallel substitution, recursive block unfolding, and
constructor field instantiation commute with reading, including substitutions
into let fields of a constructor telescope.

The encoded reducer removes casts and lets, batches beta steps, unfolds
relevant local definitions and permitted global constants, and selects record
fields. It can reduce an application head or projection receiver while carrying
the pending arguments in their encoded form. Rocq certifies reachability of
every result. Positive residual comparisons certify conversion of values or an
annotated chain between sorted types. The typed SProp entry uses proof
irrelevance before inspecting either proof.

These are bounded reduction and positive comparison rules. The complete
checker still uses the existing local backend. A replacement needs an encoded
decision procedure with definedness and completeness proofs over the
deep-normalization domain, including elimination and comparison rules beyond
the head fragment.

The six-module rebuild and all 167 LN examples passed with ordinary universe
checking. The six-query audit used only assumptions present in the reference
audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-reduction-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-reduction-assumptions.txt)

### Relevant case reduction on encoded terms

Encoded relevance uses the original binder and declaration annotations. Its
agreement theorem relates the result to Template relevance, and its typed
theorem relates it to the sort of the original carrier.

The head reducer can now expose a relevant case scrutinee and contract a
constructor case directly on the full locally nameless encoding. It checks the
original inductive family, masked universe instance, constructor and branch.
It reconstructs the constructor's field telescope, including let fields, and
substitutes the encoded field values into the encoded branch. The scrutinee
descent requires a relevant inductive declaration. SProp comparison still uses
the sorted carrier before inspecting either proof.

The case step and descent preserve encoded syntax and have annotated
reachability proofs. These rules extend the bounded encoded comparator. The
complete environment pilot continues to use its existing local conversion
backend while the standalone comparator is being developed.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-case-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-case-assumptions.txt)

### Encoded head reduction without a caller budget

The encoded head rules now expose one constructor of a compact natural and
unfold a cofixpoint under a projection. They rebuild the projection over the
unfolded body with its original arguments. Both steps have annotated
reachability certificates.

The head-reduction loop uses an executable partial fixpoint. Its graph
characterizes a sequence of encoded steps ending at a term for which the
implemented rules report no step. The reachability theorem certifies each
returned residual. Definedness follows from accessibility of the encoded
step relation. Connecting the relation to the deep-normalization certificate
and covering the remaining head and comparison rules are required before
the complete checker can use this loop for local conversion.

The six-module rebuild and 177 LN examples passed with ordinary universe
checking. The ten-query assumption audit used only globals in the reference
audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-head-loop-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-head-loop-assumptions.txt)

### Constructor-triggered fixpoint unfolding on encoded terms

The head reducer unfolds an encoded fixpoint application when the selected
recursive binder is relevant and its argument already has a constructor at
the head. It substitutes the entire mutual block into the selected body and
reapplies the original encoded arguments. The annotated reachability proof
also covers applications whose erasure passes through arity lifts.

The head loop now traverses projection and case receivers structurally. Its
stability theorem identifies the returned residual as one on which the
implemented step reports no reduction. Fixpoint argument exposure and a
complete locally nameless comparison procedure are still in development.

The six-module rebuild and 180 LN examples passed with ordinary universe
checking. All globals in the twelve-query audit occur in the reference audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-fix-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-fix-assumptions.txt)

### Recursive-argument exposure on encoded terms

The head reducer now steps the selected recursive argument of an encoded
fixpoint application. It checks the original binder's relevance before
inspecting the argument and preserves the rest of the application spine.
The reachability proof reconstructs the typed argument, lifts its
conversion to the whole application, and preserves the encoded context.
A regression exercises a constructor exposed through a local definition
before fixpoint unfolding.

The six-module rebuild and 181 LN examples passed with ordinary universe
checking. All globals in the twelve-query audit occur in the reference
audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-fix-argument-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-fix-argument-assumptions.txt)

### Quotient contraction on encoded terms

The encoded head reducer contracts a registered quotient lift when its
selected binder is relevant and the argument already exposes a quotient
constructor. It checks the original quotient metadata, applies the handler
to the encoded payload, and preserves the remaining arguments. The typed
certificate reuses the annotated quotient rule. The executable contraction
runs on encoded terms.

Three regressions cover contraction to the encoded handler application,
head comparison after beta reduction, and decline without registration.
All 184 LN examples passed with ordinary universe checking. All globals
in the thirteen-query audit occur in the reference audit. The complete
environment pilot still uses its existing local conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-quotient-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-quotient-assumptions.txt)

### Quotient argument exposure on encoded terms

The encoded head reducer steps the selected argument of a registered
quotient eliminator when the original binder is relevant. The annotated
proof identifies the argument in the typed constant spine and lifts its
conversion through the unchanged arguments. The regression exposes a
local definition holding a quotient constructor, then reduces the lift
and its handler application.

The six-module rebuild and 185 LN examples passed with ordinary universe
checking. All globals in the thirteen-query audit occur in the reference
audit. The complete environment pilot still uses its existing local
conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-quotient-argument-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-quotient-argument-assumptions.txt)

### Encoded head comparison without a caller budget

The typed head comparison accepts at an SProp carrier before examining
either operand. At other sorts, it checks exact encoded equality first.
If the terms differ, it runs the encoded head loop on both sides and
checks exact equality of the residuals. The annotated proof composes
reachability of the two reducts with conversion of equal erasures.
Definedness follows from accessibility of the head steps. A false result
indicates that the residual comparison did not establish conversion.

The six-module rebuild and 187 LN examples passed with ordinary universe
checking. All globals in the fifteen-query audit occur in the reference
audit. The complete environment pilot still uses its existing local
conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-head-comparison-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-head-comparison-assumptions.txt)

### Encoded descent through application heads

The head loop steps the function of a canonical application in the
locally nameless encoding, carrying the pending arguments through
unchanged. The annotated proof lifts the function's reduction through
the original application spine. A regression exposes a local record
receiver, projects its function field, and applies that function to the
pending argument.

The six-module rebuild and 188 LN examples passed with ordinary universe
checking. The audited globals are contained in the reference audit.
The complete environment pilot uses its existing local conversion
backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-application-head-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-application-head-assumptions.txt)

### Definedness of encoded head reduction on typed inputs

`reduce_head_typed_defined` proves that the encoded head loop terminates
on well-typed erasures at a relevant carrier under the reference
normalization and injectivity assumptions. Typed reference head totality
supplies a counted execution in the proof. Every successful encoded step
strictly decreases that count and preserves the reference result.
The executable loop runs only the encoded steps. The same theorem
establishes definedness of both reductions in
`compare_head_residuals_typed_defined`.

A malformed empty application around a constructor is rejected when
testing the recursive argument of a fixpoint. This keeps the step in
agreement with the canonical argument spine used in the termination proof.

The six-module rebuild and 189 LN examples passed with ordinary universe
checking. The seventeen-query audit uses only reference globals. The
complete environment pilot continues to use its existing local
conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-head-definedness-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-head-definedness-assumptions.txt)

### Recursive comparison on encoded terms

`TemplateLNKernelConversion.run` uses encoded requests for ordinary
comparison and for neutral heads. It checks relevance before reduction
and accepts SProp comparison without evaluating either proof. For
relevant terms it checks exact encoded equality, discriminates distinct
compact naturals, and exposes heads with the fuel-free encoded reducer.

The comparator handles sorts, dependent products, lambdas and function
eta, variables, constants, inductive and constructor spines, projections,
ordinary applications, and arrays. Recursive comparison beneath a
binder opens both bodies with a fresh name and keeps the encoded local
context. `run_sound` certifies positive answers, and `run_sorted_sound`
yields an annotated conversion chain for independently sorted types.
The certificates reuse the reference typing rules in proofs.

The seven-module rebuild and 194 LN examples passed under ordinary
universe checking. The assumption audit is contained in the reference
audit. The complete environment entry still uses its existing
conversion backend. The new comparison has no recursive verdict
completeness theorem yet.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-conversion-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-conversion-assumptions.txt)

### Comparison of encoded recursive blocks

The encoded neutral comparator checks the selected definition index, block
length, recursive-argument indices, binder relevance, and signatures. It
then opens the bodies over the left block's encoded recursive context and
compares them using the same encoded request graph. Opening a telescope and
building its recursive context agree with reading the corresponding original
syntax, including signatures lifted through earlier definitions.

The seven-module rebuild and 195 LN examples passed under ordinary universe
checking. The fixpoint regression compares recursive calls whose bodies
differ by a let redex. The complete environment entry still uses the
existing local conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-recursive-comparison-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-recursive-comparison-assumptions.txt)

### Comparison of encoded case expressions

The encoded comparator checks the original case metadata and universe
instances, then compares the parameters, inversion indices, and scrutinees.
It builds the motive context and each constructor's field telescope from
the original declarations, including let fields, and opens the paired
bodies in the encoded context. The Rocq proof relates these executions to
annotated case conversion.

The seven-module rebuild and 196 LN examples passed under ordinary universe
checking. The new regression compares two stuck cases whose branches differ
by a let redex. The complete environment entry still uses the existing
local conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-case-comparison-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-case-comparison-assumptions.txt)

### Cumulativity on encoded types

The encoded cumulative checker exposes both types using the fuel-free head
reducer. It checks universe ordering for sorts and requires convertible
domains for products. It opens the two codomains under the expected binder
and checks them recursively. Other heads are compared by the encoded
converter. A successful result proves an annotated `Raise` between the
original types.

Seven modules and 199 LN examples passed under ordinary universe checking.
The new examples cover sort raising, rejection in the reverse direction,
and raising a product codomain. The assumption audit uses only globals
already present in the reference audit. The complete environment entry
still uses the existing local conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-cumulativity-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-cumulativity-assumptions.txt)

### Motive and branch types on encoded terms

The encoded case rules build the motive application and constructor branch
type from the original inductive metadata. They materialize parameter values,
instantiate constructor indices, and retain bound field indices and free
names when lifting parameters and the motive across the field telescope.
The correspondence lemmas recover the original Template rule results.

Seven modules and 201 LN examples passed under ordinary universe checking.
The two new regressions exercise an open parameter in the motive and a
bound constructor field in the branch type. The complete environment
entry still uses the existing local conversion backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-case-types-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-case-types-assumptions.txt)

### Guarded singleton contraction on encoded terms

The singleton rule checks the original elimination metadata, requires
inversion indices and proof-only fields, and compares the motive and
branch types in the encoded field context. After a positive guard it
constructs the field projections, materializes let fields, and
instantiates the branch without evaluating the proof receiver.
`run_singleton_sound` certifies the step when encoded conversion
supplies the guard.

Seven modules and 204 LN examples passed under ordinary universe
checking. The new fixtures exercise a stuck proof receiver, a negative
type guard, and missing inversion indices. The standalone singleton rule
has yet to be connected to the encoded head loop or the complete
environment entry.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-singleton-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-singleton-assumptions.txt)

### Typing and declaration checks on encoded terms

The encoded typing worker takes a locally nameless context and returns locally
nameless types. Relative lookup reads stored types without lifting them.
Products, lambdas, and lets extend that context directly. Abstraction closes the
fresh binder in an inferred lambda type, and encoded substitution specializes
let and application result types. The worker validates constant instances and
checks compact natural literals against their original family metadata. Projection
types are instantiated from original field metadata using the encoded
receiver and its encoded parameters.

Eight modules compiled with ordinary universe checking and all 210 focused
examples passed.

The declaration entry sorts the encoded signature, checks its declared
relevance, and checks the optional body using encoded cumulativity. Positive
results certify annotated typing and exact erasure of the original signature
and body. The existing complete environment entry still needs the remaining
typing rules and completeness proofs before it can switch to this worker.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-typing-validation.json)
and [assumption audit](../tools/benchmarks/ln-checker-m0/kernel-typing-assumptions.txt).

### Primitive literals on encoded terms

The encoded typing worker resolves integer, float, and string literal types
through the original primitive registrations and declaration metadata. For
arrays, it validates the universe, checks the element type, and checks the
default and each element with encoded cumulativity. The proof constructs the
annotated primitive and recovers its exact erasure and encoded type.

Eight modules and all 212 focused Rocq examples passed with ordinary universe
checking. The inference audit used only globals in the reference audit.
The complete environment entry still uses its existing local backend.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-primitives-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-primitives-assumptions.txt)

## Saturated global typing on encoded terms

The encoded worker checks saturated inductive and constructor applications against their declared telescopes. It validates the original universe instance, checks assumptions with encoded cumulativity, and instantiates let declarations without consuming an argument. Constructor results retain the original parameter prefix and recover the indices by substitution on encoded terms.

Eight affected modules and 214 focused examples passed ordinary universe checking. The inference assumption audit stays within the reference audit. The complete environment entry still uses its existing checker.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-global-typing-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-global-typing-assumptions.txt)

## Recursive block typing on encoded terms

The encoded worker checks each fixpoint or cofixpoint signature and its declared relevance, then checks the bodies in the encoded mutual context against the weakened signatures. The configured guard receives the original context and block. The worker selects a signature only after the guard accepts. Its proof reconstructs the annotated block and uses the existing guard specification.

Eight affected modules and 216 focused examples passed ordinary universe checking. The regressions check that the guard sees the original context and that a guard decline rejects the block. The inference assumption audit stays within the reference audit.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-recursive-typing-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-recursive-typing-assumptions.txt)

## Case typing in encoded contexts

The encoded worker checks a case against its original inductive metadata. It
validates the universe instance, checks the parameters and inversion indices,
sorts the motive under its predicate telescope, and checks the scrutinee and
each branch. Its inferred type is the encoded application of the checked motive.
Opening ambient binders preserves the binders of the predicate and its branches.

Eight affected modules and 218 focused examples passed ordinary universe
checking. The new examples exercise a Boolean case and rejection when inversion
indices are required but missing. The inference audit uses globals from the
reference audit. Switching the complete entry to the encoded checker requires
a completeness proof for its local comparisons.

- [Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-case-typing-validation.json)
- [Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-case-typing-assumptions.txt)

## Compare encoded values at a record carrier

The carrier-aware comparison uses the original record metadata to construct
projections of both encoded operands, then compares the projections recursively
in the encoded context. The soundness proof relates those comparisons through
the dependent constructor telescope and derives annotated record eta at the
supplied carrier. At SProp the entry returns before inspecting either operand.
Focused examples exercise distinct locals at a zero-field record, a parameterized
record and its projection expansion, and unequal primitive integers.

The typed head-reduction replay theorem preserves the reference result and its
annotated normal witness, with a nonincreasing count of retained work. The
reference execution supplies evidence for the proof. Runtime head reduction
continues to execute the encoded steps. Establishing agreement of the encoded
stopping cases and proving recursive conversion completeness remain prerequisites
for switching the complete environment checker.

Eight modules and 221 focused Rocq examples passed with ordinary universe
checking. The four assumption queries used only globals in the reference audit.
[Validation](../tools/benchmarks/ln-checker-m0/kernel-typed-comparison-validation.json)
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-typed-comparison-assumptions.txt)

### Function carriers and guarded singleton head exposure

Carrier-aware comparison exposes the encoded carrier before dispatching to
function or record eta. At a product it compares the eta bodies under an
encoded assumption. Its soundness proof relates those bodies to the annotated
eta expansions and transports the conversion to the original carrier.

The encoded typing worker now tries guarded singleton contraction after
ordinary encoded head exposure. A successful contraction restarts exposure
on the encoded result. Relevance is checked before inspecting the subject,
and the singleton rule constructs its result without evaluating the proof
receiver. The reachability theorem composes the ordinary and singleton
certificates along an observed run.

Eight modules and 223 focused Rocq examples passed with universe checking.
The three assumption queries stayed within the reference audit. The complete
environment entry still uses its existing local conversion backend.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-function-singleton-validation.json) · [Assumptions](../tools/benchmarks/ln-checker-m0/kernel-function-singleton-assumptions.txt)

### Singleton-aware encoded conversion and cumulativity

Encoded comparison now accepts a certified head reducer. The singleton-aware
entry uses guarded singleton exposure on either operand, and encoded
cumulativity uses that entry for both product domains and other head shapes.
The singleton guard calls the ordinary encoded comparator. Positive comparison
and cumulativity results retain their annotated conversion and `Raise`
certificates.

Eight Rocq modules and 224 focused examples passed under normal universe
checking, including an encoded comparison that reduces a singleton case on a
stuck proof. The three-query assumption audit stayed within the reference
audit. The complete environment entry still uses its existing local backend
while completeness of encoded comparison is established.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-conversion-validation.json)
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-conversion-assumptions.txt)

### Definedness and replay for guarded singleton exposure

On typed relevant inputs, the encoded head loop with singleton elimination is
defined when its encoded comparisons of same-sort guard types are defined.
Every accepted singleton step preserves the retained head result while strictly
decreasing its counted work. The replay theorem preserves that result through
the entire encoded run, and the stopping theorem certifies that neither the
ordinary encoded step nor the singleton step can continue at the residual.
The counted reference execution is proof evidence.

All eight affected modules and 224 focused examples passed under normal universe
checking. The three-query assumption audit stayed within the reference globals.
The complete environment entry continues to use its existing local backend.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-definedness-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-definedness-assumptions.txt)

### Encoded checking of constant views

Recursive encoded comparison can use the stored type of a local variable to
identify a record carrier. It compares the corresponding projections in the
encoded request graph, including when the local variable is the right
operand. The certificate reconstructs dependent record eta from the original
metadata and annotated field telescope. Exact encoded type equality also
returns immediately in cumulativity.

The native pilot's `--encoded-views` mode checks each ordinary constant's cast
view with the encoded typing worker and uses the dedicated schema check for
tagged quotients. The Rocq theorem `check_encoded_view_sound` certifies the
returned view. The caller is responsible for validating casts in the original
syntax. This mode exercises per-constant checking against canonical prefixes.
The complete environment entry continues to use its existing local backend.

Eight modules and 226 examples compiled with ordinary universe checking. The
three-query audit used globals already present in the reference audit. Native
extraction and linking passed. Across the 63 small import and crafted inputs,
the pilot matched all 1,565 constant verdicts and the types and bodies of all
1,561 accepted results. Four comparisons declined on both sides. Eighteen
inputs stopped at parsing or import.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-encoded-view-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-encoded-view-assumptions.txt)

### Encoded checking over an environment prefix

The opt-in native mode `--encoded-environment` checks cast-free ordinary
constants with encoded inference and conversion against its own checked
prefix. Tagged quotient declarations use the quotient schema check.
Inductives and registered primitive declarations use their dedicated checks.
The worker declines ordinary constants with casts before constructing the
checked view. The existing complete entry remains available for original
Template input.

The positive soundness theorem `check_environment_encoded_sound` certifies
accepted environments and their checked views. The full environment fixture
run accepted 42 inputs with identical checked output and declined the same
three as the reference. Eighteen inputs stopped at parsing or import. Running
the existing complete entry on the same fixtures produced the same outcomes.
Eight modules and 227 examples passed under normal universe checking. The
assumption audit stayed within the reference globals.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-encoded-environment-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-encoded-environment-assumptions.txt)

### Completeness of encoded cumulativity from head and chain completeness

`sorted_head_complete_from_stopping` links the observed encoded head of a
sorted type to an annotated weak-head normal form. It assumes that the
encoded singleton guard is defined on same-sort types and that an encoded
stopping result agrees with the retained head execution. Counted execution
and exact readback supply the proof of that link.

`run_cumul_complete_from_heads_and_chains` then proves that the encoded
cumulative checker accepts an annotated `Raise` when encoded head exposure
supplies those typed normal forms and encoded conversion accepts type
chains. It uses a deep-normal certificate for the expected type to justify
recursion on a product codomain under the expected binder. Both results are
conditional. The remaining proof obligations are stopping agreement and
recursive comparison completeness, including the singleton guard.
The opt-in encoded environment and the complete entry keep their existing
behavior.

Eight modules and 227 examples passed under normal universe checking.
The two-query audit used globals already present in the reference audit.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-cumul-completeness-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-cumul-completeness-assumptions.txt)

### Guarded singleton exposure inside relevant cases

The encoded head loop can now contract a guarded singleton in a relevant
case's scrutinee. It keeps the enclosing predicate and branches, checks the
singleton guard in the encoded field context, and leaves the proof receiver
unevaluated. The loop then continues ordinary encoded head reduction, which
can select the enclosing case's branch.

The proof derives typed relevance for the demanded scrutinee, lifts the
encoded step through the original case, and replays the counted head
execution at strictly smaller cost. The typed replay theorem still assumes
defined encoded comparisons for the singleton guard.

Eight modules and 228 examples passed under normal universe checking. The
new regression checks that a guarded singleton under a Bool case exposes
the constructor and selects the corresponding branch. The extracted
encoded environment checker matched all 63 focused fixture outcomes,
including 42 accepted environments with identical checked output and three
shared kernel declines. The two-query assumption audit stayed within the
reference globals.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-receiver-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-receiver-assumptions.txt)

### Stopping agreement for encoded receiver frames

For the supported shapes, a stopped encoded term has the same head as any
successful counted reference execution. The proof follows demanded receivers
through applications, projections, and relevant cases. It covers selected
fixpoint and quotient arguments, and fixpoint and opaque constant applications
that demand no argument. Projection frames carry the constructor-zero
condition, and fixpoint frames require canonical constructor syntax for the
selected argument.

The proof uses the reference execution only as evidence. It leaves the general
typed stopping theorem open, including the comparison-dependent singleton
cases. Eight modules and all 228 focused examples passed with ordinary universe
checking. The assumption audit is contained in the reference audit.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-head-stopping-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-head-stopping-assumptions.txt)

### Guarded singleton exposure through projections

Encoded head reduction now reaches a guarded singleton beneath a projection.
The proof recovers a typed relevant receiver, carries its conversion through
the original projection and annotated lifts, and replays the retained result at
strictly smaller cost. The regression exposes a singleton whose branch returns
a parameterized record, then selects the field from that record. The singleton
guard compares the two encoded types and leaves the original proof unevaluated.

All eight modules and 229 focused examples passed under ordinary universe
checking. On 63 small native fixtures, both environment entries returned
identical output for 42 accepted inputs and agreed on the remaining outcomes.
The assumption audit stayed within the reference globals.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-projection-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-projection-assumptions.txt)

### Guarded singleton exposure in function position

Encoded head reduction can contract a guarded singleton in the function
position of a nonempty application. It carries the original arguments through
the step and restarts head reduction, so a branch that returns a lambda can
then consume those arguments. The annotated certificate and counted replay
cover the rebuilt spine. The original singleton proof remains unevaluated.

All eight modules and 230 focused Rocq examples passed. The two environment
entries agreed on all 63 small native fixture outcomes, with identical checked
output for 42 accepted inputs. The assumption audit stayed within the
reference globals.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-application-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-application-assumptions.txt)

### Guarded singleton exposure in fixpoint arguments

Encoded head reduction can contract a guarded singleton at the recursive
argument selected by a fixpoint's original metadata. It checks the binder's
relevance before inspecting that argument and preserves all other arguments.
The typed certificate lifts the child step through the original spine, and
counted replay proves strict progress. The focused regression exposes a
Boolean constructor this way, then unfolds the fixpoint and reduces its body.

All eight modules and 231 focused Rocq examples passed. The two environment
entries agreed on the 63 small native fixture outcomes and produced identical
checked output for 42 accepted inputs. The assumption audit stayed within the
reference globals.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-fix-argument-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-fix-argument-assumptions.txt)

### Stopping agreement for guarded singleton cases

For a typed case on an irrelevant inductive, the stopping proof now covers
both failed singleton planning and a planned guard that leaves the subject
unchanged. When the original guard request accepts, its typed origin gives
an annotated type chain. The proof uses completeness of the encoded
same-sort comparison on that chain to match the guard decision. The
singleton contraction and the stopping proof share this guard-verdict
certificate.

This theorem is conditional on encoded guard completeness. It uses counted
retained execution as proof evidence, with no change to the executable
checker. All eight modules and 231 focused Rocq examples passed.

[Validation](../tools/benchmarks/ln-checker-m0/kernel-singleton-stopping-validation.json) ·
[Assumptions](../tools/benchmarks/ln-checker-m0/kernel-singleton-stopping-assumptions.txt)

### Guarded singleton exposure in quotient arguments

The encoded head loop can expose a guarded singleton in the selected argument
of a registered quotient eliminator. It checks the original tag and binder
relevance, preserves the other arguments, and leaves the singleton's proof
receiver unevaluated. The reachability proof certifies the rebuilt annotated
spine. The replay proof preserves the retained result at strictly lower counted
work.

Eight modules compiled with normal universe checking and all 232 focused Rocq
examples passed. All 63 small native fixture outcomes matched, with identical
checked output for 42 accepted inputs. The assumption audit stayed within the
reference checker’s globals.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-singleton-quot-argument-validation.json)
and [assumption audit](../tools/benchmarks/ln-checker-m0/kernel-singleton-quot-argument-assumptions.txt).

### Stopping agreement beneath receiver frames

The stopping proof now propagates the absence of a singleton step through
ordinary application heads, selected fixpoint and quotient arguments,
projections, and relevant-case scrutinees. When a covered frame ends at a
typed irrelevant case, the proof uses the encoded guard’s acceptance of
related types to show that retained evaluation also stops at that case.
The counted reference execution appears only in the proof.

The theorem requires a covered receiver frame and completeness of the
singleton guard on chain-related types. Eight modules compiled with normal
universe checking, all 232 focused Rocq examples passed, and both audited
theorems used globals already present in the reference audit.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-nested-stopping-validation.json)
and [assumption audit](../tools/benchmarks/ln-checker-m0/kernel-nested-stopping-assumptions.txt).

### Typed head stopping and exposure

Annotated typing now supplies receiver-frame coverage for the stopping theorem.
The proof derives canonical constructor spines and constructor zero for a
projection of the matching family. It follows the original function or selected
argument through applications, fixpoints and quotients.

For all-transparent unfolding, the head-exposure theorem uses the counted
reference execution to identify the encoded stopping point with the erasure of
an annotated weak-head normal form. It covers both relevant values and sorted
types. It still requires defined encoded singleton guards and acceptance of
same-sort types related by an annotated chain.

Eight modules compiled with normal universe checking and all 232 focused Rocq
examples passed. All three audited theorems used globals from the reference audit.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-typed-stopping-validation.json)
and [assumption audit](../tools/benchmarks/ln-checker-m0/kernel-typed-stopping-assumptions.txt).

### Coupled comparison and head exposure

The encoded checker now uses one request graph for comparison and head
exposure. A comparison can request both heads, and a head request can
compare a singleton guard in the same graph. Singleton preparation keeps
the reconstruction suspended until the guard accepts. The finish step
preserves the original receiver frame and leaves the proof receiver
unevaluated.

The graph proof certifies comparison replies and exact typed residuals.
Encoded inference uses these operations for head exposure and cumulative
checking. Cumulativity reuses its existing proof with the coupled head and
conversion certificates. The regression observes a singleton guard
comparison and the ensuing head reduction through the coupled graph.

Eight modules compiled with normal universe checking and all 233 focused
Rocq examples passed. The encoded environment matched all 63 focused
native fixture outcomes, with identical checked output on 42 accepted
inputs. The extracted encoded modules contain no calls to the reference
converter. All four audited theorems use globals from the reference audit.
General conversion completeness and validation of original casts remain
open.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-coupled-validation.json)
and [assumption audit](../tools/benchmarks/ln-checker-m0/kernel-coupled-assumptions.txt).

### Typed head exposure and cumulativity for the coupled graph

The coupled exposure proof reuses the counted replay induction. It
preserves the retained weak-head result at no greater counted cost
and establishes that both ordinary head steps and guarded singleton
contraction stop at the encoded residual. Typed stopping agreement
then identifies that residual with an annotated weak-head normal form.
The retained execution appears in the proof.

The coupled cumulativity theorem applies the existing deep-normal
induction to the coupled callbacks. It accepts an annotated
`Raise` witness given defined singleton guard comparisons and
acceptance of annotated type chains by coupled conversion. General
conversion progress and acceptance of those chains remain obligations.

Eight modules compiled with normal universe checking, all 233 focused
Rocq examples passed, and the four assumption queries stayed within the
reference audit. This milestone changes proofs only.

[Validation receipt](../tools/benchmarks/ln-checker-m0/kernel-coupled-completeness-validation.json)
[Assumption audit](../tools/benchmarks/ln-checker-m0/kernel-coupled-completeness-assumptions.txt)

### Cached exposure and original cast checking

Encoded typing uses a cache for relevant head exposure. Each entry holds
the encoded subject, its local context, and its residual. Lookup compares
the exact subject and all local declarations, including binder names,
relevance, types, and definition bodies. A request shares its cache
across recursive calls under a fixed declaration environment and unfold
policy. The cache keeps the eight most recent insertions.

`run_cached_request_spec` and `run_cached_cumul_spec` prove agreement with
the uncached graph in both directions, including definedness. Irrelevant
exposure returns immediately. Singleton reconstruction still waits for
the guard and leaves the original proof receiver unevaluated.

The encoded constant worker validates the type and operand of each cast.
Dependent contexts and substitutions use the checked view, as do
recursive blocks passed to the configured guard. Success returns the
original declaration metadata with the checked type and body. Tagged
quotient declarations keep their separate schema check. The encoded worker
also validates casts in tagged types before returning the view. The staged
schema check can accept an incompatible cast when erasing it leaves the
expected schema.

Carrier-directed comparison reads dependent applications, indexed case
motives, and projections. It specializes carriers exposed through local
definitions, named aliases, head beta and let reductions, and nested cases
whose relevant receivers expose constructors. Deep-normal certificates justify
comparison of sort and product heads, including lifted
types, and descent through function eta, dependent record eta, and array
components. They also justify primitive head discrimination and comparison
of certified neutral and cofixpoint heads at positive carriers. Neutral replay
follows applications and projections recursively, including stuck indexed
cases and fixpoints in receiver and function positions. Dependent case components and
recursive signatures and bodies use smaller certificates. The proof also
covers dependent arguments of ordinary and movable inductive types
beneath lifts and rejects mismatches between an inductive type and a
different head. It covers constructor comparisons at nonrecord inductive
carriers. At positive carriers, replay compares matching cofixpoint spines,
and rejects incompatible opaque heads and mismatches in case, projection,
or recursion metadata. Carrier classification uses the certified stopping
judgment for neutrals, including stuck fixpoints and singleton eliminations. Exposure replay identifies the exact singleton guard
selected under the receiver frames and localizes the stopping proof to the
accepted guard in the retained trace. For a singleton at the root, the
advancing and blocked head certificates bound both guard operands. Encoded
replay uses that smaller comparison and reconstructs the reduct only when
the original field check and comparison accept.
`run_coupled_sorted_certificate_verdict_from_progress` identifies an
observed comparison with the exact normal-form verdict required by ranked
singleton replay, using progress for those two operands.
`run_coupled_ranked_sorted_certificate_verdict` obtains both operand exposures
and any required carrier exposures from smaller retained certificates.
For product heads, it compares smaller pairs of retained domain and codomain
certificates. After the domains agree, the codomain comparison runs under the
left binder. Ranked replay also covers projections, neutral spines, fixpoint
blocks, inductive argument walks, and primitive comparisons, including arrays
and mixed primitive heads when the carrier needs no further replay. Matching
cofixpoint heads use paired certificates for the signatures, bodies, and
spine arguments when bounded carrier replay is available or the carrier is
already exposed. Paired constructor replay compares ordinary arguments over a
shared telescope and uses the movable parameter walk before comparing aligned
fields of movable constructors. Ranked neutral value replay uses paired
certificates for projection receivers and application spines, and rejects rigid
head, metadata, and spine mismatches when the required carrier is available.
Contexts with identical erasures reuse the same encoded carrier observation.
Matching structural hints also allow a retained carrier query to be replayed
in a related context. When runtime lookup returns the carrier recorded in the
certificate, the proof can replay its retained head query even if lookup in
the source context would return a different hint. The same replay works when
ordinary reduction of the runtime hint and the retained carrier reaches the
same encoded head. This covers sorted neutral heads, opaque values, relevant
case scrutinees, functions, records, and movable arity entries.
When ordinary reduction of the inferred carrier produces a head with no
prepared singleton request, the proof reuses that head directly. Constructor
comparison can use either this observation or a retained carrier query.
Carrier inference replays singleton guards whose operands agree by erasure
or reach ordinary heads that decide the comparison without a further
request. The supported heads are identical encodings, pairs of sorts with a
defined universe comparison, mixed sort and product heads, pairs of
products with different binder relevances, and inductive heads paired with a
sort or product. Replay uses a rejected comparison
to prove stopping at that exact request. When replay still needs a guard, the
carrier obligation retains the exact prepared request, a typing witness for
both operands at a common sort, and the observed reduction prefix leading
to that request. The retained reference work also identifies a counted
comparison call for the same encoded context and operands, whose work is
strictly smaller than the retained head trace that reaches the request.
The bounded replay lemma uses agreement on comparisons below the initial
head work to replay that head trace. This
bound also applies to the guard calls used to prove that exposure stops.
With transparent unfolding, `coupled_certified_head_progress_iff_counted_guards`
characterizes certified head progress as agreement on the counted reference
comparisons of well-sorted guard operands. Both directions use the same
encoded checker. The reference work and verdict appear in the proof.
When a counted comparison bypasses the reference syntactic shortcut, its
two operand exposures have strictly smaller work counts. The locally
nameless proof replays both exposures from the induction hypothesis and
decides the covered rigid head pairs, including inductive heads whose
comparison ends at the family or universe check. Inductive arguments
can be accepted by equal erasure or by proof irrelevance before exposure.
When the left carrier is ready, the proof compares stopped projection chains
over variables or constants and rejects incompatible neutral heads or metadata.
It also follows matching projections to a supported receiver comparison,
including an application whose arguments can be decided directly.
For neutral applications, it rejects incompatible spine shapes and combines
supported head comparisons with arguments decided by equal erasure or proof
irrelevance.
Nested products are decided directly if every component pair has equal
erasures, consists of sorts, or can be compared recursively as products.
The codomain comparison uses the left binder after an accepted domain
comparison. Other products compare their domains
with strictly smaller work and continue to the codomains only after domain
acceptance. When the erased domains agree, the comparison replays the
strictly smaller codomain call in the left context. Changing only ambient
binder names preserves the reference comparison's result and exact work count.
The operands may have different sorts. The coupled comparison recognizes the
syntactic shortcut directly on locally nameless quotations. The proof
preserves the shortcut when opening eta bodies of stopped functions and
preserves negative ordinary guard verdicts using typed disjointness.
When both exposed heads are products, ordinary comparison tries the domain
and, after domain acceptance, the codomain in the left binder.
The remaining nonproduct head pairs retain
the exact counted neutral comparison and its strict work bound. For matching
projections the proof exposes the smaller receiver call. For applications it
recurses on the smaller neutral head comparison. When the head comparison
succeeds, the proof uses the two carrier inference calls and the smaller
argument comparison. When both carriers of a
type-valued argument expose to sorts, its comparison can reuse the guard
induction without increasing the work count. For neutral applications with supported heads, the proof compares arguments
with equal erasures, accepts proof-irrelevant arguments before exposure, and
replays smaller comparisons of type-valued arguments. A type-valued argument
may have an annotated domain that is connected to a sort by a typed chain.
The proof preserves typing and the relation to the annotated carrier after
each codomain substitution. It can reach an application below matching
projections, using a ready carrier at the outer comparison. The same
measured replay handles matching dependent cases with identical parameters
and indices when their scrutinees and branch bodies can be compared by
syntactic shortcuts or proof irrelevance. It also checks the syntactic shortcut
on motives directly, and uses the strictly smaller motive comparison when the
predicate contexts have the same encoded declaration relevance and optional
bodies. The diagonal replay also checks equality of the translated binder types. For matching cases at identical universe instances, the joint proof replays
the measured parameter and index comparisons over the shared typed telescope.
The resulting conversion walk aligns the scrutinee carriers for a strictly
smaller measured comparison. The motive and branch checks then use that walk.
In the joint type
and value proof, when the reference case comparison reaches the branches
and the branch contexts have the same encoded declaration relevance and
optional bodies, each branch body comparison replays at strictly smaller work in the left runtime
branch context. Carrier inference can replay singleton guards whose
individual comparisons fit within the enclosing comparison bound.
The split-context induction replays domain and codomain comparisons with
independent source binders in a common runtime context. It transports
ordinary head exposure across contexts with matching encoded declaration
relevance and bodies, and compares singleton guards in the corresponding
field extensions. It also replays supported neutral spines, matching
projections, and ready dependent motives across those source contexts.
For typed stuck heads, the proof replays accepted syntactic shortcuts through
matching projections and flattened applications. In the application case it
compares the smaller heads and sequences the shortcut comparisons of paired
arguments.

Supported neutral application arguments can use the syntactic shortcut or
proof irrelevance. A native literal mismatch between relevant arguments rejects
after the shortcut fails. When replaying counted argument comparisons through a
shortcut, the proof checks that the two binder sorts agree in relevance.
The measured neutral classifier also reuses structural observations for
ready heads under matching projections.
An observed rejection of neutral application heads decides the application
before any argument comparison is needed.
After both operands are exposed, the coupled checker also tries the verified
syntactic shortcut on their heads before inferring an eta carrier or dispatching
a neutral comparison. The measured replay proof preserves the exact verdict.
In the joint induction, saturated inductive heads use the measured comparison
of their bare heads and the smaller comparisons of their telescope arguments.
This covers ordinary inductives and inductives with identical universe
instances. An accepted argument extends the typed substitution used to compare
the remaining arguments.
The split-context theorem requires progress for paired inductive heads with
unresolved argument comparisons, and for paired neutral heads when bounded
carrier replay waits or the measured neutral comparison is outside the proved
cases. The domain, codomain, and accepted shortcut cases are proved within
the induction.
The joint type and value induction proves type comparison first at each
measured work count. A comparison of values whose carriers expose to sorts
can reuse type comparison at that count, since replacing those carriers
with dummy sorts does not increase work. Neutral application spines can
then replay general value comparisons at strictly smaller counts after
their heads agree. If a smaller head comparison rejects in both the
reference and locally nameless graphs, application replay stops there.
The accepted argument supplies the typed conversion
needed to continue under each side's substituted codomain. For nonproduct
carriers, the proof replays supported neutral heads when the carrier is
positive and bounded carrier inference succeeds. It also handles primitive
head mismatches, retaining a carrier wait on the left when one is needed.
Measured comparison also replays rejection when one primitive head is a
scalar and the other is an array.
Measured array comparison replays the element type, default and corresponding
elements at smaller work counts. At positive carriers, typed nonprimitive
heads classify as nonrecord constructors or neutral and cofixpoint spines.
Mixed constructor and opaque heads use the constructor mismatch check.
Opaque head and spine mismatches can reject directly before measured neutral
replay.
Matching nonrecord constructors replay the measured bare-head and argument
comparisons over declared constructor telescopes. For movable instances, the
comparison replays parameters before aligning and comparing the constructor
fields. Typed heads with different constructor families or indices replay the
corresponding rejection.
The movable inductive walk replays sort, arity, and ordinary arguments at
smaller counts and transports the dependent telescope after each accepted
comparison. Arity replay compares the eta bodies under related binder
contexts and can report a carrier wait.
Case heads with matching metadata and incompatible universe instances use the
runtime instance check. With equivalent instances, measured replay compares
parameters and indices over independently instantiated telescopes and
reproduces rejection during parameter, index, or scrutinee comparison.
When the predicate head contexts agree, motive replay uses strictly smaller
measured work. A rejected motive ends the comparison. After an accepted
motive, each visited branch requires compatible head contexts. Branch replay
stops on the first rejection, so it needs no context evidence for later branches.
Matching fixpoint and cofixpoint blocks replay their measured signature and
body comparisons. Each body is checked in its own recursive context before
the comparison is transported to the shared context.
For eta records, convertible parameters and equivalent universe instances
align the independently instantiated constructor telescopes. The measured
parameter comparisons extend the dependent substitutions, and the remaining
comparisons replay the projected fields. Nonproduct cofixpoint values use the
same measured replay as cofixpoint heads. The proof can reuse the measured
exposure of an assigned carrier when an intermediate application or
projection request, or the final inferred carrier, reaches the same ordinary
head. Movable arity replay also retains the measured exposure of its assigned
carrier for this check.
Carrier exposure checks the comparison bound separately for each singleton
guard it reaches. Ordinary reduction steps and guards with ordinary verdicts
do not consume that bound. A blocked request retains its typed operands and
the reference guard work that exceeds the strict comparison bound.
Measured carrier shape determines whether value comparison takes the
product eta path or the nonproduct path.
Primitive mismatch replay also reuses measured carrier exposure when the
inferred carrier needs it. The remaining carrier waits identify the exact
typed singleton request, its measured guard cost, and the path through
inference or final exposure. The nested-singleton regression measures 11
reference work units for comparing two local variables and 41 for a guard
in the inferred carrier. Singleton guards use a sorted comparison request.
When their exposed heads require neutral comparison, this request compares
them directly, bypassing carrier inference. The nested-singleton regression
checks that the sorted request returns the same rejection. The cached kernel
and the native natural-number shortcut runner handle sorted requests through
their verified execution graphs. The measured proof of singleton-guard
replay also compares supported neutral heads directly. Its residual for
sorted neutral heads therefore only needs progress for unclassified work.
When a value comparison needs carrier inference, a guard reached there can
still exceed the enclosing work bound. For a local variable, its declaration
type's retained normalization certificate keeps its size when weakened from
the declaration prefix to the runtime context. Its exposure task is therefore
strictly smaller than the retained runtime context certificate. A stopped
relevant variable under singleton proof fields refers to an outer declaration.
Its weakened exposure task and the original declaration prefix together fit
below the original context rank. A blocked singleton request records the
field extension and its proof assumptions alongside the typed guard work.
The ranked replay lemma observes a local carrier from smaller guard
comparisons. The joint theorem still assumes progress for the remaining
neutral and value comparisons.
Retained reference traces carry the guard certificates used to identify the
reference verdict. Replay asks for a sorted LN comparison only when LN
prepares the singleton request. This gives recursive guard replay the
proof-field context and the rank of the two operands.
Context insertion transports structural comparison, including cases,
recursive blocks, and sorted product comparisons. Generic comparison also
transports carrier inference and eta selection. Constructor and projection
carrier computations check that the supplied spine can scope the returned
type. The typing proofs establish those checks for well-formed requests.
Coupled graph replay combines these facts with ordinary reduction and
singleton request transport. The local carrier proof now replays guards in
the original declaration prefix and transports the resulting exposure into
the extended runtime context. A combined budget counts the retained domains
in the runtime context together with the two current derivations. Adding a
product binder charges its retained domain to that budget and still leaves
both codomain comparisons strictly smaller. Recursive contexts retain each
signature in its original context and record the intervening fields needed to
lift it. The paired fixpoint proof charges those signatures to the context
rank and compares the bodies under the extended binders at a smaller budget.
Singleton proof fields leave the
context rank unchanged. Prepared singleton guards use their retained source
certificates to request a smaller sorted comparison in the runtime context.
The joint induction uses the same budget for direct sorted comparisons,
generic type comparisons, and value comparisons. Sorted singleton guards
use the direct mode. Recursive signatures and array element types use the
generic mode. At `SProp`, value comparison uses proof irrelevance before
head exposure. A direct sorted neutral comparison can use the neutral result
immediately. Generic comparison also accounts for its carrier request,
including replay from the declaration prefix for stopped local variables.
For a sorted head that is a universe lift of a stopped variable, replay
uses the variable's declaration prefix and raises the carrier witness to
the requested sort.

For sorted values, retained carrier certificates let the proof lower both
carriers to sorts without increasing their sizes. Complex sorted comparisons
reuse the paired neutral proof after observing the retained heads.
Sorted values, case scrutinees, and opaque values can replay fallback carrier
inference in the target context using smaller retained head queries. This
covers applications, projections, and cofixpoint spines. If the spine
starts at a local variable, this replay requires its erased declaration
type to agree in the source and target contexts.
Cofixpoint and rigid opaque comparisons can replay carrier inference when
the erased contexts or carrier hints agree. They can also reuse a common
ordinary carrier head or replay a hint that names the assigned carrier
exactly. Opaque mismatches use the same carrier observations. Function
comparisons reuse retained eta bodies for lambda heads and available product
carriers. When the selected binder agrees in erasure with either retained
domain, that domain pays for extending the runtime context and the paired
eta-body comparison decreases the combined budget. Record comparisons
align convertible carriers in the same record family, including carriers
exposed through a universe lift. When the left operand is a stopped local,
the proof replays its carrier from its declaration prefix. Field comparisons
use smaller retained value certificates.
Dependent case replay uses smaller paired certificates for parameters, indices,
and neutral scrutinees. It rejects natively disjoint branch bodies directly.
It accepts motives and branch bodies that reach the same erased head after
ordinary reduction and replay of the supported singleton guards. Sorted
motives also use the verified sort and mixed-head verdicts when those heads
suffice to determine the comparison. When predicate or branch contexts have
matching stored local bodies, the retained left context certificate pays for
extending the runtime context. The paired motive or branch-body comparison
then decreases the combined budget. If the right branch directly references
a relevant definition in the selected left telescope, the left field
certificate also pays for unfolding that definition and comparing the
resulting value. The motive comparison uses the same bound when the right
return directly references a relevant definition in the selected predicate
telescope whose declared type normalizes to a sort and whose value has a
rankable normal form. Movable inductives and nonrecord constructors with ready
carriers use both retained telescope walks.
Constructor parameters with pairwise equal erasures take the equality
shortcut. Rankable sort entries use smaller type certificates.
Complex sort entries at equal sorts use smaller value certificates. At
distinct sorts, the proof compares smaller neutral certificates and supplies
carrier evidence when generic comparison requests it. For arity entries,
the proof follows the comparator's choice of binder from a lambda head or
an inferred product. When the selected domain has the same erasure as the
retained domain on either side, that certificate pays for extending the runtime
context. Eta bodies at equal sorts use smaller value certificates. At
distinct sorts, rankable eta bodies use smaller type certificates, and
complex eta bodies use smaller neutral certificates with case and carrier
evidence. General ranked comparison still needs carrier replay
where the retained hints do not suffice, case replay across different
stored bodies, and comparison of the remaining arity entries and value
heads.
Convertible contexts can bind the same variable to different weak-head
products. The conversion tests construct such a pair by inserting a let in
one product domain. Both exposure engines stop at the product, so replay
across different stored bodies must establish the target exposure and relate
its endpoint to the source endpoint.
The coupled comparison skips eta carrier lookup when either weak head is an
inductive type, since a typed inductive head has a sort as its type. When declaration metadata
rules out all singleton guards,
`coupled_certified_head_progress_without_singletons` derives certified head
progress under transparent unfolding. Given head progress at certified
endpoints, `run_cached_cumul_progress_from_certificates`
gives a defined Boolean verdict that accepts exactly the annotated
`Raise` relation. Under the same premises, `run_cached_complete_from_certificates`
gives a defined verdict for conversion at a common annotated type. The
guard-based completeness theorem supplies the head premise from singleton
guard definedness and acceptance.
`check_environment_encoded_output_agreement` proves that the encoded and
staged workers return identical checked environments whenever both accept.
`check_environment_encoded_accepts_from_constants` lifts acceptance of
ordinary constant workers in the supplied declaration list to acceptance
of the same checked environment.
With certified head progress, `infer_at_complete` proves
acceptance for declaratively typed PCUIC terms read into locally nameless
syntax, including dependent cases and recursive blocks. The inferred type
is sorted and raises to the declarative type. `infer_original_complete`
reaches the same worker on translated terms preserved by the cast view.
`check_encoded_view_complete` checks translated ordinary constants through
that inference theorem and handles tagged quotient constants through the
shared schema check. For input containing explicit casts, acceptance still
requires checking each original cast target. The incompatible quotient cast
shows why staged acceptance alone cannot establish that property. When erased product domains differ, the codomain comparison in the left binder can also replay singleton guards within the enclosing work bound.

### Complete environment entry

`check_environment_complete` runs the encoded worker over the checked
prefix. Ordinary constant typing uses cached sorted LN cumulativity.
Parameter and index telescopes use the cached LN declaration checker.
Constructor and projection checking uses the resulting staged signatures.
`check_environment_complete_correct` certifies well-formedness, translated
output, and well-formed retroknowledge for accepted environments.
`check_environment_with_ln_arities` names the same checker.
`check_environment_encoded` takes an explicit inductive worker.
The sealed and incremental LN checkers also use the cached LN declaration
checker for arity telescopes. They pass the resulting pending signatures
to the staged constructor and projection checker with the configured
nested positivity check.

The complete environment checker uses cached LN head exposure and compares
product domains and codomains with sorted LN requests. At a neutral leaf it
closes both exposed operands in the current local context and invokes the
reference type comparator. This lets the reference checker compare dependent
indices at their own types, including beneath a product binder.

`TemplateLNReferenceLeaves.sorted_total` proves that comparing two well-sorted
types returns a Boolean and that acceptance is equivalent to their `Chain`.
The corresponding head and cumulativity theorems supply encoded constant
typing and LN inductive arity checking. `check_environment_complete_accepts`
therefore proves acceptance for general `SProp` from the inductive and guard
resources, well-formedness, ordinary positivity, uniformity certificates,
translation and well-formed retroknowledge. Custom unfolding policies on the
standalone LN typing API continue to select the original cached conversion.

When structural lookup misses an application or projection carrier, the
coupled checker uses encoded head exposure. It evaluates singleton guards
before instantiating the product's codomain or computing the field type
from the exposed inductive. A successful carrier retains a sorted typing
and a raise to the subject's assigned type. The staged entry has its own
definedness and soundness theorem, `check_environment_staged_complete_correct`.

The normal-universe build passed the encoded entry routing regression and
the fixpoint carrier regressions, including a projected field that needs
further reduction, projections whose constructors are behind nested aliases,
a case on a compact natural, cases behind global and local carrier aliases,
a projection from a cofixpoint, a recursive call on a natural-number
predecessor, and guarded singleton eliminations in application and projection
carriers. The three LN test modules contain 288 examples.
The extracted complete entry matched all 63 tracked native fixture outcomes
against the reference and returned identical checked output on the 42
accepted inputs. This run used the tracked small fixtures only.

On `fully-annotated-syntax`, the encoded checker also handles annotated
string literals. Typing checks the canonical expansion, the universe
instance, and the registered inductives, then checks the expansion against
the declared String type. Head exposure follows the expansion, with a
strict decrease in retained reference work. The declaration soundness
proofs preserve source opacity metadata.
