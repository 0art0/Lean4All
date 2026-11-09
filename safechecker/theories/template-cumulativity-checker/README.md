# Template conversion and cumulative elaboration

Implementation, proofs and regression fixtures are kept together here. See the
[checker layout](../README.md#checker-directories) for dependencies and build
instructions. Logical module names remain `MetaRocq.SafeChecker.*`.

Production comparison uses the recursive almost-untyped engine through
[TemplateDirectConversionModel.v](../template-typechecker/TemplateDirectConversionModel.v).
Completed environments and staged environments with pending inductive arities use
the same execution policy with their selected backend and proved source contract.
Ordinary recursive comparisons under binders, eta expansion, record fields, case
branches and recursive bodies re-enter that policy.

## Lazy head execution

[TemplateConversionLazyHead.v](TemplateConversionLazyHead.v) implements the
positive-only paired loop. The full syntactic relevance reader must return
`Some Relevant` on both source operands before the loop is enabled. Other inputs
retain the existing comparison path and proof-irrelevance behavior.

[TemplateConversionDeltaFree.v](TemplateConversionDeltaFree.v) repeatedly exposes
heads while withholding constant bodies. It performs beta, zeta, casts, local
variable-definition lookup, relevant iota and guarded singleton elimination,
constructor projection, fixpoint reduction and the retained cofixpoint projection
rule. Registered quotient operations retain their relevance and declaration
checks. A transparent constant function blocks before quotient dispatch, matching
the retained evaluator's delta priority.

After each exposure, syntactic equality or a successful same-constant
arguments-only probe accepts. The probe inspects original argument spines,
including dependent arguments. Its root whole-comparison fallback is disabled;
child arguments use the certified structural comparator in
[TemplateConversionStructuralArguments.v](TemplateConversionStructuralArguments.v).
It recursively compares matching lambda bodies and shared constant argument
spines through arbitrary original-syntax nesting. Other shapes and unsuccessful
probes fall back to an independent recursive base engine, whose oracle is the
retained frontend. Reductions within that fallback can still reach the frontend;
they do not restart unrestricted structural speculation. The structural proof
does not require an original argument to occur in the application's retained
normalization certificate.

On a false or unknown probe,
[TemplateConversionDeltaFocusStrict.v](TemplateConversionDeltaFocusStrict.v)
selects constants only through operationally demanded contexts: functions,
projections, relevant case subjects, relevant selected fix arguments, and matched
arguments of registered opaque relevant quotient eliminators.
[TemplateConversionDeltaFocusStrictNext.v](TemplateConversionDeltaFocusStrictNext.v)
unfolds the greater stored focused height first and both available sides at equal
heights. It uses the opposite side when the preferred side is opaque, permits
shared-head delta after failed arguments, and permits one-sided unfolding. The
raw unfolding returns to opaque exposure, then argument comparison, at every
iteration. Only `Some true` bypasses the retained comparison step; false or unknown
loop results replay that step.

Heights are untrusted scheduling hints, not fuel. Termination uses expanded work
in finite retained execution trees: opaque exposure produces retained replay with
no more work; strict focused unfolding decreases the pair's summed work. This
allows an elimination to reveal an unrelated taller head. Quotient-body metadata
compatibility is derived from well-formedness and constant translation. No stronger
normalization assumption or bounded evaluator is introduced.

The main proof layers are:

- `TemplateConversionDeltaFreeCorrectness.v`: typed source preservation and
  successful exposure for the selected backend.
- `TemplateConversionHeadStableComplete.v`: retained endpoints have bounded
  whole/atomic self-execution; canonical application flattening preserves the
  result without increasing work.
- `TemplateConversionDeltaFreePrefixWorkComplete.v`: opaque exposure leaves a
  retained replay to the original endpoint with nonincreasing work.
- `TemplateConversionDeltaFreeBlockedFocus.v`: precise blocked outputs permit
  strict focused unfolding.
- `TemplateConversionDeltaFocusStrictProgress.v`: unfolding and pair scheduling
  strictly decrease retained work.
- `TemplateConversionLazyHeadArguments.v`, `TemplateConversionLazyHeadDomain.v`,
  `TemplateConversionLazyHeadSoundness.v` and
  `TemplateConversionLazyHeadTotality.v`: argument readiness, source-domain
  preservation, actual-loop soundness and totality.

`TemplateConversionLazyDelta*` proves the structural argument service, including
dependent spines. `TemplateConversionDeltaHeight*` retains its independently
certified hint-guided frontend. The public loop's termination proof uses retained
execution work rather than the older frontend's hint-prefix measure.

## Public contracts and retained reference APIs

[TemplateConversionRun.v](TemplateConversionRun.v) provides
`template_recursive_split_run` and `isconv_template_split`. The source-origin
value contract is verdict equivalence with `convSpec0`; sorted type codes and raw
type origins use `Chain`. The left-sort decision adapter separately checks sort
agreement before recovering conversion at that sort. Runtime right-context and
assigned-type fields retain provenance; source contracts justify retyping in the
common left context.

The exact workers in `TemplateConversionTwoContexts.v`, `TemplateConversionSplit*`
and `TemplateStaged.v` remain proof/reference APIs. Internal metadata requests,
neutral-only comparisons, singleton guards and certified oracle fallbacks retain
those graphs. Optimized runtime verdict contracts do not identify their graphs
with the old graphs. `TemplateConversionExecution.v` supplies their local-operation
bridge. The typed PCUIC view/certificate engine is separate support and keeps its
guarded-neutral application path; these runtime changes target Template engines.

## Cumulativity and uniformity

Production `direct_backend_cumul` probes production conversion before head
exposure at every recursive cumulative request. Acceptance returns `cumul_conv`;
false or unknown results run the retained sort/product elaboration step. Its
selected-backend soundness, completeness and totality contracts cover both
completed and staged environments. `TemplateConversionCumul.v` retains the
reference worker and defines the production policy;
`TemplateConversionCumulSound.v` and `TemplateConversionSplitInferred.v` prove the
policy contracts. Accepted plans retain the existing elaboration/export behavior:
sort lifting is recorded in PCUIC witnesses, and crossed products can require eta
expansion.

`TemplateUniformityPrimitives.v` pairs a selected raw source reader with the
production parameter comparator. Generic nested/declaration uniformity workers,
completed and staged readers, and cached container readers use this capability.
Raw source classification remains unchanged, while parameter comparison enters
the production recursive comparator.

## Validation and measurements

Build the checker with `make safechecker`; the local DeltaFree, Focus, StrictNext,
LazyHead, public-conversion and production cumulative/uniformity fixtures exercise
routing and fallback. A successful targeted proof build is not a claim that the
whole repository has been rebuilt.

Run `python3 tools/benchmark-lazy-delta.py --workdir /tmp/lazy-delta-bench` after
building. `--template-typechecking --under-binder` measures inference comparisons
under a lambda; `--height-scheduling` selects different-head fixtures.
`--lambda-argument` puts that lambda inside an argument of an ignoring constant
and measures the independent oracle route. Results
record source hashes. The existing JSON files in `tools/benchmarks` describe their
recorded earlier runtimes, including failed-probe overhead; they are synthetic
comparison samples rather than whole-checker speedups.

The final paired-loop samples in `tools/benchmarks/recursive-lazy-delta.json`
include both completed and pending-staged Template comparison under a lambda.
At depth 500, positive comparisons took about 21 ms in the reference engine
and 56–60 microseconds in the recursive engine. Ignored-argument fallback
remained about 21 ms; trivial comparisons have additional probe overhead.
These are synthetic process-CPU measurements with environment construction
excluded, collected alongside compilation, rather than whole-checker timings.

The argument-oracle follow-up in `tools/benchmarks/argument-oracle.json` measures
`h (fun x => f value)` against `h (fun x => f alias)`. On the identical depth-500
fixture, the previous public checker took 22.47 ms and the additional recursive
oracle layer took 73.75 microseconds. Completed and pending-staged Template
samples took about 80 and 84 microseconds. Trivial cases incur additional
overhead; the case requiring inner delta unfolding still takes about 21 ms.
Reproduce this historical route with `--lambda-argument`. The additional layer
did not eliminate every deeper frontend fallback.

`tools/benchmarks/structural-arguments.json` compares the previous recursive
policy with the structural oracle in the same executable. Four nested
lambda/application boundaries at body-work depth 500 took 20.67 ms versus
89.54 microseconds for a successful comparison (about 231 times faster).
Completed and staged entries took about 89 and 94 microseconds; required
unfolding remained about 20–21 ms. These are synthetic process-CPU samples
overlapping proof compilation, not whole-checker timings. Every wrapper in
the four-boundary fixture carries the requested body work. Reproduce with
`--lambda-argument --argument-nesting 4 --reference-policy previous-recursive`.
