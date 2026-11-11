# One-context, almost-untyped conversion

The public `untyped_conversion` runs `UntypedRecursive`. Ordinary comparisons
under binders, eta rules, record fields, branches and recursive definitions
re-enter that execution policy. It selects a `template_split_backend` for local
operations. The source contract has proved instances for both completed
environments and staged environments with pending inductive arities.

Before each retained comparison step, the full `template_relevance` reader must
return `Some Relevant` for both operands to enable the lazy head loop. Irrelevant
or unknown operands use the retained path, including its proof-irrelevance rules.
The loop repeatedly performs delta-free head exposure: beta, zeta, casts, local
definitions, relevant iota and guarded singleton elimination, projection, fixpoint
reduction and the retained cofixpoint projection rule. Constants remain opaque;
registered quotient operations keep their metadata/relevance checks and
transparent function constants block before quotient dispatch.

Matching constant heads compare their original argument spines before delta.
The arguments-only probe disables its root whole-comparison fallback and uses
`untyped_frontend_conversion` as an independent certified child-argument oracle.
That service retains its own reference computations. It is not a recursive call
back into the paired loop.

A successful syntactic shortcut or argument probe can accept. False or unknown
probes allow strict focused unfolding: higher stored height first, both available
sides at equal heights, or the available side if the preferred one is opaque.
This also unfolds shared constants after failed argument comparison and a lone
reducible focused side. Each unfolding re-enters delta-free exposure and retries
arguments. Only `Some true` bypasses `Untyped.step`; all other loop results replay
the retained step, so a function that discards unequal arguments can still compare
equal through unfolding.

Finite retained head graphs supply an expanded execution-work measure. Opaque
exposure leaves no larger replay budget, and strict focused delta decreases the
pair's total work. Definition heights choose a side; they are not fuel or trusted
termination bounds. Soundness, totality, common-type conversion, sorted type-code
comparison by `Chain`, and reference-verdict agreement use the existing source,
normalization and injectivity assumptions.

Principal modules:

- [UntypedConversion.v](UntypedConversion.v): public entry, recursive policy,
  relevance gate and retained request language.
- [UntypedSource.v](UntypedSource.v): selected-backend capabilities and completed
  and staged source instances.
- [UntypedRecursiveSoundness.v](UntypedRecursiveSoundness.v): public checker
  soundness through the actual head-loop graph.
- [UntypedRecursiveCompleteness.v](UntypedRecursiveCompleteness.v): public
  `untyped_complete`, type-code completeness and reference-verdict agreement.
- [UntypedRecursiveTests.v](UntypedRecursiveTests.v) and
  [UntypedConversionTests.v](UntypedConversionTests.v): recursive public-entry
  regressions, including real aliases under binders, branches and fix bodies.
- [UntypedLazyDeltaSoundness.v](UntypedLazyDeltaSoundness.v),
  [UntypedLazyDeltaCompleteness.v](UntypedLazyDeltaCompleteness.v) and
  [UntypedLazyDeltaTests.v](UntypedLazyDeltaTests.v): the independent argument
  service's soundness, readiness, completeness and regressions.

`untyped_reference_conversion` and its original operational graphs remain
reference/proof APIs. Their contracts include `untyped_reference_checker_sound`
in [UntypedLocalSoundness.v](UntypedLocalSoundness.v) and
`untyped_reference_complete` in
[UntypedGlobalCompleteness.v](UntypedGlobalCompleteness.v). The
[Template conversion guide](../template-cumulativity-checker/README.md) covers
opaque exposure, strict focus, cumulative elaboration and the public split facade.

The logical namespace remains `MetaRocq.UntypedSafeChecker`. See the
[checker layout](../README.md#checker-directories). Build this group and its
module dependencies with `make -C safechecker almost-untyped-template-checker`
after building the common dependencies.
