# Two-context Template conversion and cumulative elaboration

Implementation, associated proofs and regression fixtures are kept together here.
See the [checker layout](../README.md#checker-directories) for dependencies and
build instructions. Logical module names remain `MetaRocq.SafeChecker.*`.

Entry points and principal proofs:

- [TemplateConversionTwoContexts.v](TemplateConversionTwoContexts.v)
- [TemplateConversionSplitTotality.v](TemplateConversionSplitTotality.v)
- [TemplateConversionCumul.v](TemplateConversionCumul.v)
- [TemplateConversionCumulSound.v](TemplateConversionCumulSound.v)

The direct Template typechecker uses a positive lazy-delta phase before its
inferred comparison backend, in both completed and staged environments.
Matching constant heads are compared through their argument spines before their
bodies are unfolded. A negative or unknown probe resumes the original backend.
The low-level two-context runner remains the reference worker.

[TemplateConversionLazyDelta.v](TemplateConversionLazyDelta.v) implements the
structural phase; [TemplateConversionLazyDeltaCorrectness.v](TemplateConversionLazyDeltaCorrectness.v)
proves generic soundness and positive refinement.
[TemplateConversionLazyDeltaSoundness.v](TemplateConversionLazyDeltaSoundness.v)
and [TemplateConversionLazyDeltaCompleteness.v](TemplateConversionLazyDeltaCompleteness.v)
prove the typed argument-spine contracts, including dependent arguments.
[TemplateConversionLazyDeltaInferred.v](TemplateConversionLazyDeltaInferred.v)
preserves both common-type conversion and comparison of type codes by `Chain`.
These reuse the existing normalization and injectivity assumptions. Termination
of speculative calls follows the original argument syntax, including arguments
that disappear from the function's normal form.

This phase probes the original application spines. Heads exposed only after a
reference reduction continue through the reference algorithm. The certified
PCUIC view comparator retains its existing guarded-neutral application path.

Run `python3 tools/benchmark-lazy-delta.py --workdir /tmp/lazy-delta-bench` from
the repository root after building the checker. It compares extracted lazy and
reference execution on synthetic large function bodies and failed probes.

A recorded [synthetic sample](../../../tools/benchmarks/lazy-delta.json) through
the almost-untyped entry point with 500 nested lets took about 22.3 ms per
reference comparison and 18.9 μs with argument-first comparison; its fallback
case remained around 22 ms. With a trivial body, failed speculation cost about
25 μs versus 10 μs for the reference worker. These extracted bytecode CPU samples
show both the benefit of avoiding unfolding and the overhead of an unsuccessful
probe; they are not an overall checker speedup. The benchmark records source
hashes and smaller cases.

Raw split-request graphs remain the reference interface for uniformity workers;
[TemplateDirectConversionModel.v](../template-typechecker/TemplateDirectConversionModel.v)
retains their explicit reference-comparison contract alongside the optimized one.

Definition heights guide delta unfolding when the visible head constants differ.
`TemplateConversionDeltaHeights.v` unfolds the larger-height head first, both
heads at equal heights, and only the transparent head when the other is opaque.
Leading beta applications expose the resulting head before another scheduling
step. Shared heads return to argument-first comparison, including original
argument subterms. A prefix continues only while the sum of head hints decreases;
arbitrary or outdated hints therefore cannot introduce nontermination. The
ordinary comparator handles the remaining work and failed or unknown probes.

`TemplateConversionDeltaHeightSoundness.v` proves each delta/beta prefix preserves
typing and conversion; `TemplateConversionDeltaHeightCorrectness.v` preserves
soundness, completeness and definedness under the existing assumptions. Constants
carry `cst_height` in both syntaxes. Quotation and Lean import compute the hints;
the optional JSON `height` field defaults to zero for older files. Lean readback
forgets this scheduling metadata. Routing certificates are in
`TemplateConversionDeltaHeightsTests.v`, with native quotation tests in
`template/translation/DefinitionHeightsTests.v`.

Benchmark different-head scheduling against argument-first comparison with:

```sh
opam exec --switch=rocq-dev -- python3 tools/benchmark-lazy-delta.py \
  --height-scheduling --workdir /tmp/rocq4all-height-bench --repeat 200
```

Recorded different-head samples are in `tools/benchmarks/delta-heights.json`.
With 500 lets in the shared definition body, argument-first comparison took
21.7 ms and height-guided comparison 30.3 µs. A failed argument probe with a
trivial body cost 37.9 µs versus 14.5 µs. These are synthetic CPU samples,
excluding environment construction and overlapping compilation.
