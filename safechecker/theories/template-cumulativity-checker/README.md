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
