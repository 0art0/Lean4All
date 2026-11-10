# One-context, almost-untyped conversion

The implementation, soundness/completeness proofs and regression tests live
together here. The logical namespace remains `MetaRocq.UntypedSafeChecker`.

- [UntypedConversion.v](UntypedConversion.v): executable comparison.
- [UntypedConversionSoundness.v](UntypedConversionSoundness.v): soundness.
- [UntypedGlobalCompleteness.v](UntypedGlobalCompleteness.v): common-type completeness.
- [UntypedConversionTests.v](UntypedConversionTests.v): regression fixtures.

This checker reuses two-context Template comparison and shared typing/positivity
results. See the [checker layout](../README.md#checker-directories) for the
dependency structure. Build it and its module dependencies with
`make -C safechecker almost-untyped-template-checker` after building the common dependencies.
