# One-context, almost-untyped conversion

The public `untyped_conversion` first probes matching constant applications by
comparing their arguments, recursively through the original argument syntax.
Only a successful probe accepts; false or unknown answers resume the original
comparison of the complete applications. Constants that discard arguments thus
remain comparable even when their arguments differ.

- [UntypedConversion.v](UntypedConversion.v): public lazy-delta entry point.
- [UntypedLazyDeltaSoundness.v](UntypedLazyDeltaSoundness.v): `untyped_checker_sound`.
- [UntypedLazyDeltaCompleteness.v](UntypedLazyDeltaCompleteness.v): `untyped_complete`.
- [UntypedLazyDeltaTests.v](UntypedLazyDeltaTests.v): argument-first, dependent,
  opaque-head, universe-instance and fallback regressions.
- `untyped_reference_conversion` in [UntypedConversion.v](UntypedConversion.v):
  reference worker and request language, retained for fallback and the original graph proofs.
  Its completed contracts are `untyped_reference_checker_sound` in
  [UntypedLocalSoundness.v](UntypedLocalSoundness.v) and
  `untyped_reference_complete` in
  [UntypedGlobalCompleteness.v](UntypedGlobalCompleteness.v).

The logical namespace remains `MetaRocq.UntypedSafeChecker`. See the
[checker layout](../README.md#checker-directories). Build it and its module
dependencies with `make -C safechecker almost-untyped-template-checker` after
building the common dependencies.
