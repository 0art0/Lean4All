# Template term and declaration checking

Implementation, associated proofs and regression fixtures are kept together here.
See the [checker layout](../README.md#checker-directories) for dependencies and
build instructions. Logical module names remain `MetaRocq.SafeChecker.*`.

The supplied-normalizer comparison interface and its correctness proofs also
live here; comparison modules in other directories reuse this interface.

Entry points and principal proofs:

- [PCUICSafeConversion.v](PCUICSafeConversion.v)
- [TemplateDirectCheck.v](TemplateDirectCheck.v)
- [TemplateDirectCheckCompleteness.v](TemplateDirectCheckCompleteness.v)
- [TemplateStaged.v](TemplateStaged.v)
- [TemplateDirectInductiveCorrectness.v](TemplateDirectInductiveCorrectness.v)
- [GuardChecker/PCUICStructuralGuardCorrect.v](GuardChecker/PCUICStructuralGuardCorrect.v)
- [GuardChecker/TemplateLeanGuard.v](GuardChecker/TemplateLeanGuard.v) selects
  the structural and nested guard for Lean recursors in both executables.
- [GuardChecker/PCUICUncheckedGuard.v](GuardChecker/PCUICUncheckedGuard.v)
  supplies the PCUIC guard used in tests and in the Rocq self-check specification.
