# Term and declaration checking

Implementation, associated proofs and regression fixtures are kept together here.
See the [checker layout](../README.md#checker-directories) for dependencies and
build instructions. Logical module names remain `MetaRocq.SafeChecker.*`.

Entry points and principal proofs:

- [TemplateDirectCheck.v](TemplateDirectCheck.v)
- [TemplateDirectCheckCompleteness.v](TemplateDirectCheckCompleteness.v)
- [TemplateStaged.v](TemplateStaged.v)
- [TemplateDirectInductiveCorrectness.v](TemplateDirectInductiveCorrectness.v)
- [GuardChecker/PCUICStructuralGuardCorrect.v](GuardChecker/PCUICStructuralGuardCorrect.v)
