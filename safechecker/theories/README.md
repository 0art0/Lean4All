# Safe checker status

This branch provides certified comparison and checking components. The complete
checker is still unfinished: `PCUICSafeChecker.check_type` remains a parameter.
See [the implementation plan](../../PLAN.md) for the remaining work.

| File | Implemented component |
| --- | --- |
| [PCUICConversionFragment.v](Legacy/PCUICConversionFragment.v) | Boolean validation of the inductive and constructor telescope restrictions, with acceptance and rejection proofs. |
| [PCUICConversionDecision.v](Legacy/PCUICConversionDecision.v) | Certified conversion verdicts from normalization witnesses; a wrapper checks the declaration restrictions first. |
| [PCUICCheckInferredType.v](Legacy/PCUICCheckInferredType.v) | Checking an expected type after inference, with a typing certificate on acceptance and a refutation of typing on rejection. |
| [PCUICConversionDecisionTests.v](Legacy/PCUICConversionDecisionTests.v) | Proof-erasure, proposition-separation and rejection regression proofs. |
| [PCUICWfEnv.v](Legacy/PCUICWfEnv.v) | Abstract environment API, including certified boolean universe and guard operations. |
| [PCUICErrors.v](PCUICErrors.v) | Error and result types. |
| [PCUICSafeChecker.v](Legacy/PCUICSafeChecker.v) | The existing checker interface, still using legacy normalization. |

The finite comparison functions compute from the supplied normal forms. Their
correctness uses well-formedness, `DeepNormalizationIn` and the checked telescope
restrictions. Soundness and completeness now use those same assumptions;
`coincidence_checked_telescopes` takes the boolean declaration certificate.
Cofixpoint type shape is derived from `wf_cofixpoint`, including lets.

`compare_typed_terms` and `check_inferred_type` obtain normal forms from the
computational fields of `DeepNormalizationIn`. They require a supplied normalizer;
an abstract normalization instance alone is not a standalone executable.
`check_inferred_type` also requires an inferred type and its typing certificate.

Fix/cofix guards are an explicit supplied dependency. The caller provides
`abstract_env_guard` through `abstract_env_impl`, together with
`abstract_env_guard_correct`, which certifies equivalence to the specification's
`guard` predicate for the represented environment. This covers both acceptance
and rejection; implementing a concrete guard procedure is outside the checker
plan.

These components do not replace the strategy: its intended machine uses
ordinary weak-head comparison and deep normalization for the irrelevant-case
test. That machine, type inference, and a concrete environment implementation
remain to be implemented. `None` from `check_normalized_conversion` reports
unsupported declarations; `Some false` reports non-conversion.

OCaml extraction currently hits the installed Rocq development version's
limitation on sort-polymorphic `Prop` instances. The same failure occurs when
extracting the existing normal-form comparator alone. Rocq builds and the
regression proofs pass; an extracted standalone checker is not available yet.
