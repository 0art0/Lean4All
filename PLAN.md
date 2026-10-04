# Certified conversion: current status

## Assumptions

Certified comparison completeness uses:

| Assumption | Contract |
| --- | --- |
| `wf Σ` | The global environment is well formed. |
| `DeepNormalizationIn Σ` | A typed term has a certified normalization at a supplied sort of its type. |
| `Property1 Σ` | Related sorted weak-head normal types have constructor agreement. |
| `Property2App Σ` | Convertible neutral applications compared at a universe have equal certified forms when both type sorts are relevant. |

Normalization existence and both injectivity contracts remain assumptions.
`Property2 Σ` provides the more general relevant-neutral comparison contract;
`property2_application` specializes it to `Property2App`.

## Proved results

[Comparison soundness](pcuic/theories/Conversion/PCUICNormalSound.v) uses
`wf Σ`: equal certified normal forms imply declarative conversion at the
common assigned type.

[Comparison completeness](pcuic/theories/Conversion/PCUICNormalComplete.v)
uses the four assumptions above: declaratively convertible terms with supplied
certified normalizations have equal forms under `normal_form_eqb`.

The completeness development also proves normalization uniqueness, reduction
invariance, context transport, retyping, substitution, case comparison, and
application and projection annotation invariance.

## Proof structure

The observer places the two terms as arguments of a fresh neutral function
of type `A -> SProp`. For a term normalized at a convertible type `B`, the
function is retyped to `B -> SProp`. Application congruence compares the sources,
`Property2App` compares their certified application forms, and injective
renaming recovers the argument comparison in the original context.

The result type `SProp` has a relevant sort, so the observer meets the relevance
guards. Its arguments may be proofs; their deep forms use proof erasure.

## Further foundations

The remaining foundational obligations are normalization existence,
type-constructor agreement, and the certified application comparison contract.
See [the completeness overview](COMPLETENESS_PLAN.md) for the public results
and [the comparison overview](SOUNDNESS_COMPLETENESS_PLAN.md) for their scope.
