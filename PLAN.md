# Certified conversion: current status

## Assumptions

Certified comparison completeness uses:

| Assumption | Contract |
| --- | --- |
| `wf Σ` | The global environment is well formed. |
| `DeepNormalizationIn Σ` | A typed term has a certified normalization at a supplied sort of its type. |
| `Property1 Σ` | Related sorted weak-head normal types have constructor agreement. |
| `CertifiedNeutralAppComparison Σ` | Convertible neutral applications at a universe have equal certified forms when both type sorts are relevant. |

Normalization existence, type-constructor agreement, and certified
application comparison remain assumptions of the general theorem.
`Property2App` states declarative conversion of application heads and
arguments; it does not compare certified forms.
`DeclarativeNeutralInjectivity` supplies agreement between neutral heads and
opaque cofixpoint spines at positive result types. Replacing the certified comparison assumption by
this declarative property is unfinished.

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
of type `A -> Type₀`. For a term normalized at a convertible type `B`, the
function is retyped to `B -> Type₀`. Application congruence compares the sources,
`CertifiedNeutralAppComparison` compares their certified application forms,
and injective renaming recovers the argument comparison in the original context.

The result type `Type₀` has a relevant sort, so the observer meets the relevance
guards. Its arguments may be proofs; their deep forms use proof erasure.

## Further foundations

The remaining foundational obligations are normalization existence,
type-constructor agreement, and the certified application comparison contract.
See [the completeness overview](COMPLETENESS_PLAN.md) for the public results
and [the comparison overview](SOUNDNESS_COMPLETENESS_PLAN.md) for their scope.
