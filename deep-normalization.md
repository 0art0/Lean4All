# Deep normalization

## Relations and representation

| File | Role |
| --- | --- |
| [PCUICDeepNormal.v](pcuic/theories/Conversion/PCUICDeepNormal.v) | Computational normalization from annotations, declarations, and computed forms. |
| [PCUICNormalCertificate.v](pcuic/theories/Conversion/PCUICNormalCertificate.v) | Certified normalization with typing evidence, under `TypingCertificates`. |
| [PCUICNormalForms.v](pcuic/theories/Conversion/PCUICNormalForms.v) | Representation of normal forms and their stored annotations. |
| [PCUICNormalFormEquality.v](pcuic/theories/Conversion/PCUICNormalFormEquality.v) | Boolean comparison of normal forms. |

The computational relation reads structural information and normalized
annotations. Source typing is supplied to its correctness theorems. The
certified relation records typing evidence in its derivations.
Both relations recognize cofixpoints applied to arguments as weak-head
normal forms.

## Proof erasure and relevance

`SProp` is impredicative and proof irrelevant. `Prop` is impredicative and
proof relevant; its inhabitants normalize through the ordinary term rules.
Only `SProp` inhabitants use proof erasure.

`nfProof` retains the normal form of the `SProp` proposition and erases the proof
term. Correctness of computational proof erasure uses an external typing
premise, since the erased input is not inspected.

The neutral injectivity contracts require relevant type sorts. An `SProp` proposition
type considered as a term has a relevant sort; a proof of that proposition
has an irrelevant type sort. This distinction lets the completeness observer
compare applications returning proposition types while its arguments may be
proofs.

## Comparison theorems

| Relation | Theorem | Conditions |
| --- | --- | --- |
| Certified | `deep_normal_comparison_sound` | `wf Σ`, supplied normalizations at a common type, and equal forms. |
| Computational | `ComputationalComparison.comp_deep_normal_comparison_sound` | `wf Σ`, `DeepTypeCtorInjStatement`, supplied normalizations at a common type, equal forms, source typings, and the type sortings. |
| Certified | `deep_normal_comparison_complete` | `wf Σ`, `DeepNormalizationIn`, `DeepTypeCtorInjStatement`, `NeutralAppInjStatement`, supplied normalizations, and declarative conversion. |

The soundness theorems are in
[PCUICNormalSound.v](pcuic/theories/Conversion/PCUICNormalSound.v) and
[PCUICComputationalNormalComparison.v](pcuic/theories/Conversion/PCUICComputationalNormalComparison.v).
The completeness theorem is in
[PCUICNormalComplete.v](pcuic/theories/Conversion/PCUICNormalComplete.v).
See [the assumptions overview](PLAN.md#assumptions) for the foundational
contracts.

[PCUICNormalComparisonEquivalence.v](pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v)
states both directions together using the type-valued equivalence `<~>`:

```coq
(normal_form_eqb Σ n m = true) <~>
cumulSpec0 typing Σ Γ Conv t u A
```

For certified derivations, this uses the four completeness assumptions.
For computational `normal_derivation`, the theorem additionally requires
source typings and type sortings.
[PCUICComputationalNormalCertification.v](pcuic/theories/Conversion/PCUICComputationalNormalCertification.v)
proves `ComputationalNormalCertification` by induction on the computational
derivation under `wf Σ` and `DeepTypeCtorInjStatement`. It recovers the typing evidence for
certified derivations while preserving both supplied normal forms.
`certify_computational_projection_step` proves the projection step of this
bridge from source typing, `wf Σ`, and `DeepTypeCtorInjStatement`. Both reduction relations
compare universe instances and permit convertible parameters.

## Renaming and context transport

[PCUICNormalRenaming.v](pcuic/theories/Conversion/PCUICNormalRenaming.v)
defines renaming of normal forms and comparison reflection through injective
renaming.
[PCUICNormalCertificateRename.v](pcuic/theories/Conversion/PCUICNormalCertificateRename.v)
transports certified derivations along typed context renamings.

The completeness observer uses these results to weaken both argument
normalizations under a fresh neutral function and recover the comparison in
the original context. Further transport, substitution, case, and annotation
results are in `PCUICNormalComparisonInduction.v`.
