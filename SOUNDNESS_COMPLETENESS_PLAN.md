# Certified normal-form comparison

## Scope

The comparison theorems concern the normalization judgments in
[PCUICNormalCertificate.v](pcuic/theories/Conversion/PCUICNormalCertificate.v),
under the `TypingCertificates` namespace. A normalization records the source
term, its assigned type, their normal forms, and the sort of the type.

[PCUICDeepNormal.v](pcuic/theories/Conversion/PCUICDeepNormal.v) defines the
computational normalization relation. Its judgments are separate from the
certified relation considered here.

## Soundness

[PCUICNormalSound.v](pcuic/theories/Conversion/PCUICNormalSound.v) proves
`deep_normal_comparison_sound` under `wf Σ`.

Given certified normalizations of `t` and `u` at the same assigned type `A`,
`normal_form_eqb Σ n m = true` implies declarative conversion of `t` and `u`
at `A`. The certified derivations supply the typing information and the
component comparisons needed by the enclosing normalization rules.

## Completeness

[PCUICNormalComparisonInduction.v](pcuic/theories/Conversion/PCUICNormalComparisonInduction.v)
proves `deep_normal_comparison_complete_from_injectivity` under `wf Σ`,
`DeepNormalizationIn Σ`, `Property1 Σ`, and `DeclarativeComparisonInjectivity Σ`.

Given declarative conversion and two certified normalizations at a common
assigned type, their forms compare equal. `comparison_complete_observe` also
allows distinct convertible assigned types.

The observer extends the context by a fresh neutral function of type
`A -> Type₀`. The same function is retyped to `B -> Type₀` for a normalization
at `B`. Certified renaming weakens the supplied derivations, application
congruence compares the sources, and `CertifiedNeutralAppComparison` compares
their neutral application forms. The argument comparison is reflected into the original
context by `rename_nf_eqb`.

The observer's result type has sort `Sort.super Sort.type0`, which is relevant.
The observed arguments may be proofs, whose deep forms use proof erasure.

## Relevance and injectivity

[PCUICNormalInjectivity.v](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
defines the foundational comparison contracts:

- `Property1`: constructor agreement for related sorted weak-head normal types.
- `Property2`: certified form comparison for convertible neutrals at relevant types.
- `Property2App`: declarative conversion of ordinary neutral application heads
  and arguments at a universe.
- `DeclarativeNeutralInjectivity`: source head agreement between neutrals and
  opaque cofixpoint spines at positive result types.
- `CertifiedNeutralAppComparison`: certified comparison of neutral
  applications at a universe.

The certified neutral contracts use `isSortRel sx Relevant` and
`isSortRel sy Relevant`, read from the certified type sorts. This restricts
raw neutral comparison to relevant results. The declarative properties
mention neither deep certificates nor normal-form comparison.

Normalization existence, type-constructor agreement, and declarative comparison
injectivity remain assumptions. `DeclarativeComparisonInjectivity` packages
neutral injectivity and coinductive constructor injectivity.
`joint_steps_certified_neutral_app` proves the certified application comparison
contract from these assumptions. SafeChecker uses this declarative interface.

## Consequences

The completeness development derives context transport, retyping,
substitution, case comparison, and application and projection annotation
invariance. Its uniqueness proof establishes weak-head determinism and
normal-form uniqueness by simultaneous induction on certified derivations.
For irrelevant cases, uniqueness of the branch type forms makes the stuck
and contracting guards exclusive.

Substitution respects local declarations: a definition is replaced by its
body on the left and a convertible term on the right. Case reduct comparison
uses certified reductions and non-propositional type sorts. These contracts
are detailed in [the completeness overview](COMPLETENESS_PLAN.md).
