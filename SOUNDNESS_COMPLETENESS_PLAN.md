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

[PCUICNormalComplete.v](pcuic/theories/Conversion/PCUICNormalComplete.v)
proves `deep_normal_comparison_complete` under `wf Σ`,
`DeepNormalizationIn Σ`, `Property1 Σ`, and `Property2App Σ`.

Given declarative conversion and two certified normalizations at a common
assigned type, their forms compare equal. `comparison_complete_observe` also
allows distinct convertible assigned types.

The observer extends the context by a fresh neutral function of type
`A -> SProp`. The same function is retyped to `B -> SProp` for a normalization
at `B`. Certified renaming weakens the supplied derivations, application
congruence compares the sources, and `Property2App` compares their neutral
application forms. The argument comparison is reflected into the original
context by `rename_nf_eqb`.

The observer's result type has sort `Sort.super sSProp`, which is relevant.
The observed arguments may be proofs, whose deep forms use proof erasure.

## Relevance and injectivity

[PCUICNormalInjectivity.v](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
defines the foundational comparison contracts:

- `Property1`: constructor agreement for related sorted weak-head normal types.
- `Property2`: certified form comparison for convertible neutrals at relevant types.
- `Property2App`: the application restriction of neutral comparison at a universe.

Both neutral contracts use `isSortRel sx Relevant` and
`isSortRel sy Relevant`, read from the certified type sorts. This restricts
raw neutral comparison to relevant results. `property2_application`
specializes the general contract to the application contract.

Normalization existence, type-constructor agreement, and certified application
comparison remain assumptions. The public completeness theorem uses
`Property2App`.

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
