# Certified comparison completeness

## Main theorem

[PCUICNormalComplete.v](pcuic/theories/Conversion/PCUICNormalComplete.v)
proves:

```coq
deep_normal_comparison_complete :
  wf Σ ->
  DeepNormalizationIn Σ ->
  Property1 Σ ->
  Property2App Σ ->
  DeepNormalComparisonComplete
```

The statement takes two certified normalizations at a common assigned type
and a declarative conversion between their source terms. It concludes
`normal_form_eqb Σ n m = true` for their normal forms.

The heterogeneous theorem `comparison_complete_observe` allows the two
normalizations to use distinct convertible types.

## Observer proof

1. Extract the normalized type boundaries and compare their stored sorts.
2. Extend the context by a fresh variable of type `A -> SProp`, and retype it
   to `B -> SProp` for the second normalization.
3. Weaken the supplied normalizations into the extended context and construct
   their certified neutral application forms.
4. Apply application congruence to the source terms and `Property2App` to
   their application forms.
5. Extract the argument comparison and reflect it through injective renaming.

Both application results have type `Prop`, whose sort is relevant. The
arguments themselves may have irrelevant type sorts.

## Derived results

| Theorem | Result |
| --- | --- |
| `deep_type_vass_move` | Transport codomain type comparison across convertible context assumptions. |
| `deep_normal_retype` | Preserve normal-form comparison when a term is normalized at convertible types. |
| `type_comparison_complete_of_conversion` | Compare supplied type forms of convertible types. |
| `deep_normal_subst` | Preserve comparison under typed, convertible substitutions. |
| `deep_case_irrel` | Compare normal forms of declaratively convertible irrelevant cases. |
| `deep_case_iota` | Compare non-propositional reduct forms through certified case reductions. |
| `deep_normal_app_annot` | Preserve comparison under convertible application annotations. |
| `deep_normal_proj_annot` | Preserve comparison under convertible projection annotations. |

For substitution, the left substitution must respect the declaration.
Substituting for a local definition uses its body; the right substituend may
be convertible to that body.

Case reduct comparison requires source-node conversion, both certified
reductions, and non-propositional type sorts. Proof terms are compared through
erased deep forms.

## Foundational contracts

[PCUICNormalInjectivity.v](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
defines `Property1`, `Property2`, and `Property2App`.

Both neutral comparison contracts require `isSortRel sx Relevant` and
`isSortRel sy Relevant` for the type sorts carried by the two certified
neutral derivations. `Property2App` additionally restricts the sources to
application nodes and their common comparison type to a universe.
`property2_application` derives this restriction from `Property2`.

The completeness theorem remains conditional on normalization existence,
`Property1`, and `Property2App`. These contracts describe certified normal-form
comparison. The normalization relation is defined in
[PCUICNormalCertificate.v](pcuic/theories/Conversion/PCUICNormalCertificate.v).
