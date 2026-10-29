# Abstract positivity in PCUIC

`PositivityCriterion` selects the certificate required by `on_ctype_positive`.
Its arguments are the completed prefix environment, block name, mutual block,
body index, and closed constructor type. Local contexts, reduction, fresh
container markers, and uniformity comparisons belong to the implementation.
Term typing and typed conversion do not take a positivity parameter: the
parameter belongs to global environment well-formedness (`wf`, `wf_ext`).

The shared environment records and PCUIC metatheory are parameterized by this
criterion. It is independent of the auxiliary judgment predicate used by
environment induction; comparison-based instances capture their conversion
relation explicitly. `PositivityStable` supplies two structural laws:

* Declaration lookup extension preserves positivity. The relation also preserves
  universe constraints, declaration membership, and retroknowledge, allowing
  criteria that use typed conversion. It does not require the target environment
  to be well formed.
* Completing block metadata preserves positivity when the abstract universe
  declaration and the real argument counts of the mutual bodies are unchanged.

Like existing declaration certificates, positivity evidence lives in `Type`;
checker correctness interfaces squash it. This preserves the existing concrete
certificate APIs without adding runtime recovery of positivity witnesses.

## Instances

`pcuic_positivity_criterion` is the production default. It selects
`comparison_positivity_criterion (cumulSpec0 typing)`, preserving the typed,
proof-opaque constructor specification and checker from `nested-inductive-types`.
Its stability proof, `comparison_positivity_stable`, follows conversion lookup
weakening in `PCUICWeakeningEnvTyp.v` and is re-exported by
`PCUICComparisonPositivity.v`. Transport checks every container's universe
context and does not assume well-formedness of the target environment. The
conversion lookup theorem itself requires neither a positivity criterion nor
its stability law, avoiding a circular dependency.

The concrete block-completion lemma requires no guard correctness. Production
assembly retains this weaker interface instead of requesting the combined
stability instance solely for metadata completion.

`nested_positivity_criterion` remains available as the ordinary, comparison-free
alternative. Its stability proof is `nested_positivity_stable` in
`PCUICPositivitySpecification.v`. A local instance explicitly selects it:

```coq
Local Instance selected_positivity : PositivityCriterion :=
  nested_positivity_criterion.
```

Selecting an alternative changes the required declaration certificate; it does
not automatically adapt the production checker. The upstream typed inspection
and helper-termination theorems are preserved. The abstraction itself does not
discharge their remaining accessibility hypotheses.

## Logical boundary

Stability is not semantic soundness. An always-accepting predicate satisfies
both transport laws but can admit negative inductives. Normalization and
consistency require a semantic justification of the selected criterion; the
existing normalization and injectivity hypotheses remain relative to the
selected well-formed environments. The interface introduces no axioms and does
not claim to discharge those hypotheses.

## Acceptance without universal termination

The production nested checker can be used before proving general termination.
`run_template_nested_kernel_environment` returns a partial result; its
soundness theorem turns a successful execution into a well-formed PCUIC
environment under the existing kernel assumptions. Constructor positivity,
declaration formation and environment soundness are already composed in this
theorem. No nested-inspection accessibility premise is added.

The kernel certificate is a premise of the theorem, not an input to this
executable entry point. A completed acceptance permits continuing with the
checked environment. Refusal or interruption does not. Resource exhaustion
must be reported as an incomplete check, rather than evidence of nonpositivity.
The compatibility value API still requires definedness for its particular
input; it is not a total checker for arbitrary nested declarations.

## Regression checks

`PCUICAbstractPositivityTests.v` checks that an explicitly rejecting criterion
cannot fall back to the default, that the comparison-aware certificate is the
selected constructor field, and that both the typing boundary and full
normal-form comparison theorem work for an arbitrary stable criterion. It also
checks that both concrete instances discharge the stability contract and that
the production default selects the comparison-aware certificate. An explicit
application checks that conversion lookup weakening is independent of positivity.
Closedness is also checked for an arbitrary criterion without assuming its
stability or guard correctness.
The file is included in the ordinary PCUIC build.
