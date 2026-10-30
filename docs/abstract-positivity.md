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

## Termination proof development

`TemplateNestedPositivityTypedProvenance.v` locates each opened constructor in
its original, strictly smaller declaration prefix. After parameter substitution,
names absent from both that prefix and the actual parameters remain absent from
the opened field. This does not bound containers exposed by later computation
of the actual parameters.

`TemplateNestedPositivityParameterComputability.v` proves beta-expansion
closure for the production argument and constructor inspection relations. Its
parameter candidates support dependent functions and finite application spines;
an opaque candidate imposes no reduction requirement on proof bodies.
`TemplateNestedPositivityParameterSubstitution.v` proves variable, lambda and
application substitution rules for annotated PCUIC terms and specializes the
lambda rule to constructor inspection. The lambda rule still requires the
substituted body to satisfy its candidate for every admissible argument.

`TemplateNestedPositivityParameterHeads.v` proves that inspection accessibility
survives extension of the active symbolic-head list. Every descent edge under
the larger list is simulated under the smaller list, including container
lookup, fresh-marker, and typed-abstraction obligations. Active recursive heads
are terminal argument requests; inductive heads are terminal constructor
requests. These results establish termination of those requests, not acceptance.

`TemplateNestedPositivityParameterKripke.v` packages the extension law into
head-indexed candidates. Function membership quantifies over admissible
arguments in every future head extension, so it supports arguments that become
computable after an opening. The substitution module supplies corresponding
variable, lambda and application rules, proves stability of substitution
environments extended by typed computable arguments, and connects application
under a fresh marker to the production constructor-inspection relation.
The opaque candidate still imposes no requirement on proof-body evaluation.

`TemplateNestedPositivitySingleFieldComputability.v` derives computability for
a declaration class: one parameter, with each constructor containing one field
of that parameter followed by an inductive result. The proof covers every typed
abstraction result and transports parameter accessibility beneath the fresh
marker. It also gives a function candidate for the container and proves
accessibility of arbitrary finite sequences of such wrappers around an active
recursive head. The syntactic descriptor is a hypothesis of these specialized
theorems; it does not change the production positivity criterion.
`TemplateNestedPositivitySingleFieldTermination.v` connects this accessibility
proof to completed production executions under the existing kernel contract,
including constructor checking with such a wrapped field, without an additional
accessibility premise. The corresponding regression
module constructs an actual abstracted `Box` declaration and proves that it
meets the descriptor and supports arbitrarily many repetitions.

`TemplateNestedPositivityApplicationFieldComputability.v` handles a genuine
higher-order declaration case: a two-parameter container whose field is `F A`.
It proves that every typed abstraction preserves that field, then uses function
computability in the extended active-head context to justify its inspection.
Partial application of this container preserves the function candidate.
The required candidate is derived for supplied lambdas of the form
`fun X => Box1 (... BoxN X)`, with any finite sequence of single-field
containers. Thus application can expose additional nested containers without
requiring normal-form size to decrease across substitution.

`TemplateNestedPositivityApplicationFieldTermination.v` proves completed
argument and constructor executions for any finite sequence of these
higher-order openings, where each supplied lambda can introduce a different
finite wrapper sequence. Accessibility follows from the declaration descriptors
and the active recursive head; no function-computability or accessibility premise
is added to these execution theorems. The raw `ApplyBox` regression proves its
source descriptor and accessibility for arbitrary repetitions. These results
still do not establish computability for arbitrary well-typed supplied functions.

`TemplateNestedPositivityParameterReduction.v` proves expansion closure for
selected checker reductions. For function candidates, the reduction must commute
with every subsequent application spine; this property is proved for beta,
constant/local-definition unfolding, and selected non-fix head reductions.
The closure is proved for inspection, opaque, dependent function, and future-head
candidates, and extends to finite computation paths. It is not an assumption
about the guard or a general conversion-invariance theorem.

`TemplateNestedPositivityParameterReductionSubstitution.v` adds the annotated
local-definition substitution rule, including dependent result candidates and
future head extensions, and transfers constant-body computability through lookup
and universe instantiation. The application-field execution theorem now also
accepts a supplied function with a certified computation to a wrapping lambda.
The new regression opens `ApplyBox` with a locally defined function whose
application introduces any finite sequence of boxes. No accessibility or abstract
function-computability premise is added to that execution theorem; the finite
computation path remains an explicit hypothesis. General typing must still yield
a suitable computable representative, including the guarded recursion cases.

These are components of a computability proof, not a completed interpretation
of PCUIC typing. In particular, type interpretation, its compatibility with
conversion and context extension, and the remaining computation and
container-opening cases are outstanding. No theorem yet derives candidate
membership for every checked constructor from `direct_kernel_assumptions`.
`nested_typed_checked_block_opening_domain` therefore retains its explicit
`nested_typed_block_openings_accessible` premise.

## Termination: remaining argument (plan, 2026-10-30)

`nested_typed_inspection_opening_measure` already reduces accessibility to
two facts: computation-only chains terminate (local normalization), and a
well-founded order decreases at every container opening. No syntactic order on
request terms works: opening `C args` yields C's fields with the parameters
replaced by `args`, and higher-order parameters (`ApplyBox`) or type-level
recursion on value parameters (`F n A`) make the child larger than its parent.
This is termination of higher-order rewriting, so the order must come from a
computability argument. The intended structure is a mutual induction.

1. *Global lemma `G(C)`*, by induction on the position of `C` in the
   environment. For every active-head list containing C's marker and every
   argument list whose entries satisfy the candidate of their parameter's
   kind, each abstracted constructor of `C`, instantiated at those arguments,
   is an accessible constructor request.
2. *Fundamental lemma on sources*, by structural induction on a field type of
   `C` (a fixed PCUIC term in C's parameter context), with a semantic
   substitution given by `nested_computable_substitution`. Variables, lambda,
   application, let and opaque sources are proved
   (`TemplateNestedPositivityParameterSubstitution.v`). Still missing:
   `tSort`, `tProd` (codomain at the next depth, domain absent or rejected),
   and `tInd D args'`, which is `G(D)` for `D` earlier than `C` plus the
   induction hypothesis on `args'`.
3. *Kind interpretation.* The candidate attached to a parameter depends only
   on the skeleton of its kind (sorts, and products whose domain is a kind;
   value domains give opaque function domains). It must be read off the deep
   normal form of the kind so that it is invariant under conversion.

The open obstacle is a source whose head is a type-level `tCase`, `tFix` or
`tProj` on a value parameter (large elimination, for example `F n A` with `F`
recursive on `n`). After substitution the instance computes, its normal form
is not a sub-instance of the source, and it may contain containers declared
after `C` that come from the arguments (so `G` is not available for them).
Closing this case needs one of the following.

- A semantic guard condition: a structurally recursive fixpoint applied to a
  normalizing value unfolds only on structurally smaller values. The kernel
  currently states only global normalization (`DeepNormalizationIn`), which
  does not give this inductive principle.
- A value interpretation that records strong normalization together with an
  induction on the decreasing argument's normal form. This is the standard
  reducibility treatment of fixpoints, and it also needs the guard semantics.
- A restriction of the checker: reject type-level case, fixpoint and
  projection heads in container fields whose scrutinee depends on a parameter.
  This changes completeness, so it needs a decision.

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
