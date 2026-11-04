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

`pcuic_positivity_criterion` is the production instance. It selects
`comparison_positivity_criterion (cumulSpec0 typing)`, preserving the typed,
proof-opaque constructor specification and checker from `nested-inductive-types`.
Like the guard condition, the criterion has no global instance: the production
one is `#[export]` in `PCUICPositivityDefault.v`, imported only by files that
mean that specific criterion. A file that forgets its criterion binder fails to
find an instance instead of silently using the default.

`on_global_env_criterion_transfer` (in `EnvironmentTyping.v`) transports
well-formedness along a pointwise inclusion of criteria: the criterion enters
only through `on_ctype_positive`, and typing does not depend on it.
`wf_production_transfer` specializes it to any criterion satisfying
`accepts_production_positivity`. The concrete kernel entry points
(`check_template_kernel_environment`, `run_template_nested_kernel_environment`)
certify the production criterion, so their acceptance theorems lift to every
such criterion (`check_template_kernel_environment_criterion_sound`,
`run_template_nested_kernel_environment_criterion_sound`), as they hold for
every `GuardChecker` the executable guard meets. Completeness of a concrete
check cannot lift this way, since an arbitrary criterion may accept
constructors the check rejects; the generic completeness theorems below take
the completeness link as a hypothesis instead.

The two `PositivityStable` instances (`comparison_positivity_stable` in
`PCUICWeakeningEnvTyp.v`, `nested_positivity_stable` in
`PCUICPositivitySpecification.v`) and the production reduction instance
`pcuic_positivity_reduction` are `#[export]` as well, so an unresolved
`PositivityStable ?pc` goal fails rather than picking a criterion. The
safechecker files that mean the production criterion import
`PCUICPositivityDefault` and `PCUICWeakeningEnvTyp`; every other file in the
dependency cone of the nested kernel binds `{pc : PositivityCriterion}
{pst : PositivityStable}` next to `{gc : GuardChecker}`.

The nested kernel is also parameterized by its executable positivity check,
as it is by its guard (`TemplateNestedPositivityLinks.v`). A
`nested_positivity_check` decides a constructor list on template syntax;
`nested_positivity_sound` links acceptance to the ambient criterion, and
`nested_positivity_complete check condition` states that the check accepts
every constructor list satisfying `condition`. The kernel soundness theorems
(`nested_inductive_sound`, `nested_kernel_environment_sound`) are generic in
the criterion and assume only the soundness link, so the nested kernel is
sound for any criterion its positivity check certifies, directly rather than
through the transfer lemma. The completeness theorems
(`nested_inductive_execution_complete`,
`nested_kernel_environment_execution_complete`) are generic in the criterion
too: they assume the completeness link and the condition on every block
(`nested_env_condition`), so the whole kernel story, sound and complete, is
stated once for any criterion with a certified check. The production check
`template_nested_positivity_check` meets the soundness link at every criterion
accepting production positivity (`template_nested_positivity_accepting_sound`)
and the completeness link at the production criterion only, with the condition
`nested_fixfree_condition` (fixpoint-freedom with decreasing openings); that
completeness instance is the one place still specific to the production
criterion, because the condition names the production positivity derivations.
The public `run_template_*`/`check_template_*` entry points are its instances,
and `nested_env_fixfree` is `nested_env_condition nested_fixfree_condition`.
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
Termination is instead obtained by the checker restriction described below.

## Capture condition on nested occurrences (2026-11-04)

The nested rules `npa_nested`/`cpa_nested` now carry the `rc_notin` condition
of Lamiaux, Forster, Sozeau and Tabareau (§3.1): a nested occurrence
`tInd ind u args` may not mention a *recursive* binder of the constructor
context, where a binder is recursive when its type mentions an undeclared
name (the block itself or a fresh marker; `nested_recursive_decl`,
`nested_rec_flags`, `nested_capture_free` in `EnvironmentTyping.v`, built on
the new `all_ind_occ` and `noccur_plain` term operations). This is what the
mutual encoding needs: captured binders become indices of the specialized
copies and may not depend on earlier recursive arguments. The executable
checkers thread the flags through their requests (`rec` after `bound`) and
gate openings with `nested_template_capture_free`; soundness relates `rec`
to `nested_rec_flags Σ Γ` (`TemplateNestedPositivityCaptureBridge.v`), the
ordinary completeness lemmas hold for any flags, and the transports take the
flags of both contexts as a hypothesis. PCUIC typing still satisfies the
condition (the native witnesses prove it with `capture_compute`, which probes
binder types with an opaque predicate so that no symbolic marker is ever
evaluated against the environment).

## Termination: checker-enforced opening bound (2026-11-01)

`nested_typed_inspection_opening_measure` reduces accessibility to two facts:
computation-only chains terminate (local normalization), and a well-founded
order decreases at every container opening. No syntactic order on request terms
decreases by itself (higher-order parameters, type-level recursion on value
parameters), and the semantic computability route amounts to a normalization
proof for fixpoint-free PCUIC. The checker therefore enforces the decrease.

- `TemplateNestedPositivityPathOrder.v` erases a container boundary
  `tInd C u args` to a tree: inductives and constants are ranked by their
  environment position, inductive arguments are kept only at parameters whose
  declared type ends in a sort, and value arguments and indices become leaves.
  A boolean lexicographic path order on these trees is proved well-founded
  (`nested_lpo_wf`).
- Every `nt_argument`/`nt_constructor` request carries a bound
  (`None` at the root). Opening a container requires its erased boundary to be
  strictly below the bound (`nested_bound_admits`) and the opened fields are
  inspected with that boundary as their new bound; computation steps keep it.
- `nested_opening_frontier_wf` / `nested_typed_opening_frontier_wf` prove the
  opening frontier well-founded for every request, which gives the unconditional block domains
  (`nested_checked_block_domain`, `nested_typed_checked_block_domain`); the
  premise itself is gone.
- Completeness assumes positivity derivations whose openings decrease; this is
  folded into the fixpoint-free conditions (`nested_block_fixfree`,
  `nested_env_fixfree`). A prototype run on the native PCUIC typing block
  accepted all constructors (462 openings, no violation).

The correctness of the termination argument does not depend on the erasure;
the erasure only determines which nested blocks remain accepted.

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
