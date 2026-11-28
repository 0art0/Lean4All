# Abstract positivity in PCUIC

`PositivityCriterion` selects the block certificate required by
`on_inductive_positive`. Its arguments are the completed prefix environment,
block name, and entire mutual inductive declaration. Term typing and typed
conversion do not take a positivity parameter. Global environment
well-formedness (`wf`, `wf_ext`) uses the criterion.

`check_inductive_body` lifts a Boolean constructor check to one body.
`check_mutual_inductive_body` checks all the bodies using their original indices.
The corresponding certificate helpers collect evidence with `All` and `Alli`.
`positivity_criterion_of_bool` accepts any whole-block Boolean check, including
one that rejects a mutual declaration even if it has no constructors.

Constructor typing sees the block's temporary arity declaration. This declaration
is exactly the result of `arities_decl`: its constructors and projections are
absent and it has no elimination metadata or variance. Its formation uses the
arity-only branch of `on_inductive_positive`. The executable declaration checker
runs the configured positivity check on the completed block.

`PositivityStable` transports a certificate for the same block when the prefix
environment is extended with agreeing lookups. The agreement preserves universe
constraints, declaration membership, and retroknowledge. It does not require
the target to be well formed. Transport between different blocks requires a
criterion-specific lemma.

Like existing declaration certificates, positivity evidence lives in `Type`.
Checker correctness interfaces squash it.

## Instances

`pcuic_positivity_criterion` is the production instance. It selects
`comparison_positivity_criterion (convSpec0 typing)`, preserving the typed,
proof-opaque constructor specification and checker from `nested-inductive-types`.
Like the guard condition, the criterion has no global instance: the production
one is `#[export]` in `PCUICPositivityDefault.v`, imported only by files that
mean that specific criterion. A file that forgets its criterion binder fails to
find an instance instead of silently using the default.

`on_global_env_criterion_transfer` (in `EnvironmentTyping.v`) transports
well-formedness along a pointwise inclusion of criteria: the criterion enters
only through `on_inductive_positive`, and typing does not depend on it.
`wf_production_transfer` specializes it to any criterion satisfying
`accepts_production_positivity`. The concrete kernel entry points
(`check_template_kernel_environment`, `run_template_nested_kernel_environment`)
certify the production criterion, so their acceptance theorems lift to every
such criterion (`check_template_kernel_environment_criterion_sound`,
`run_template_nested_kernel_environment_criterion_sound`), as they hold for
every `GuardChecker` the executable guard meets. Completeness of a concrete
check cannot lift this way, since an arbitrary criterion may accept
blocks the check rejects; the generic completeness theorems below take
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
Completeness-side files of the direct kernel are generic too
(`TemplateDeclarationUniformityKernel.v`, `TemplateDirectKernelCompleteness.v`
sections `CheckedComplete`/`Complete`, the nested-positivity normalization and
termination files), and so is all of `safechecker/theories/almost-untyped-template-checker/`. The files that
still import the default are those whose proofs use production positivity of
the checker's output: `TemplateDirectInductive.v` (block positivity,
assembly, typing) and its users (`TemplateDirectInductiveCorrectness.v`,
`TemplateNestedInductive.v`), `TemplateNestedPositivityLinks.v`, the soundness
half of `TemplateDirectKernelEnvironment.v`, the uniform instantiations
(`TemplateNestedUniformPositivity.v`, `TemplateNestedKernel.v`), the set model,
the pipeline and tests.

The nested kernel is also parameterized by its executable positivity check,
as it is by its guard (`TemplateNestedPositivityLinks.v`). A
`nested_positivity_check` checks a completed mutual declaration on Template syntax;
`nested_positivity_sound` links acceptance to the ambient criterion, and
`nested_positivity_complete check condition` states that the check accepts
every block satisfying `condition` on defined executions. The kernel soundness theorems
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

The public nested kernel instantiates the generic kernel with
`template_uniform_positivity_check` (`TemplateNestedUniformPositivity.v`):
it runs `template_nested_positivity_check` and then the recorded-prefix
uniform-parameter check for the block.
Its soundness link `template_uniform_positivity_sound` is stated at
`uniform_comparison_positivity_criterion (convSpec0 typing)`, so
`run_template_nested_kernel_environment_uniform_sound` follows directly from
`nested_kernel_environment_sound`; there is no separate post-pass. The link
receives, besides the typed constructor inputs, the canonical constructor shape
(`nested_constructor_shape`), the parameter count and the block universes.
Its completeness link `nested_uniform_positivity_complete` lifts any base
completeness link, stated at the uniform criterion, to the condition
`nested_uniform_condition`. That condition adds the block universes, the
canonical constructor shape and `constructor_uniform`, which follow from constructor typing (`cstr_eq`) and the
uniform block certificate (`on_inductive_positive`). The per-constructor uniform check is complete for it
(`declaration_signature_constructor_complete`, from
`declaration_uniform_complete` in `TemplateDeclarationUniformityKernel.v`):
a `declaration_source` certificate cannot make the abstraction return `None`.

The direct reference kernel (`TemplateDirectKernelEnvironment.v`) runs the
same uniform check per inductive declaration, after its hardcoded ordinary
positivity check (`direct_uniform_inductive`, using `declaration_uniform_block`
on the declaration's prefix), so it has no post-pass either. Its soundness
lifts the per-block facts (`declaration_checked_block_sound`) to
`uniform_declaration_certificates` and concludes uniform well-formedness via
`uniform_global_environment`; its completeness
(`check_template_kernel_environment_criterion_complete`) is generic in the
criterion, taking well-formedness at `pc`, ordinary positivity and
`uniform_declaration_certificates`; `check_template_kernel_environment_complete`
specializes it to the uniform criterion, which supplies the certificates.
Public completeness therefore derives the condition from well-formedness under
the uniform criterion and the base condition (`nested_wf_uniform_condition`);
it no longer assumes successful validation. The ordinary-positivity fragment
gets its own base link, `template_nested_positivity_ordinary_complete`.
Termination does not depend on the uniform check:
`template_uniform_positivity_refines` shows the uniform check is defined
whenever the base check is (totality of the per-constructor check on the typed
inputs), and `nested_kernel_environment_refines` lifts this through
environments, so `run_template_nested_kernel_environment_terminates` turns
definedness of the base run into definedness of the public run. Positivity
conditions take the constructor body rather than only its type.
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
to `nested_rec_flags Σ Γ` (`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityCaptureBridge`)), the
ordinary completeness lemmas hold for any flags, and the transports take the
flags of both contexts as a hypothesis. PCUIC typing still satisfies the
condition (the native witnesses prove it with `capture_compute`, which probes
binder types with an opaque predicate so that no symbolic marker is ever
evaluated against the environment).

**Dependency closure (2026-11-07).** Recursiveness is now closed under
dependency: a binder is recursive when its type (or let body) mentions an
undeclared name *or* mentions, on its skeleton (`noccur_plain`), an earlier
recursive binder (`nested_rec_flag`, `nested_rec_flags` is now a fixpoint over
the context). Flags computed from each binder type alone accepted
`c : forall (x : R T) (f : fam x -> Type) (y : fam x), box (f y -> T) -> T`
(`R A := { fam : Type }` a primitive record): `x` is recursive, `f` and `y`
mention no undeclared name (the projection hides `T`), and the instantiation
`f y -> T` mentions only them, yet `f`/`y` cannot become indices of the mutual
encoding without `x` (ill-scoped, inductive-inductive). The formal `rc_notin`
rule of the PLDI paper and its artifact (`check_lax` flags per binder type)
has the same gap; its prose intends the closure. The checker pushes
`nested_template_binder_flag rec A` (recursive or not capture-free w.r.t.
`rec`) and extends the open-context flags with `nested_template_rec_flags_ext`;
the transports carry free-variable inclusion in `nested_occurrence_context`,
which needs `positivity_reduction_noccur`
(`PCUICNestedPositivityPlainOccurrence.v`, via `on_free_vars` of an erased
view). Regressions: `nested_capture_dependent` (rejected) and
`nested_capture_control` (accepted) in `TemplateNestedKernelTests.v`. The Rocq
kernel accepts the rejected example.

## Nonuniform container parameters stay abstract (2026-11-06)

When `npa_nested`/`cpa_nested` open a container `tInd ind u args`, the
abstraction (`anc_recursive`/`canc_recursive`) replaces the container's
recursive calls by the marker after matching only the first `nrec` parameters.
The opened constructors are therefore instantiated with those `nrec` actual
arguments only; the remaining `ind_npars - nrec` (nonuniform) parameters stay
abstract. They form the context `nested_open_context u container nrec args`
(the smashed parameter suffix, with `u` and the uniform prefix substituted),
which is appended to `Γ`, and the opened constructor is instantiated with
`nested_open_arguments container nrec args` (the lifted prefix followed by
the bound variables of that suffix). The suffix arguments must still be
block-free. Substituting all actual arguments, as before, is unsound: it
accepted `bad := wrap : shifting bad (fun X => X) -> bad` for
`shifting A F := stop | step : F A -> shifting A (fun X => X -> bool) -> ...`,
whose recursive call changes `F`; the marker stands for every value of `F`,
but `F A` was checked at `F := id` only (Rocq rejects it; the round trip is
contradictory, `TemplateNestedNonuniformCounterexample.v`). This follows the
kernel (instantiate `ind_nparams_rec`, the remaining arguments are ind-free)
and `arg_is_nested` of Lamiaux et al. Abstract nonuniform binders get the
same recursiveness flags as constructor binders (from their types and the
flags of the binders they depend on), so they
are ordinary local variables for the capture condition. The executable
checker does the same (`nested_template_open_context`,
`nested_template_open_flags`, `nested_template_open_arguments`): the opened
request has depth `npars - nrec + depth` and flags extended by those of the
suffix. PCUIC typing stays accepted (its `All2i` nesting has one abstract
parameter).

## Termination: checker-enforced opening bound (2026-11-01)

`nested_typed_inspection_opening_measure` reduces accessibility to two facts:
computation-only chains terminate (local normalization), and a well-founded
order decreases at every container opening. No syntactic order on request terms
decreases by itself (higher-order parameters, type-level recursion on value
parameters), and the semantic computability route amounts to a normalization
proof for fixpoint-free PCUIC. The checker therefore enforces the decrease.

- `TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityPathOrder`) erases a container boundary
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
  opening frontier well-founded for every request, which gives the unconditional typed block
  domain (`nested_typed_checked_block_domain`); the
  premise itself is gone.
- Completeness assumes positivity derivations whose openings decrease; this is
  folded into the fixpoint-free conditions (`nested_block_fixfree`,
  `nested_env_fixfree`). The extracted typed worker accepts all 15 constructors of
  the native PCUIC typing block (`tools/test-nested-positivity.py`); this is an
  extracted run, while the Rocq-level evidence that `typing` satisfies the
  comparison specification is in the `PCUICNativeTyping*PositivityTests.v`
  witness files.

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
