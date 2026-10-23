# Direct Template checking

The supported checker operates on raw Template syntax. Structural walks recurse
on syntax and lists; semantic recursion uses rocq-partial's `computational_pfix`.
There is no budget parameter or retry loop over bounded evaluators.

## Persistent algebraic universe checking

`Common.UniverseState` separates preparing a certified solver model from querying
or extending it. A state contains its level/constraint context and either a model
or an inconsistency marker. Incremental extensions declare only fresh levels and
enforce only the new constraints. Queries mentioning additional levels extend the
level context without replaying the original constraints. Inconsistent contexts
retain the existing vacuous-entailment semantics.

The curried universe inequality, equality and constraint decisions capture this
state before their query arguments. Template conversion shares one equality
checker between sort and instance comparisons; direct instance checking retains a
constraint checker. Constructor universe bounds reuse one sort checker. The direct
environment traversal captures its declaration-universe checker once: each
polymorphic declaration extends the same global model independently, so local
constraints cannot escape into sibling declarations. This is persistent model
reuse; query-result memoization is not implemented.

All operations retain their existing specifications. The new state and decision
proofs are closed under the global context. The general algebraic solver is retained,
including constraints involving maxima; no atomic-graph approximation is used.

After `make common`, run `python3 tools/test-universe-state.py`; add `--benchmark`
to compare against the previous rebuild-per-query implementation. The tests cover
17 state regressions and 343 differential operand/context combinations, checking
both booleans and decision procedures. Three additional Rocq examples check that
the decision wrappers compute inside the kernel/VM, and four declaration tests
check sibling isolation, inconsistent unions, undeclared levels and level clashes.
Preparation is eager, so repeated-query workloads are the intended optimization.
On a synthetic 32-constraint chain with
50 repetitions, one run measured 1.4x for repeated inequality and 15x for sibling
consistency checks, including preparation in the reused-state timings. These are
solver microbenchmarks, not whole-checker speedups; `--size` and `--iterations`
control the workload.

## Environment checking

[`TemplateDirectKernelEnvironment.v`](TemplateDirectKernelEnvironment.v) exports
`check_template_kernel_environment` and its soundness theorem. It checks complete
Template environments, including constants, mutual inductive blocks, constructor
formation, positivity, universe and elimination constraints, and projections.
[`TemplateDirectKernelCompleteness.v`](TemplateDirectKernelCompleteness.v)
proves acceptance of erasures of well-formed environments.

[`TemplateDirectInductiveCheck.v`](TemplateDirectInductiveCheck.v) checks
parameters and indices in the completed prefix, checks constructors against
pending signatures, then attaches the checked constructor and projection data.
[`TemplateDirectInductiveCorrectness.v`](TemplateDirectInductiveCorrectness.v)
and [`TemplateDirectInductiveCompleteness.v`](TemplateDirectInductiveCompleteness.v)
provide termination, soundness, and completeness results.

## Terms, conversion, and positivity

[`TemplateDirectCheck.v`](TemplateDirectCheck.v) implements direct inference and
checking. Its companion `TemplateDirectCheck*` files cover casts, global heads,
cases, projections, recursive blocks, and application spines, together with
soundness and completeness proofs. Runtime results are Template terms; PCUIC
annotations and typing witnesses occur in the proofs.

[`TemplateConversionTwoContexts.v`](TemplateConversionTwoContexts.v) runs the
split conversion step with `computational_pfix`. The `TemplateConversionSplit*`
files establish its contracts. [`TemplateStagedConversion.v`](TemplateStagedConversion.v)
and [`TemplateStagedTotality.v`](TemplateStagedTotality.v) extend those contracts
to pending inductive signatures. Structural erasure coherence is proved in
[`TemplateConversionVerdicts.v`](TemplateConversionVerdicts.v).

[`TemplateDirectPositivity.v`](TemplateDirectPositivity.v) implements partial
positivity checking with `computational_pfix`; its correctness, reflection, and
completeness companions relate successful answers to kernel positivity.

The separate [`UntypedSafeChecker`](../../UntypedSafeChecker) development reuses
these conversion libraries for its one-context checker.

## Assumptions and retained support

The proofs retain their normalization, injectivity, comparison, and guard
contracts. Guard implementations are passed explicitly; a concrete certified
guard is still an implementation obligation. Partial computations require the
appropriate domain proofs before they can be observed. Removing bounded
algorithms does not turn arbitrary ill-typed reduction into a terminating
procedure.

The former annotated recovery checker, bounded normalizer and positivity
workers, budget-search wrappers, and their dedicated tests are retired. Some
older filenames remain for shared typing, certificate, and metadata lemmas used
by the direct checker; they no longer provide bounded checking entry points.

## Validation

Build the library with `make safechecker` from the repository root. The project
includes the direct, staged, conversion, and positivity regression modules.
Then run `python3 tools/test-direct-environment.py` to extract the public direct
environment checker and exercise it as OCaml. Use `--switch NAME` when a different
opam switch contains the repository's Rocq compiler.
