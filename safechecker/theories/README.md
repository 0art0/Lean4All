# Direct Template checking

The supported checker operates on raw Template syntax. Structural walks recurse
on syntax and lists; semantic recursion uses rocq-partial's `computational_pfix`.
There is no budget parameter or retry loop over bounded evaluators.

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

## Guard checkers

The guard checker `GuardChecker`
([`PCUICGuard.v`](../../pcuic/theories/PCUICGuard.v)) is a class parameter like
`checker_flags`; besides the guard it gives the obligations `type_Fix` asks to
be typed (`guard_obligations`).
[`PCUICGuardSpecification.v`](../../pcuic/theories/PCUICGuardSpecification.v) defines its
contract `GuardCheckerCorrect`: for `Fix` and for `CoFix` a
`GuardFixCofixCorrect` record of the annotation-invariance laws
`guard_term_reannotation_condition` and
`guard_environment_reannotation_condition`, lookup agreement, the arities
environment and context cumulativity, stability under universe instantiation,
instantiation and renaming, and, as its third field `GuardObligationsCorrect`
([`PCUICGuardObligations.v`](../../pcuic/theories/PCUICGuardObligations.v)), the
transport of typed obligations; the closed forms of the obligations commute
with instantiation, renaming and universe instantiation for every guard
([`PCUICFixObligationSubst.v`](../../pcuic/theories/PCUICFixObligationSubst.v)).
PCUIC states the interface only: concrete guards live here, the structural
guard in [`guard/`](guard/) (`MetaRocq.SafeChecker.guard`), and dependencies
run from the SafeChecker to PCUIC, never back. Two instances have proved
contracts (not axioms):

- `accept_all_guard` ([`PCUICUncheckedGuard.v`](PCUICUncheckedGuard.v),
  `accept_all_guard_correct`) accepts every block, with no obligations: the
  kernel without a guard condition, i.e. typing modulo termination;
- the recursor-shaped guard `structural_guard_checker`
  ([`guard/PCUICStructuralGuard.v`](guard/PCUICStructuralGuard.v),
  `structural_guard_checker_correct` in
  [`guard/PCUICStructuralGuardCorrect.v`](guard/PCUICStructuralGuardCorrect.v)),
  decided by `structural_guard_dec`. It runs its check on the nameless
  annotation skeleton of the block and of the inductive block it looks up, so
  it reads neither annotations nor binder names; the annotation checks are
  made by the obligations, which are the unsatisfiable `annotation_mismatch`
  when they fail, so `type_Fix` accepts the blocks whose annotated check
  succeeds with typed obligations (`fix_obligations_skeleton`,
  `fix_guard_premises`).
  [`guard/PCUICStructuralGuardTests.v`](guard/PCUICStructuralGuardTests.v)
  runs it on concrete blocks and prints the assumptions of these theorems
  (primitive-type axioms only).

Consistency is proved for `structural_guard_checker`, at the level of PCUIC
typing ([`setmodel/`](../../setmodel/README.md)).

The direct checker runs the Template guard it is given (`TemplateGuardChecker`,
[`TemplateGuardSpecification.v`](TemplateGuardSpecification.v)), related to the PCUIC
guard by `TemplateGuardCoincide` and, for the obligations,
`TemplateGuardObligations` (`template_guard_obligations_none` for a PCUIC guard
without obligations). The extracted checker runs at `accept_all_guard` with
`direct_unguarded_template_guard`
([`TemplateDirectUnguardedGuard.v`](TemplateDirectUnguardedGuard.v)), which
decides `wf_fixpoint` and `wf_cofixpoint` on the Template block;
`direct_unguarded_guard_spec` proves `direct_recursive_guard_spec` for it at
`accept_all_guard` given `Property1`, and `direct_unguarded_environment_correct`
states the checker's soundness for this run. There is no structural Template
guard yet; a consistency corollary for the checker's runs is a follow-up.

## Validation

Build the library with `make safechecker` from the repository root. The project
includes the direct, staged, conversion, and positivity regression modules.
Then run `python3 tools/test-direct-environment.py` to extract the public direct
environment checker and exercise it as OCaml. Use `--switch NAME` when a different
opam switch contains the repository's Rocq compiler.
