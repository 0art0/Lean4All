# Recorded uniform parameters

Worktree: `/home/rocq4lean/Rocq4All-uniform-parameters`, branch
`declaration-uniform-parameters`, based on `fully-annotated-syntax` at
`ead08ea79`. Foundation commits: `ac651fd38`, `0560d3942`.
Use `/opt/opam/rocq-dev/bin` on PATH and this worktree's `template-rocq`
on OCAMLPATH. Do not edit other worktrees or run root `make all`.

## Policy and implementation

Both Common and Template mutual declarations store `ind_npars_rec`. Rocq
quotation reads `mind_nparams_rec`; translations, staging, mappings and JSON
preserve it. Lean imports use their uniform parameter count. The independent
arena quoter sources are migrated too. JSON dialect version **2** requires
`npars_rec`; version 1 is deliberately rejected. The base format is still 3.1.0.

The user chose to make the recorded count authoritative. A conservative count
is valid, but nested uses cannot exceed it. Opening search is retained within
`min ind_npars ind_npars_rec`; no maximal-prefix inference or unproved theorem
about replacing all successful specializations with one specialization is used.

The user also explicitly authorized rejecting the Rocq-accepted phantom-hidden
neutral application. This restriction is now exercised end to end: the fixture
passes the old nested core and fails the public checker. SProp proofs remain
opaque, including occurrences of the inductive inside proof bodies. The
existing proof-irrelevant-parameter environment regression passes.

## Correctness architecture

- `on_inductive.onNparsRec` and ordinary arity checking enforce the numeric
  bound, including empty blocks and staged arities.
- Common `uniform_source` retains the original exact-output factorization for
  nested abstraction. Separate `declaration_source` additionally permits opaque
  typed SProp proof leaves; it certifies the declaration uniformity policy.
- `constructor_uniform` checks the recorded prefix on original sources in
  `arities_env`. `uniform_comparison_positivity_criterion` pairs this with the
  existing comparison positivity predicate. Stability and declaration/global
  well-formedness upgrades are proved.
- `TemplateDeclarationUniformity*` implements typed, partial validation, actual
  mutual-member source reconstruction, staged readers, reflection and totality
  on checked sources, then lifts these results through blocks and environments.
- `TemplateDirectKernelCore` and `TemplateNestedKernelCore` contain the previous
  infrastructure. Internal typed-reader proofs depend on these cores to avoid a
  dependency cycle. Public `*KernelEnvironment` modules mandate validation and
  prove soundness for the stronger criterion. Direct definedness is preserved;
  nested definedness is derived from the existing core-domain witness.
- Public completeness explicitly includes successful validation. Core
  completeness remains separately named. Public acceptance is characterized as
  core acceptance plus validation; refinement and export/view proofs compose
  these two observations. No source-checker completeness or maximality is
  silently assumed.

## Verification

Component builds cover Common, PCUIC, Template/quotation, Template-PCUIC and
export. Targeted SafeChecker builds cover declaration validation, both public
checkers, completeness/refinement, kernel views, export pipelines, Lean roundtrip
and all `TemplateNested*Tests`. No root full build or UntypedSafeChecker work.

`tools/test-nested-positivity.py --environment-only` passed all 21 extracted
checks, including both public checkers, nonuniform suffixes, conservative counts,
incorrect/excessive counts, phantom refusal, recorded-count limits, mutual
nesting and SProp proof irrelevance. These quoted runtime fixtures use `Set` to
avoid unrelated universe-cumulativity limitations of this base branch.
The full extracted suite also passed: 85 checks across 350 extracted OCaml
files. The final registered proof/regression builds passed after facade import
cleanup. Public-theorem assumption audits retain only the existing library
assumptions; they introduce no new axioms.

No new axiom/admission, fuel, normalization or accessibility premise was added.
Existing reflection/totality uses the kernel's established normalization and
comparison resources. Proof irrelevance and primitive specifications are
inherited from existing dependencies. External arena and model suites have not
been rebuilt; their record producers were migrated. General nested set-model
completion is a separate unfinished task.
