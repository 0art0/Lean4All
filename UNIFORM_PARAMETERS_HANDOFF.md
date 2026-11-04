# Uniform-parameter refactor: verified checkpoint, production integration incomplete

Worktree: `/home/rocq4lean/Rocq4All-uniform-parameters`, branch
`declaration-uniform-parameters`, based on `fully-annotated-syntax` at
`ead08ea79`. The initial certificate/selection foundation is committed as
`ac651fd38`. Do not edit other worktrees. Use `/opt/opam/rocq-dev/bin` on PATH
and this worktree's `template-rocq` on OCAMLPATH. No root `make all`, no
UntypedSafeChecker work, no admissions or new axioms, no evaluation fuel or
additional normalization/accessibility assumptions. No subagents authorized.

The user explicitly authorized refusing the phantom-hidden neutral application
counterexample. This is a deliberate stricter declaration policy; do not
claim it follows from the original positivity criterion. The latest instruction
is to finish the refactor; this checkpoint does NOT fulfill that instruction.

## Implemented and compiled

- Both ASTs store `ind_npars_rec`. Translation, staged signatures, finishing,
  mappings, native reification, JSON and quotation preserve it. Rocq quotation
  reads `mind_nparams_rec`. Lean imports use their uniform parameter count.
  Lean erasure deliberately canonicalizes the count to all Lean parameters.
- `on_inductive.onNparsRec` and the direct arity checker enforce the numeric
  bound. This alone is NOT semantic uniformity checking.
- Quotation regressions distinguish `(npars,npars_rec)=(2,1)` and `(1,1)`.
  JSON now requires `npars_rec`; its relation/codec/printer proofs and FORMAT.md
  were updated. The independent arena quoter sources were updated; the external
  arena pipeline was not rebuilt.
- Common certificates preserve exact abstraction output at a fixed prefix,
  support mutual members, and have proof-side maximal-selection and bounded
  search results. They do not establish replacement of all successful opening
  choices by one maximum.
- `constructor_uniform` certifies original sources in the pending arity
  environment. `uniform_comparison_positivity_criterion` pairs this with the
  existing constructor positivity judgment. It is NOT the production default.
- Positivity stability now requires equality of staged arity declarations for
  metadata finishing. The existing finishing theorem supplies this equality.
  `PCUICUniformPositivity.v` proves stability of the stronger criterion.
  `PCUICUniformDeclaration.v` upgrades checked declarations and whole
  environments when their actual constructors have source certificates.
- `TemplateUniformityPrimitives.v` extracts shared executable helpers from
  mixed executable/proof modules, which re-export them. This avoids one source
  of checker dependency cycles.
- `TemplateDeclarationUniformity.v` checks the recorded prefix for every
  mutual head. It uses genuine pending arities through `stage_arities` and
  `staged_split_run`; do NOT replace these by a completed declaration with
  empty constructor lists, since that exposes inappropriate elimination data.
  Reduction uses the shadow-preserving `staged_completed_view`. Parameter
  reversal explicitly uses `List.rev` (the Utils `rev` is a distinct function).
- Its raw soundness, semantic reflection, completed/staged reader contracts,
  and termination on typed sources compile. Existing kernel normalization
  resources are reused, not strengthened.
- `TemplateDeclarationUniformitySources.v` reconstructs/translates/types
  constructor sources at their actual mutual member indices.
- `TemplateDeclarationUniformityChecked.v` proves the executable setup matches
  those typed sources. `declaration_checked_constructor_sound` yields a
  constructor uniformity certificate; `declaration_checked_constructor_total`
  gives an execution result for a checked constructor.
- `TemplateDeclarationUniformityEnvironment.v` supplies an executable pass
  over completed environments and observation/totality composition lemmas.
  `with_declaration_uniformity` is an uninstalled wrapper, NOT an active public
  checker change.
- Executable tests cover mutual member bounds and proof-valued parameter
  conversion. Existing proof-level tests cover nonuniform prefixes, exact
  output preservation, mutual indices, selection, partial undefinedness, and
  the authorized phantom obstruction.

## Still required

1. Lift checked-constructor soundness/termination through translated mutual
   body/constructor lists and through completed environments. Existing tools:
   `All2_map_left_inv (map_option_Some ... ...)`, `All2_nth_error_Some` and its
   reverse, `All2_In`, the observation/totality composition lemmas, and
   `uniform_global_environment`.
2. Integrate validation in BOTH ordinary and nested public acceptance paths,
   including their domain, soundness, view/refinement and completeness APIs.
   Public entry points currently still use the original acceptance path.
   In particular, the phantom case is not yet refused end to end.
   Beware a dependency cycle: old typed-uniformity proof modules import
   `TemplateDirectKernelEnvironment`, while the new semantic bridge reuses
   them. Runtime primitives have been separated, but public proof/API layering
   still needs care. Do not silently reuse old definedness for a new partial
   validation pass.
3. Prove the required source-checker completeness before using a false result
   to refute existence of a certificate or to justify maximality. Current
   preferred-source checking is sound and terminating; that is not a
   completeness theorem. Existing `TemplateNestedPositivityTypedSimulation.v`,
   `TemplateNestedPositivityTypedCandidatesComplete.v`, and
   `PCUICPositivityDeterminism.v` provide relevant proof patterns.
4. Complete the stored-count opening refactor with a stated preservation
   argument. Existing opening search is unchanged. A certified lower bound
   does not automatically cap all successful old searches. Rocq can retain a
   conservative count after module substitution; do not assume quotation
   supplies a maximum for the stronger typed relation. Source-prefix shortening
   and fixed-prefix exact-output factorization alone do not prove that the
   maximum specialization preserves instantiated positivity.
5. Run affected checker, export and acceptance regressions after integration.
   Keep parameter lets, reducible later parameters, SProp opacity, mutual
   blocks, primitive projections, and nested capture checks.

## Verification at this checkpoint

Common, full PCUIC, Template source/plugin/quotation tests and Template-PCUIC
built during this work. Export built successfully again at the final checkpoint.
Targeted SafeChecker builds passed for all new declaration-uniformity modules,
source/reader/checked-constructor proofs, executable tests, direct arity and
assembly modules, and partial prefix-selection tests. The structural guard tests also passed
after assigning zero uniform parameters to the nonuniform AccN fixture.
Model fixture records and pipeline metadata copying were migrated; the model
and external arena suites were not rebuilt. Source coverage accounts
for 744 files (736 main, 3 additional local, 5 external). This is NOT a full
SafeChecker/whole-repository build.

The final assumption audit passed. The new constructor soundness/totality
proofs inherit existing primitive-operation specifications and proof irrelevance
from the reader/kernel libraries; no axiom or admission was added in this work.
The generic criterion stability/environment-upgrade results use only the existing
primitive types.

Useful logs: `/tmp/uniform-checked-build.log`,
`/tmp/uniform-declaration-upgrade.log`, `/tmp/uniform-final-safechecker.log`,
`/tmp/uniform-final-export.log`, `/tmp/uniform-stability-pcuic-full.log`.
