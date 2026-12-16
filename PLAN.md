# Certified conversion and kernel: current status

## Assumptions

Certified comparison completeness uses:

| Assumption | Contract |
| --- | --- |
| `wf Σ` | The global environment is well formed. |
| `DeepNormalizationIn Σ` | A typed term has a certified normalization at a supplied sort of its type. |
| `DeepTypeCtorInjStatement Σ` | Related sorted weak-head normal types have constructor agreement. |
| `DeclarativeComparisonInjectivity Σ` | Declarative neutral injectivity and coinductive constructor injectivity. |

The guard checker and positivity criterion are class parameters, not assumptions.

## Proved results

- **Comparison**: soundness from `wf Σ`
  ([PCUICNormalSound](pcuic/theories/Conversion/PCUICNormalSound.v)) and
  completeness under the four assumptions
  ([PCUICNormalComparisonInduction](pcuic/theories/Conversion/PCUICNormalComparisonInduction.v)),
  via a fresh neutral observer `A -> Type₀` and application congruence.
- **Untyped one-context conversion** (`safechecker/theories/almost-untyped-template-checker/`): soundness
  (`untyped_checker_sound`) and termination/completeness (`untyped_complete`)
  with no remaining obligations. Not yet used by the kernel.
- **Executable kernel = nested kernel.** `run_template_nested_kernel_environment`
  (`TemplateNestedKernel.v`) is what `pipeline/checker.exe`, the arena
  adapter and the export roundtrip theorems run. It is generic in the
  executable positivity check (`TemplateNestedPositivityLinks.v`); the
  production link `TemplateNestedUniformPositivity.v` checks nested
  positivity and recorded uniform parameters for the completed block. Soundness: accepted
  runs give `wf` under `uniform_comparison_positivity_criterion (convSpec0
  typing)`. Completeness: environments well formed under that criterion and
  fixpoint-free with decreasing openings (`nested_env_fixfree`) are accepted.
  Termination of nested inspection is formal (LPO opening bound); definedness
  of the public run reduces to that of the base run.
- **Direct kernel** (`TemplateDirectKernelEnvironment.v`,
  `check_template_kernel_environment`): ordinary positivity plus the same
  per-declaration uniform check (`direct_uniform_inductive`); total, sound and
  complete. It is the refinement reference: every direct acceptance is a
  nested acceptance (`run_template_nested_preserves_direct_acceptance`).
  There is no Core/public split and no uniformity post-pass.
- **Positivity is abstract and checked on mutual blocks** (`PositivityCriterion`; production instance
  opt-in via `PCUICPositivityDefault`). Nested positivity refuses fixpoint
  unfolding inside opened containers, bounds openings by a well-founded path
  order, and enforces the `rc_notin` capture condition. Only the typed nested
  checker remains. The 15 PCUIC `typing` constructors are accepted by an
  extracted OCaml run (`tools/test-nested-positivity.py`) and have Rocq
  witnesses in `safechecker/theories/nested-checker/PCUICNativeTyping*PositivityTests.v`.
- **Universes**: persistent prepared models shared per declaration and across
  typed container reads, batched loop-checker enforcement, template
  inductives translated to polymorphic blocks gated by irrelevant variance.
- Both executable checkers use structural recursion checks on Lean input.
  Rocq self-checking retains its shape-only guard. The PCUIC set model uses
  `structural_guard_checker`.

## Open

- Normalization existence, `DeepTypeCtorInjStatement` and declarative injectivity.
- A typing certificate for the full executable Lean guard, including nested recursion.
- Universal termination of the nested run without the fixfree restriction
  is not claimed; refusals of non-fixfree blocks are incompleteness.
- Switching the kernel to the untyped conversion; lazy delta.

Details: `safechecker/theories/README.md`, `docs/abstract-positivity.md`,
`TO_REVIEW.md`.
