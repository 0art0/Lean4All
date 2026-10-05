# Development overview

The current normalization and comparison development is described in:

- [PLAN.md](PLAN.md): proved results and foundational assumptions.
- [COMPLETENESS_PLAN.md](COMPLETENESS_PLAN.md): the completeness theorem,
  observer proof, and transport consequences.
- [SOUNDNESS_COMPLETENESS_PLAN.md](SOUNDNESS_COMPLETENESS_PLAN.md): certified
  comparison soundness, completeness, and their scope.
- [deep-normalization.md](deep-normalization.md): computational and certified
  relations, proof erasure, comparison interfaces, and renaming.

Source comments describe contracts, local proof invariants, and the reasons
for semantic constraints. The public theorem signatures specify the required
assumptions.

## Template annotation recovery

[TemplateGlobalHeadCompleteness.v](safechecker/theories/TemplateGlobalHeadCompleteness.v)
proves executable recovery completeness for saturated inductive and constructor
heads, given completeness of their argument premises. The argument walk allows
convertible reconstructions and transports dependent domains through the two
substitution prefixes, including local definitions.

Bare inductive and constructor heads are complete with fuel at least two.
Their proofs use the existing annotation derivation and cover both eta
expansion and direct saturation of telescopes without assumptions.

[TemplateGlobalApplicationCompleteness.v](safechecker/theories/TemplateGlobalApplicationCompleteness.v)
proves that saturation agrees with applications of eta-expanded heads. Both
argument walks retain their inferred subjects; typed application congruence
aligns their caches, and annotated beta reduction identifies the completed
spine with the saturated node. The executable algorithm is unchanged.

`annotation_global_fragment_complete` proves completeness for variables,
sorts, constants, casts, products, lambdas, lets, inductive and constructor
heads, and arbitrary application spines throughout this recursive syntax.
The theorem also covers checking, sort and product exposure, inductive
exposure, and telescope arguments. Public inference and checking corollaries
provide success and conversion agreement for every sufficiently large fuel.
No independent Template typing or conversion theory is introduced, and the
normalization and conversion assumptions are unchanged.

Case analysis, projections, fixpoints, and cofixpoints remain outside this
syntax fragment's completeness theorem.

[TemplateCaseCompleteness.v](safechecker/theories/TemplateCaseCompleteness.v)
proves scrutinee head agreement, recovery of declaration caches, and branch
recovery with convertible bodies. For a fixed predicate, branch recovery has
a sufficient fuel bound derived from typing and recursive body completeness.
Predicate and branch contexts are transported across convertible parameters
and universe instances. `reconstructed_case_conversion` also transports the
dependent result type and derives agreement of the return sorts from return
conversion; it permits different parameters, indices, returns and scrutinees.

[TemplateCaseTyping.v](safechecker/theories/TemplateCaseTyping.v) derives
instantiated index and constructor contexts from declared telescope typing and
checked parameters, including parameter lets. Branch recovery uses these
constructor-context certificates directly.

Case inference constructs a PCUIC `type_Case` certificate from the checks made
during recovery. It retains the typings of parameters and exposed scrutinee
indices, checks them against the recovered telescope, and checks branch bodies
at their expected dependent types. The assembled case is not recursively
revalidated. Predicate contexts and expected branch types still use metadata
validation. Completing the general executable case theorem requires replacing
these remaining traversals with certificates for the predicate's scrutinee
binder and the motive's application to constructor indices and the constructor
node. Case analysis remains outside `annotation_global_fragment_complete`.
