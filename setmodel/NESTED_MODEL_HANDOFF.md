# Nested inductive set model continuation plan

PCUIC now uses the mode-free conversion relation `convSpec0`. Historical
discussions of conversion modes below describe the earlier interface.

The general nested-inductive set model is **not finished**. The current
construction follows PLDI §3.1 and Appendix E: model the ordinary mutual
target first, then realize original containers at the completed main family.
Box/Tree, recursive Tree/List and Tree/Rose/Box now have constructive
realizations with constructor membership, branch computation and nested
induction, connected to actual compiler emissions. An explicit semantic
environment contract gives conditional source soundness/consistency; constructing
that contract for arbitrary nested sources remains open. This changes
the proposed interpretation of nested sources; it does not repair or identify
the old guarded nested least-prefixed-point interpretation.
The existing consistency theorem's `only_supported` fragment has not yet been
extended. See [README](README.md#nested-inductives-semantic-mutualization).

**Next plan (generalization):** see "Generalization plan (2026-11-08)"
below (milestones G0-G13). The spurious-occurrence classification fix
(G13 finding, part of G1) is done, commit 6fa4b6d8d. It lifts the restrictions of the finished
route-(B) fragment `mvp_env_okb`. R2 (`nested_annotations_faithful`), R3
(`nested_rigid_sources`) and the capture-route files are **not** part of
`mvp_env_okb` and not on its critical path (G0, done).
G1 (late fields, mk_pi), G2 (polymorphic containers) and G3 phase 1
(source fields depending on earlier fixed fields, `mvp_deps_okb`) are done;
G4 and G5 (uniform-parameter indexed containers) are done too. G6: the user
chose (B) then (A); step B1 (closed key arguments) is done, B2 was skipped
(B2b), and step (A) (lambda key arguments with Π-bound β-fields) is done
(see the G6 entry and RESUME HERE).

**Current plan:** see "Finishing plan (2026-11-07)" below (milestones M0-M7).
M0 and M1 are done: `only_supported_nested` (`SupportedNestedSpec.v`,
`SupportedNestedDec.v`), and the target theorems stated in
`NestedConsistency.v` under the single premise `nested_model_obligations`.

## Parameterized sets at every small argument

`ModelNestedPolynomialSets.v` constructs the parameter/self container
interpretation for arbitrary parameter sets, independently of any source
`env_model` or selected target specialization. It reuses the countable
finite-code bound from `ModelNestedRose`: all constructor tags and parameter
values lie in a small set closed under pairing, so encoded finite field lists
and the polynomial least fixed point are bounded. This uses the existing
universe specification, without a new choice or classical-membership premise.

`polynomial_set n templates A` is the universe comprehension guarded by
`A ∈ 𝕍 n` and the polynomial least-fixed-point predicate. Its exact membership
law retains the guard. It is small for **every** A, including invalid arguments:
`conditionally_small` proves this constructively using a conditional subset of
a singleton and replacement/union closure. At valid arguments it has the
constructor unfolding equation, induction and universe independence.
Covariance explicitly requires the larger parameter to be small. The old
counterexample to unrestricted covariance is not bypassed or weakened.

`completed_polynomial_set` identifies actual completed copied-family lookup
with this new set interpretation, using finite-target leastness and the
completed parameter's smallness. No modeled source declaration is required.
The actual-emission regression uses the four-constructor branching source,
including repeated self fields and parameter fields following recursion. It
constructs the ordinary target model by strict emission reading, then proves
the copy equality. Further regressions cover tag 3's four-field constructor
and emptiness when the parameter is the universe itself.

This supplies the parameterized sets needed by a future source semantic
environment, rather than only values at finitely selected compiled arguments.
It does not yet construct `realized_env_model` for arbitrary nested sources.
Composition of these parameterized interpretations through registered nested
recipes, source-environment fields, broader syntax and source consistency
extension remain open.

Validation: full rocq-dev build passes; **287 SetModel sources** have successful
source-matching artifacts, and **965 repository sources** are accounted for.
The assumption audit covers bounds, unconditional smallness, covariance with
its explicit smallness premise, unfolding/induction, target equality and the
actual-emission regression. No new axioms/admissions or disabled guard checking.

## Composed Rose/Box realization and an explicit soundness contract

`ModelNestedFinitePair.v` decomposes two families of an **actual** completed
finite target into their joint least fixed point, freezing all other families
at completed membership. The proof derives both directions from ordinary
constructor closure and target induction. `finite_pair_nested_main` gives the
nested fixed-point equation, and `finite_pair_at_completed` gives the copy
fixed point at completed main. These equations are derived, not supplied as
realization premises, and they allow mutual dependencies through the frozen
families.

`ModelNestedCompositionalRealizationTests.v` applies this to the actual
Tree/RoseTree/BoxRoseTree compiler output. The Rose algebra is a parameter leaf
or a node containing a tagged Box of a recursive Rose. Eliminating the Box
family proves that actual RoseTree membership is this nested fixed point at
completed Tree. General target smallness proves RoseTree belongs to its
universe; genuine nonrecursive original Box at RoseTree therefore satisfies
its parameter guard and equals BoxRoseTree. This is composition through
`Box self`, not another assumption of a source-Rose model or of covariance of
old guarded lookups.

The module derives Rose induction, the full nested Tree induction rule with a
Rose payload predicate, actual Rose constructor encodings and branch beta,
and node introduction from original Box membership. `emitted_rose_realization`
constructs the target model from `nft_outputs`/`nft_read_actual_output`. No
original Rose declaration/model or target model is assumed. The earlier
wellformed modeled environment and lawful universes/valuation remain explicit.
The Rose algebra equation is currently specialized to this emitted inventory;
it is not yet automatic semantic composition for every catalog recipe.

`ModelRealizedEnvironment.v` makes the soundness boundary explicit. Its
`realized_env_model Σ g` record retains the existing environment-model
obligations but takes a semantic environment `g` instead of fixing
`genv_of Σ.declarations`, and explicitly requires `genv_ok g`. Ordinary models
embed in it. `realized_sound_in` proves typing and conversion soundness using
the existing kernel fix-block checks. `realized_consistency` and
`realized_empty_inductive` are conditional on that complete semantic contract;
they do not assume `only_supported`, but also do not construct a realized
source model for arbitrary nested declarations.

`emitted_realized_environment` constructs the contract for a successfully read
ordinary target. `emitted_target_consistency` consequently proves consistency
of that target from actual emission reading and an ordinary modeled earlier
environment. This is **target consistency**, not consistency of arbitrary
nested source typing. The original public source-consistency theorem and its
`only_supported` restriction remain unchanged.

The central remaining obligation is to construct the explicit contract for
source environments, or prove a source typing translation. Such environments
must interpret earlier parameterized nested containers at all valid arguments,
not just the finite specializations in one compiled target. Automatic semantic
composition for every catalog, broader dependent/captured/indexed syntax and
general eliminator translation remain open. The new conditional soundness
interface records these obligations rather than hiding them in an assumed
source model.

Validation: full rocq-dev build passes; **285 SetModel sources** have successful
source-matching artifacts and **963 repository sources** are accounted for.
The assumption audit covers pair decomposition, Rose/Box composition and
induction/computation, explicit-environment soundness, conditional consistency
and consistency of targets constructed from emissions. No new axioms,
admissions, classical-membership premise or disabled guard checking.

## General parameter/self container realization

`ModelNestedPolynomialRealization.v` generalizes the List correspondence to
any finite constructor inventory whose fields are the uniform parameter or a
direct self reference. These are the paper/artifact's positive-parameter and
direct-inductive view cases. There is no fixed constructor count, field count
or required order: repeated recursive fields and parameters after recursive
fields are supported.

`polynomial_source_shape` records **syntactic metadata**, not a semantic
correspondence premise. The source is singleton and monomorphic, has one Type0
assumption parameter, a nonpropositional result sort, and constructors whose
argument contexts are exactly the parameter/self templates with no result
indices. The record retains binder names and field sorts; recursive fields use
the unchanged parameter at the appropriate de Bruijn depth. Ordinary source
`env_model` provides constructor equations and induction. Telescope/field
membership equivalence and the shifting lemma derive a generic recursive
hypothesis for every self-field. These yield `polynomial_original_fixed_point`:
for a small actual parameter, original lookup is the template algebra's least
fixed point. No source fixed-point equation or source covariance hypothesis is
assumed.

On the target side, `polynomial_copy_shape` is an equality between actual
finite constructor-field metadata and the translated parameter/self templates.
`completed_polynomial_copy` uses selected-family leastness to freeze the
parameter family at its completed interpretation. The parameter and copy
indices must differ, as they do for the fresh copies in the tested compiler
outputs. `completed_polynomial_equivalence` then derives actual copy/source
set equality; parameter smallness comes from the ordinary target model.
`polynomial_constructor_coherence` and `polynomial_branch_coherence` preserve
actual constructors and case decoding under the shared tag/field encoding.
Case coherence covers valid source constructor indices and the reversed local
branch-context order.

`read_polynomial_realization` starts from successful strict reading of actual
emissions. It constructs the target model and bound internally. Its semantic
input is only a wellformed modeled **earlier ordinary source** environment,
with freshness, lawful universes/valuation, and the syntactic source/copy-shape
equations. It assumes neither a target model nor a copy realization equation.

`ModelNestedPolynomialRealizationTests.v` recovers List equality through the
generic theorem and adds a four-constructor source with field patterns
`[]`, `[parameter]`, `[self;self]`, and
`[parameter;self;parameter;self]`. The automatic environment catalog opens this
source, actual numbering/compiler calls emit its target, the strict reader
checks that output, and the general theorem proves source/copy equality.
Constructor order, tags, repeated fields and their positions are preserved.

Remaining boundaries: the syntax-shape equations still need to be connected
uniformly to every supported extracted catalog entry. Composition through
nested source recipes such as `Box self`, staged realization of earlier nested
containers, higher-arity/dependent/captured/indexed/nonuniform sources, and
general source typing/eliminator transport and consistency extension remain
unfinished. This does not identify the old guarded nested interpretation with
the mutual model and does not change production acceptance or `only_supported`.
The existing Box/List nested-induction results remain available; a general
eliminator translation is not claimed by the new constructor/case lemmas.

Validation: full rocq-dev build passes, **282 SetModel sources** have successful
source-matching artifacts, and **960 repository sources** are accounted for.
The assumption audit covers source and target leastness, telescope/recursive
hypothesis transport, equality, constructor/case coherence, and the entry point
from actual emissions. No new axioms, admissions, classical-membership premises
or disabled guard checking were introduced.

## Actual finite algebras and recursive List realization

`ModelNestedFiniteAlgebra.v` derives the constructor algebra of **actual**
completed finite-target lookup from its ordinary `env_model`. The algebra
retains each local constructor tag and the ordered field values. Telescope
satisfaction is equivalent to a family-membership certificate for those fields;
the target's `em_rec` supplies the corresponding recursive hypotheses. Thus
`finite_completed_fixed_point` proves least-fixed-point membership without an
assumed target realization equation. Ordinary and strong induction, constructor
introduction/unfolding, and emptiness for absent/constructor-free families are
also derived.

`finite_completed_selected` freezes any unselected families at completed
membership and proves that the selected copies are still the least fixed point
of their constructor algebra. Selection may cut a genuine mutual dependency
cycle. This is the paper's completed-main construction for an arbitrary subset
of the finite family inventory, not a covariance assertion about original
containers evaluated at provisional main candidates.

`ModelNestedMutualListTests.v` uses the **actual emitted** Tree/List target:
Tree has a List-taking node, and List has nil plus a Tree/List-taking cons.
Selecting only List gives precisely the ordinary nil/cons fixed point at
completed Tree. The original, ordinary parameterized List has the same fixed
point: its constructor equations establish closure when the parameter is
small, and its own modeled induction establishes leastness. Completed Tree
smallness comes from the general target backend. Consequently the specialized
copy equals original List applied to completed Tree.

The final `emitted_list_realization` theorem constructs the target model from
`nft_list_outputs` and `nft_read_list_output`. Its inputs are a wellformed modeled
earlier environment declaring the ordinary source List, a fresh target name,
lawful monomorphic universes and a lawful valuation. It assumes neither a model
of the new nested Tree nor a target model/copy fixed-point equation. Matching
constructor tags and field encodings make the source/copy conversions identity
functions in this example; the source's one type parameter is removed before
encoding constructor fields.

The same module proves actual source/copy constructor and branch coherence,
realized node membership and branch beta, a ground node over nil, and the
nested induction rule. The latter uses `realized_lists` over the subset of
Tree payloads satisfying the induction predicate, matching the List `All`
condition. It is a semantic induction theorem, not a mechanized general
translation of arbitrary eliminator terms.

Remaining work is automatic copy/source correspondence for every extracted
catalog, staged realization of earlier **nested** source containers, broader
dependent/higher-arity/captured/indexed syntax, source typing/elimination
transport and consistency extension. The ordinary List source model used here
is not an assumption that the old guarded nested interpretation is correct.
Production acceptance and `only_supported` remain unchanged.

Validation: full rocq-dev build passes; **280 SetModel modules** have successful
source-matching artifacts, and **958 repository sources** are accounted for.
The assumption audit includes finite leastness/selection, original and copied
List fixed points, literal equivalence, constructor/case coherence, nested
induction and the entry point from actual emissions. No new axioms, admissions
or disabled guard checking were introduced.

## General ordinary-target backend for actual catalog emissions

`NestedFiniteTarget.v` now proves ordinary constructor typing and full
`on_inductive` checking for any finite block in the current target fragment:
monomorphic `Sort.type0` families without parameters or indices, and relevant
assumption fields that directly reference families in the same block. Its
admission condition checks both family-index bounds and binder relevance.
Supported/plain booleans are derived structurally. Family numbers are retained;
the backend treats all entries as members of the one mutual block and leaves
original/copy provenance with the preceding catalog/numbering certificates.

`NestedFiniteTargetReading.v` reads the actual constructor terms into this
backend. It checks empty instances/argument lists, correct result-family
indices, relevant field binders, and exact equality with canonical constructor
syntax, including both product-sort annotations. The metadata theorem preserves
all constructor types. `read_finite_emissions` additionally checks the supplied
family/constructor labels against every output, preserving their order and
multiplicity: `None`, missing families and constructor-count mismatches fail;
they are never flattened away. Its soundness theorem recovers both labels and
all successful emitted term lists from the generated declaration.

`ModelNestedFiniteTarget.v` derives target wf and `env_model` directly from a
successful reader result, a wellformed modeled base, freshness, and lawful
monomorphic universes. Clients need no target-specific constructor-typing,
supportedness or target-model assumptions. `finite_completed_family_small`
then obtains universe membership of every completed family from the ordinary
model, including families with no constructors. This supplies the completed
target bounds needed before original-container instantiation.

`NestedFiniteTargetTests.v` feeds actual automatic Rose/Box catalog emissions
and recursive List emissions through this path, including emission of the
original family's field. The assembled blocks equal the earlier three-family
Rose/Box and two-family Tree/List metadata exactly. `ModelNestedFiniteTargetTests.v`
models both blocks through the general backend, without using their earlier
handwritten checking proofs. Regressions reject missing emissions, mismatched
constructor counts, wrong/foreign family references, nonempty instances,
residual arguments, wrong sort annotations, irrelevant Type fields and lets.

This establishes a **target** backend following the paper's positivity and
mutual-first direction. Reader failure is not a change to production source
acceptance. Successful reading for every accepted source has not been proved;
higher universes, parameters, captures, indices, function/constant fields and
constructor lets are outside this backend. Generic copy/original-container
equivalence, source typing/elimination transport, earlier nested environment
realization and consistency extension still remain. The generic completed-copy
bridge's original-container equation is not discharged by target checking alone.

Validation: full rocq-dev build passes; **278 SetModel modules** have successful
source-matching artifacts, and **956 repository sources** are accounted for.
The assumption audit covers generic checking/support, exact reading, actual
emission regressions, model extension and completed-family smallness. No new
axioms, admissions or disabled guard checking were introduced.

## Mutual-first realization and the repaired Box/Tree example

The paper's Appendix E and the companion `RoseTree.v` construct conversions
between a specialized copy and the original container instantiated at the
**completed mutual type**. They do not require agreement with the previous
nested interpretation evaluated at every provisional main candidate.
Reference artifact: `thomas-lamiaux/nested-eliminators`, commit
`a911c18e1a17af81eeed15feffcabf786d20c9fa`.

* `NestedFixedPoint.mutual_container_at_completed_main` proves that the copy
  component of a jointly monotone mutual least fixed point is the least fixed
  point of the container operator at the completed main component. Its proof
  uses the mixed pair `(completed main, container lfp at completed main)`;
  no old guarded nested operator is used.
* `ModelNestedCompletedMutual.v` lifts that result to realized Main/Copy sets.
  It identifies a copy with an original container when their membership
  equations agree at completed Main, and transfers Copy's universe bound.
  The original-container equation is an explicit remaining premise of this
  general theorem, not silently inferred from syntactic exposure.
* `ModelNestedMutualRealization.v` proves smallness of **every completed
  informative family** in an ordinary `env_model`, from `em_ind`, `em_small`,
  lawful valuations and parameter fitting. It also supplies modeled/direct
  unary-container membership, payload bounds, equality and branch computation.
  The unary conversions are identity maps because these particular source and
  copy representations have identical tags and fields. This is not asserted
  for arbitrary indexed/captured copies.
* `NestedMutualBoxTests.v` assembles and fully checks the ordinary target
  `TreeM := leafM | nodeM : BoxTreeM -> TreeM` and
  `BoxTreeM := wrapM : TreeM -> BoxTreeM`, including supported/plain membership.
* `ModelNestedMutualBoxTests.v` derives target wf and `env_model` from an
  ordinary modeled base. For an environment containing that target it proves
  `TreeM ∈ U` and `BoxTreeM ≡ Box TreeM`, where the latter Box is the actual
  original nonrecursive `ind_of`, with its parameter guard discharged by
  completed Tree smallness. It defines realized constructors, proves membership
  of `node (wrap leaf)`, actual branch beta equations, simultaneous induction,
  and the nested-style induction rule. Its assumptions are the ordinary target
  model/wf/declaration and lawful valuation, not a model of the old nested
  source. Both unary-payload and general completed-family bounds are exercised.
* `ModelNestedMutualGuardRepairTests.v` proves that the **same encoded value**
  `Old.guard_inhabited_node` excluded by the old interpretation belongs to the
  completed mutual Tree. New membership is constructive. Only the comparison's
  old-exclusion conjunct uses the previously explicit classical membership
  hypothesis. The negative regression is preserved unchanged.

The finite target backend above now models successfully read catalog output.
Remaining work is general source realization and transport of constructors,
elimination and computation. Earlier nested
containers must themselves be realized in the new environment, rather than
reusing their obstructed old interpretation. `env_model` currently fixes
`genv_of` and its raw constructor equations; the general source translation
must establish the appropriate semantic interface or translate typing through
the target. Dependent indices/captures, higher-arity/nonuniform sources, and
full consistency extension remain open. The concrete Box result does not
claim these general obligations are solved. No checker acceptance changed.

Validation for this milestone: full rocq-dev SetModel build passes with the
local template plugin path. All **273 SetModel modules** have successful
source-matching artifacts; **951 repository sources** are accounted for.
The assumption audit covers completed-copy equivalence, general family
smallness, ordinary target model extension, constructors, branch computation,
mutual/nested induction and the old/new comparison. No new axioms, admissions
or disabled guard checking were introduced. The old-exclusion comparison
keeps its explicit classical-membership premise; the new realization does not
need it.

## Blocking semantic counterexample: universe guards and unrestricted candidates

`ModelNestedUniverseGuardTests.v` proves a substantive obstruction to the
previous plan. The existing global interpretation cannot simply be identified
with the finite mutual interpretation for nested sources. This is a false
statement for the current semantics, not just an unproved correspondence.

The example is Rocq-accepted:

```rocq
Inductive GuardBox (A : Type) := wrap : A -> GuardBox A.
Inductive GuardTree := leaf : GuardTree | node : GuardBox GuardTree -> GuardTree.
Definition inhabited_node := node (wrap GuardTree leaf).
```

The file also assembles the corresponding annotated source metadata. Let
`U` be the parameter universe. Global Box lookup includes `pars_fit`, hence
requires its actual `A` to satisfy **`A ∈ U`**. Recursive candidates are only
cut down by `fib` to **subsets of `U`**. These are different conditions.

* `universe_not_member_itself` proves `U ∉ U` constructively by separation.
* `actual_box_not_covariant_on_bounded_candidates` proves that actual global
  Box lookup is not covariant on all subsets of U: `{∅}` is small and its
  wrapped empty value exists, whereas Box U has no members.
* `actual_nested_block_not_monotone` lifts this to the actual `blockΨ` for
  GuardTree, over its genuine preceding Box environment. The witnesses are
  valuation-invariant families, ordered by inclusion; their fibres are
  respectively `{∅}` and U. The node admitted at the smaller candidate is
  absent at the larger one. No classical assumption is used here.
* Under an **explicit classical membership hypothesis** (available in
  `IZFU_EM`), `actual_nested_lfp_loses_inhabited_node` and
  `actual_nested_global_loses_inhabited_node` prove that `block_lfp` and actual
  `ind_of` exclude the constructor-coded value of `node (wrap leaf)`.

For the last result, choose the invariant candidate excluding exactly that
node value. Its bounded fibre is `U \ {node_value}`. It cannot belong to U:
otherwise adjoining the small singleton would make U a member of itself.
Thus the Box guard disables all node fields at that candidate. Only leaf
values survive, so the candidate is prefixed and excludes the chosen node.
The intersection defining `block_lfp` consequently excludes it too.

The earlier extracted-operator equivalences remain correct: they transport
this same intersection of prefixed candidates. The extensional predicate
bridge deliberately did not prove unfolding for nonmonotone operators.
The compiler/covariance results for the **ordinary mutual target** also remain
correct. What fails is the intended identification of that target with this
unmodified nested-source global interpretation.

`guard_tree_outside_supported_fragment` computes that this source fails
`plain_declb`. The established `only_supported` consistency theorems are not
contradicted or extended. Reader/checker acceptance has not been changed.

The repair now follows the paper's mutual-first direction described above:
construct the ordinary mutual target, then original-container equivalences
at completed target families. The Box/Tree regression is repaired this way.
There is no attempt to add monotonicity to the old `blockΨ` or to identify the
new interpretation with its least-prefixed-point intersection. The prior
small-bound-before-candidates proposal is no longer the chosen construction.

Validation: full rocq-dev SetModel build passes; 268 source-matching SetModel
artifacts, 946 repository sources accounted for. Assumption audit covers the
constructive monotonicity counterexample and the explicitly classical
least-prefixed-point/global counterexample. No new axioms, admissions or
changes to production acceptance are introduced.

## Extracted operators and actual recursive lookup

`ModelNestedExtractedFixedPoint` now lifts source extraction through **every
candidate** of the actual recursive block operator. For a singleton source
with one assumption parameter, successful template extraction gives
`extracted_recursive_step_exact`: the extracted observation step equals
`blockΨ`, including parameter satisfaction, projection guards, and bounded
candidate fibres. Empty actual lists and missing body indices remain false.
The result preserves the original parameter/index family; it does not yet
split it into the compiler's finite family indices.

`extracted_recursive_fixed_point` transports the intersection over invariant
closed candidates. `ModelNestedInvariantFixedPoint` now also has
`invariant_family_predicate_extensional_lfp`: preservation of valuation
invariance and candidate extensionality suffice for exact transport to an
ordinary predicate `nested_lfp`. No monotonicity premise is needed for that
equality of least-prefixed-point definitions; it asserts no unfolding equation
for an arbitrary nonmonotone operator. Candidate extensionality follows from
pointwise equality of the actual bounded `gV` environments.

`extracted_predicate_global_lookup` connects actual recursive `ind_of` to this
extracted predicate fixed point, retaining the explicit `bbnd` guard and the
substituted universe valuation. It needs `genv_ok` for valuation invariance,
not a pre-existing nested-source model or conversion soundness. Regressions
instantiate the entire lookup theorem for both List and Rose (`Box self`).

The decisive remaining step is simultaneous specialization of this
parameter-indexed observation operator to the finite emitted mutual operator,
including earlier-container lookup correspondence. General generated typing,
smallness/bounds, dependent captures and model/consistency extension remain
open. The new theorem is a source-operator bridge, not the completed mutual
encoding or an extension of production acceptance.

Validation for this step: full SetModel build, source-matching artifact audit,
and assumption audit of the operator, predicate bridge and both global lookup
regressions; 267 SetModel modules and 945 repository sources. No new axioms,
admissions or disabled guard checking.

## Automatic catalog, compiled covariance, and source membership

`NestedEnvironmentCatalog` now constructs the catalog from the environment and
the supplied recorded-count table. It checks ordinary metadata and calls the
source reader; clients no longer provide declaration metadata proofs or
handwritten operator stages for this fragment. The structurally recursive
builder visits the declaration-name suffix first and closes each new operator
over that earlier catalog. This follows the paper's earlier-declaration
specialization argument with guard checking enabled. Direct self calls remain
shared active heads. Registered-recipe dependencies are proved to belong to
the supplied suffix; successful lookups are proved to obey the recorded count.
The reader is still partial: singleton, one-parameter, empty abstract universe
instance, universe-closed annotations, no indices, and parameter/self/unary
nested source fields. Unsupported declarations are absent from this catalog,
not rejected by production checking.

`NestedCompositionalShape` strengthens the previous exposure diagnostic:
registered catalog applications ending at nullary active heads produce only
nullary recursive/active fields and unary openings whose constructors have
that same property. `NestedCatalogShape` derives this for the automatic
catalog. `NestedCatalogCompilation` transports the property through numbering,
all descendant-copy inventories, and the actual constructor emitter. Its
compilation theorem explicitly requires empty lexical capture prefixes and
call records with selected prefix one and empty capture masks. It proves
those conditions for the corresponding finite table/binding constructors;
it does not prove arbitrary dependent capture plans can be replaced by empty
ones. The Rose pipeline verifies the conditions and derives its emitted shape
from the general theorem.

`ModelNestedCatalogCompilation` derives relational joint positivity from this
shape, with the finite active-head list collected from emitted fields. It then
proves observation covariance and actual `blockΨ` monotonicity. These proofs do
not ask the joint positivity checker to approve emitted syntax. The model
regression uses the actual automatic-catalog emission and reuses the previously
fully checked three-family target. General automatic target typing is still
an obligation beyond the shape and covariance theorems.

`ModelNestedSourceExtraction` now connects the original source to extracted
templates semantically. Literal reuse of the parameter in this reader permits
structural interpretation/observation proofs. The resulting
`structural_extracted_constructor_fits`, `extracted_constructor_values`, and
`extracted_container_membership` preserve supplied fields, constructor tags,
and result-index equations, using ordinary source scope and `genv_ok`. They do
not assume conversion soundness, source typing, or that the nested source
already has a model. `ModelNestedSourceExtractionTests` instantiates actual
Rose membership and its node fields.

**This is not yet the complete nested model.** The last membership equivalence
uses a fresh-marker alias of the original container. It is not an equivalence
between the original global interpretation and the finite mutual target's
least fixed point. The remaining central theorem must compose these source
observations with simultaneous specialization, account for global lookup's
universe guards, establish the finite target's bounds and typing, and then
extend `env_model` and consistency. Broader dependent/higher-arity/nonuniform
sources and capture/index reconstruction are also outside the current reader.
The production acceptance criterion and `only_supported` boundary are unchanged.

Regressions cover automatic Box/Rose discovery, missing registrations, reversed
(forward-dependent) declaration order, recorded zero and mismatched counts,
original Rose Tree reopening, arbitrary-depth Rose towers, all-copy shape,
actual emission, source membership, and compiled covariance. Full build:
265 SetModel modules, 943 registered repository sources. Source-matching
artifact and assumption audits pass; no new axioms, admissions, or disabled
guard checking. Logs: `/tmp/catalog-full.log` and
`/tmp/catalog-completion-assumptions.log`.

## Extracting compositional certificates from original sources

`NestedSourceExtraction` now reads the original, parameter-let-expanded
`nested_constructor_source` of each constructor. This follows the paper's
structural-view distinction and the artifact's separation of parameter,
direct-recursive and nested arguments. The reader preserves constructor binder
and sort annotations, checks the parameter's de Bruijn index under preceding
fields, requires self calls to pass that unchanged parameter, and consults the
supplied recorded-count table for nested applications. It does not recover a
larger uniform prefix. `read_compositional_source` also takes the selected
uniform count explicitly and returns `None` for zero or counts above one.

`read_source_recipe_sound` and `read_source_constructor_sound` recover exact
original syntax and exclusion of the source block from foreign recipe heads.
`source_constructor_abstraction` derives reduction-based source abstraction for
every marker. The substitution and universe-closure lemmas then derive the
exact instantiated constructor equation for every actual. Consequently
`read_source_templates_certificates` supplies the whole `All2` source-certificate
field, without a client-written proof for each constructor. The optional
`read_compositional_source` packages the computed templates and these proofs
into the existing source record, given the declaration/arity/parameter metadata.

This extractor currently covers a singleton source with one parameter, abstract
universe instance `[]`, universe-closed source annotations, and no result
indices. Fields are parameter, direct self, or unary nested applications of
those recipes. Constructor lets, general constant fields, function fields,
higher-arity actuals and dependent/ indexed telescopes are outside this reader.
Parameter lets are processed by the existing source operation. `None` reports
an unsupported reader shape; it is not a production positivity rejection.
The theorem constructs reduction-abstraction certificates, not a new theorem
extracting typed-comparison certificates from every checked block.

The Rose regression now uses extracted constructor certificates in place of its
handwritten abstraction/substitution proofs. `NestedSourceExtractionTests`
computes Box, List and Rose views; builds optional List/Rose sources without
supplied constructor templates; and checks changed self parameters, negative
fields, missing nested registrations, other mutual heads, result indices and
recorded zero. Actual opening, numbering and emission from the extracted Rose
source equal the previously checked three-family output.
`ModelNestedCompositionalOpeningTests.extracted_emitted_covariant` transports
covariance along that emission equality.

The automatic catalog above now derives metadata and stages for this fragment.
Still open: extending the view grammar and source certificates beyond it, and
general capture/bounds and whole-block source/model correspondence. The
production checker and consistency boundary are unchanged.

Validation: full SetModel build, 256 source-matching compiled modules, 934
registered repository sources. Assumption audits cover extraction soundness,
source abstraction, substitution, packaged certificates, actual emission and
covariance; no new axioms, admissions or disabled guard checking.

## Composing earlier containers with recursive source templates

`NestedCompositionalOpening` now retains source fields such as `Box self`.
It follows the artifact's `arg_is_nested`/`specialize_argument` cases: source
recipes distinguish parameter fields, direct self references, and nested
applications. A new source operator closes over an explicit catalog of earlier
certified operators. Direct self references stay active; constructor fields
share one fresh family. Parameter continuations carry extended lexical heads
and binder depths, with source-term lifting and context transport proved.

`certified_container_operator` separates executable expansion from its generic
source-expansion proof. `polynomial_operator` imports the previous Box/List
certificates. `compositional_parameter_source` records declared metadata,
source abstractions and exact instantiated-constructor equations for multiple
constructors containing nested recipes. `compositional_operator` builds an
operator using the earlier catalog. Thus the catalog can be assembled in
several finite stages; source templates need not all be polynomial.

The execution is guarded: source recipes recurse on their finite syntax,
operators close over previously supplied operators, and
`open_compositional_view` recurses on the structured actual. No pass count,
fuel, or disabled guard checking is used. This is explicit staged construction,
not yet automatic staged-catalog extraction or an environment-rank theorem
for every checked source. The reader above derives source certificates for
the current monomorphic fragment. The present interface is for owner-closed reopening, one recorded
uniform parameter, no residual indices, and parameter/self/nested fields.
The original generic opening handles owner-recursive actuals before this pass.

`compositional_operator_exposes` derives the existing hidden-active-name
inspection from registration of every nested recipe and exposure guarantees
for the earlier operators. `open_compositional_view_exposed` covers registered
unary nested actual views ending in a listed active head. These are sufficient
structural conditions, not new production checks or general joint-positivity,
capture-admissibility, or semantic-bounds certificates. Unregistered recipes
remain source-preserving closed leaves and are outside the exposure theorem.

`NestedCompositionalOpeningTests` builds Box first and Rose over Box, using
Rose's actual source abstraction for its `Box self` constructor. The provider
reopens the original certified `Rose Tree` expansion and reproduces the earlier
two-pass result in one revisit. For every depth `n`, Rose towers over an active
head expose every nested field and allocate exactly `2*n` copies. Numbering
reuses the pre-existing outer family; actual Rose/Box emission equals the
previously fully checked three-family target. Recorded prefix zero stays zero.
`ModelNestedCompositionalOpeningTests.compositional_emitted_covariant` transports
the existing observation covariance along this exact emission equality.

Still open: extracting the staged catalogs and source views from arbitrary
checked declarations, higher-arity parameters and dependent source telescopes,
indices/nonuniform parameters, general capture/bounds and source/model
correspondence. Production acceptance and the consistency boundary are unchanged.

Validation: full SetModel build, 254 source-matching compiled modules, 932
registered repository sources. Assumption audits cover source preservation,
staged exposure, arbitrary-depth allocation, original-source reopening, actual
emission and covariance; no new axioms, admissions or disabled guard checking.

## Direct recursive sources and finite polynomial specialization

`NestedPolynomialOpening` extends the structured-view consumer beyond unary
wrappers. It follows the artifact's distinction between `arg_is_sp_uparam`
and `arg_is_ind`: parameter fields recursively specialize their actual view;
self-recursive fields refer to the already allocated active family. Multiple
constructors share that family. The current source interface covers singleton,
unindexed declarations with one recorded uniform parameter, and constructor
fields that are either that parameter or the fully specialized self family.
That interface alone does not cover `Box self`; the compositional layer above does.

`polynomial_parameter_source` records declared metadata, constructor templates,
source abstractions and exact instantiated-constructor equations. The execution
traverses the actual's structured view, leaving self references active, so its
termination is accepted by ordinary guard checking. `open_polynomial_view_checked`
preserves generic source-expansion evidence. Lifting across preceding fields
is explicit and proved; constructor sort annotations are retained exactly.
`polynomial_view_reopening` connects the parser/provider to the existing pass.

`open_polynomial_view_copies` proves an exact allocation formula. A recognized
source contributes one copy, plus the actual's expansion count multiplied by
the total number of parameter fields across its constructors. Self fields
contribute no further copies. This also accounts for duplication of actual
expansions, rather than assuming all sources have a single parameter field.
`polynomial_of_unary` embeds the earlier wrapper certificates into this engine.

`NestedPolynomialOpeningTests` constructs a declared List source and its
abstraction certificates: `nil` and `cons` share one copy, and `cons`'s tail
references that copy. The parser reopens the previously closed occurrence.
For every depth `n`, nested List towers over an active head are fully exposed
and allocate exactly `n` copies. Additional regressions exercise a parameter
field following a recursive field, binder lifting, recorded-prefix zero, and
compatibility with the earlier Box/Rose pass. Actual numbering and emission
match the List body of the fully checked `nmd_rose` Tree/List block.
`ModelNestedPolynomialOpeningTests` proves covariance of these actual emitted
observations; the included existing `rose_block_operator_monotone` covers the
corresponding block operator.

The catalog remains explicit. Source-schema extraction for arbitrary checked
containers, arbitrary dependent source fields, general indices/nonuniform parameters,
capture independence, bounds and source/model correspondence remain open.
No general positivity or capture-admissibility claim follows from the scope
transport lemmas. The old production entry point and consistency boundary
remain unchanged.

Validation: full SetModel build, 251 source-matching compiled modules, 929
registered repository sources. Assumption audits cover source preservation,
allocation, arbitrary-depth exposure, wrapper compatibility, actual emission
and covariance; no new axioms, admissions or disabled guard checking.

## Structured parameter views and terminating wrapper opening

The next step follows the artifact's `argument`, `sub_uparam`, and
`specialize_argument` definitions more closely. Reference version:
[`nested-eliminators` commit a911c18e](https://github.com/thomas-lamiaux/nested-eliminators/tree/a911c18e1a17af81eeed15feffcabf786d20c9fa/formalization),
especially `Positivity_condition.v` and `Nested_to_mutual.v`.

`NestedParameterViews` separates structured actual parameters from their
reified annotated terms. Nested applications retain their recorded uniform
count, structured prefix actuals, and residual arguments. Substituting a
parameter inserts its lifted view, rather than converting it to an opaque
constant. Products, annotated lambdas/applications and lets preserve binder
depths. Separate constructor views retain field types as positive-position
views, with constructor lets and exact product-sort accumulation.

Reification theorems prove exact agreement with ordinary AST lifting,
substitution, universe substitution, parsing, `nested_uniform_instance`, and
`nested_generic_constructor_instance`. The constructor-instance theorem
includes the residual parameter telescope and its definitions. These are
syntax-transport results; the views do not themselves establish the paper's
positivity/independence conditions. Higher-arity beta reduction remains a
separate certified operation.

`NestedParameterViewOpening` supplies an executable consumer for certified
unary wrappers. Its source record contains declared metadata, the recorded
prefix (exactly one in this interface), source abstraction, and an exact
instantiated-constructor equation. The opening recursively processes the
structured actual under a proved fresh marker. Both execution and source
preservation use guarded structural recursion on the actual view, with no
caller-supplied pass count. The source catalog is still an explicit argument;
the general library does not infer source records from arbitrary declarations.
Unrecognized forms retain the previous source-preserving refinement.

`NestedParameterViewsTests` derives the Box source record from the existing
declaration/abstraction metadata and supplies its catalog. One revisit of the
Rose expansion equals the previous two passes. Actual numbering/emission
matches the checked three-family target; `parameter_view_emitted_covariant`
in `ModelNestedRepeatedSpecializationTests` connects that emitted output to
the existing covariance result. The tests also cover parameter lets, lifted
captures under lambdas, nonuniform residual arguments and refusal to reopen a
Box occurrence recorded with zero uniform parameters. For arbitrary `n`,
`npvt_tower_exposed` and `npvt_tower_copies` prove that an `n`-deep Box tower over
an active head is fully exposed and produces exactly `n` copies.

Remaining: derive catalogs and structured positivity evidence for arbitrary
checked containers. The direct recursive/multiple-constructor subclass above
now has an executable specialization; general completion is still open. The paper's
capture independence, general bounds and source/model correspondence still
need discharge. This step proves termination for the wrapper procedure, not
for arbitrary repeated nested-container specialization. Production acceptance
and the `only_supported` consistency boundary are unchanged.

Validation: full SetModel build passes with 248 source-matching compiled
modules; all 926 repository sources are registered. Assumption audits cover
view transport, source opening, the wrapper-depth theorems, target-emission
agreement and covariance, with only existing primitive/model dependencies.

## Repeated specialization following PLDI 2026 §3.1

The chosen route is repeated source-guided specialization, as described on
paper pages 244:13–16. `NestedRepeatedSpecialization` adds a structurally
recursive pass over expansion views. A `generic_reopening` supplies an
executable view transformation and a proof that each replacement expands the
same source in its original lexical context. The pass revisits already opened
constructors, preserves their source abstraction and recorded uniform count,
and permits additional copies. Newly opened children are visited on the next
pass. Syntax computation is separate from proof transport; no guard checking
is disabled and no axiom or admission is used.

`generic_specialize_passes` composes a specified finite number of passes.
`generic_number_specialized_block` feeds the resulting source certificates to
numbering. `NestedGenericNumbering.generic_number_expanded_sources` now exposes
that shared numbering entry point; the previous `generic_number_block` API
and production checker acceptance are preserved. The new API currently takes
a source-certified reopening provider and a pass count: it does **not** yet
construct a provider or a sufficient terminating schedule for arbitrary
checked declarations. `nested_active_field_exposed` is an inspection of
hidden active names, not a new production acceptance condition or a theorem
about capture admissibility, source typing, or joint positivity.

The Box/Rose/Tree obstruction below now has a complete finite specialization
regression in `NestedRepeatedSpecializationTests`:

- `nrs_initial_checked` derives the initial Rose opening from declared source
  metadata, including the node abstraction `Box(marker) -> marker`.
- `nrs_reopen` recognizes the declared unary Box and derives its opening using
  its source constructor, the recorded count 1 and a proved fresh marker.
- The first revisit creates the Box copy. The second exposes its payload as
  an active reference to the existing Rose copy. There remain exactly two
  copies; the active-name inspection succeeds.
- Actual numbering and constructor emission produce `Tree -> RoseTree`,
  `BoxRoseTree -> RoseTree`, and `RoseTree -> BoxRoseTree`. The fixture supplies
  the two one-parameter call records and empty capture prefixes explicitly;
  it does not claim a new general capture-planning theorem.
- `nrs_assembled_matches_emission` identifies these constructor types with
  the generated target metadata. `NestedRepeatedCheckingTests` proves full
  `on_inductive` checking and supported/plain membership for that target.
- `ModelNestedRepeatedSpecializationTests` proves covariance of the actual
  emitted observations and the actual three-family `blockΨ`, with no
  foreign-container variance premise.

This resolves the concrete missing opening; it does not yet prove general
completion, the general capture/bounds obligations, or source/model
correspondence. Structured views and a terminating wrapper provider now exist
as described above. Extend this to general source schemas and prove that a
source-founded schedule eliminates all eligible nested occurrences. The artifact's one-step positivity theorem
alone does not supply that schedule. Preserve the recorded uniform count;
do not infer a larger prefix from accidental uniformity.

Validation: the full SetModel build passes under `rocq-dev` with the local
Template plugin path. At that step, all 245 registered SetModel sources have source-matching
successful artifacts; repository registration accounts for 923 Rocq sources.
Assumption audits cover pass/source preservation, specialized numbering,
source opening, emitted-constructor agreement, full target checking and actual
block covariance. They report only existing primitive/model dependencies.

## Obstruction to the proposed general extraction lemma

The original one-pass emitted syntax cannot always receive a `joint_positive`
certificate, even for a valid positive source. This is now a regression, rather
than an unproved completeness claim:

```rocq
Inductive Box (A : Type) := box : A -> Box A.
Inductive Rose (A : Type) :=
| rose_leaf : A -> Rose A
| rose_node : Box (Rose A) -> Rose A.
Inductive Tree := tree_leaf : Tree | tree_node : Rose Tree -> Tree.
```

`NestedSourceCaptureKernelTests.NestedContainerKernelTests` checks these
inductives and an inhabitant with Rocq. The extracted public environment checker
also accepts the matching Template fixture `nested_env_nested_container`.
`NestedGenericActiveRefinementTests.nested_rose_source_abstraction` proves that
abstracting the Rose node produces `Box(marker) -> marker`, and
`nested_rose_abstracted_expansion` certifies its owner-closed field. Refinement
leaves that field closed; the actual numbered emitter preserves Box and
translates only the marker. `NestedActiveCompilationTests` checks this with
both empty captures and a retained capture prefix.

`ModelNestedJointCompilationTests.nested_active_has_no_joint_certificate`
proves that `Box(target_head args)` has no current joint certificate, for any
scope and arguments, even when the Box name is retained. Thus simply deriving
all existing source certificates from checked nested provenance is not a viable
next lemma. The current joint rules cover active heads with retained arguments,
retained terms, products and lets; they cannot express this nested application.
This is a limitation of the proposed compilation/proof route, not a rejection
of the source declaration and not a counterexample to the existing conditional
covariance theorems.

Repeated source-guided reopening is now implemented as an explicit additional
pass, with the Box/Rose/Tree regression above. The old one-pass obstruction
remains a valid regression. General reopening must preserve recorded uniform
counts and lexical captures and carry a completion argument. The remaining
signature bounds and source/model correspondence obligations still apply.

Earlier obstruction-regression validation passed the full SetModel build and
source-matching artifact audit (then 241 modules). `python3 tools/test-nested-positivity.py --environment-only`
passes, including the new nested-recursive-container regression. Assumption
checks of the new abstraction, expansion, emission and impossibility lemmas
report only the existing primitive string/integer/float types.

## Active references, joint covariance and global specialization

`NestedGenericNumbering` now refines owner-relative closed leaves before
numbering. `NestedGenericActiveRefinement` exposes positive auxiliary calls and
product spines, preserving expansion certificates, material terms and copy
counts. `NestedActiveCompilation` proves that the numbered field and constructor
emitters preserve their output under this refinement. Regressions exercise
nearest lexical bindings and capture-prefix lifting. A negative auxiliary
occurrence can still satisfy the original owner-relative closed rule; refinement
does not claim to make such a leaf jointly positive.

`ModelNestedJointPositivity` proves simultaneous covariance from an explicit
multi-head source-shape certificate. This now reaches the actual `ctor_fits`,
`ind_sem_v` and `blockΨ` predicates, preserving original fields, result-index
equations, parameter definitions and projection guards. The generated rose/list
block supplies its certificates by computation and instantiates
`joint_block_monotone` for both bodies. The unchanged emitted syntax does not support general certificate extraction
(see the obstruction above); the finite check is not
an additional production acceptance condition.

`ModelNestedJointCompilation` transports the finite source checker certificates
through symbolic-head translation and the actual lexical compiler. Retained
syntax survives translation, including case branches and fixpoint bodies;
retained capture prefixes survive lifting under binders. Lookup obligations on
the original bindings suffice at every depth. The resulting certificates prove
covariance of compiled constructor observations and positivity of numbered
fields recovered by active refinement. Regressions map two symbolic heads to
different families in one target block, check capture lifting and constructor
lets, and rule out active heads hidden in capture prefixes. This transport takes
source checker certificates; it does not derive them from arbitrary nested
openings or transport the more general zeta-based `jp_let` certificate.

`ModelNestedNonrecursiveFixedPoint` closes the direct-global-lookup gap below.
For checked nonrecursive metadata, `blockΨ` is candidate independent and its
least fixed point equals the direct interpretation used by `ind_of`.
`supported_global_specialization_exact` therefore connects actual global
membership to the uniform specialization. Recursive containers retain their
explicit universe-bound guard; nonrecursive containers require no such guard.
`checked_box_global_specialization` now tests actual global membership as well
as the original block fixed point.

Validation with `OCAMLPATH="$PWD/template" opam exec --switch=rocq-dev --
make -C setmodel -f Makefile.rocq -j2 all` passes from the repository root.
The local plugin path is needed when rebuilding Template-dependent tests. All 267 registered SetModel sources have successful
artifacts matching their current source hashes. Source registration accounts
for 945 repository sources. Assumption audits cover the joint membership
and block theorems, rose regression, global bridges, Box, refinement/emission, joint compilation,
repeated specialization, structured parameter transport/opening, generated target
checking and three-family covariance;
they use existing primitive/model specifications and weak `C.ZFchoice`, with no
new axioms or admissions. The repository-wide artifact audit still reports
unbuilt/stale UntypedSafeChecker, pipeline and benchmark sources outside this
task. Root `make all` and external arena builds were not run.

## Supported-container premises after `421b4e755`

`ModelNestedSupportedSlices.v` discharges the operator-monotonicity and
modeled-family-smallness premises of lawful specialization for existing
supported/plain singleton containers. It does **not** finish the general proof.

- Checked parameter agreement and `ro_hpos` derive `blockΨ` monotonicity.
- An informative supported singleton is a relevant recursive block: variant
  fields satisfy recursive independence; propositional support contradicts the
  informative sort. `ro_hX` supplies its fibre bounds, with parameter fitting
  transported between completed and arity-only semantic bases.
- `supported_uniform_specialization_exact` therefore takes checked support/plain
  evidence, staged source certificates and the existing injectivity/head
  resources, rather than independent monotonicity and family-smallness proofs.
- The typed-reduction ancestor now includes `ModelRelBlock`, making those results
  available in the same semantic environment structure as the nested modules.
  Separately instantiated model modules have incompatible environment records.
- `ModelNestedSupportedSlicesTests.v` derives the staged certificate from the
  actual checked parameterized Box constructor and instantiates specialization.
  This initially tested only the block fixed point. The global lookup bridge
  described above now also covers `ind_of`'s direct nonrecursive branch.

The remaining general construction is still substantive. The guarded signature
interface takes local data, child domains/indices, admissibility, source/observed
commutation, and simultaneous monotonicity. These are not yet produced for every
checked finite nested expansion. In particular, a closed expansion excludes the
main owner but may contain auxiliary markers; it does not by itself justify
covariance in all mutual candidates. Observation preservation while recursive
captured values change needs source provenance and original container positivity.
No new final semantic premise, acceptance restriction, support extension or
consistency statement was introduced to bypass this obligation.

Validation: full local SetModel build, including the existing consistency and
checker-consistency modules, passed. Five assumption audits (monotonicity,
smallness, supported specialization, Box certificate and Box specialization)
use existing primitive/model specifications and weak `C.ZFchoice`; no new axioms
or admissions were added. Coverage accounts for 910 sources. Root `make all`
and external arena builds were not run.

## Lawful uniform-prefix fixed-point slicing after `5b27da10b`

The connection to the existing container least fixed point is now proved,
under explicit staged source certificates, invariant-candidate monotonicity and
the existing modeled-container fibre bounds. This is still not automatic
signature extraction or the general model-extension/consistency theorem.

- Staged interpretation, observation and constructor-fitting locality now need
  recursive-head lookup agreement only at the valuation being interpreted.
  Products/lambdas retain that valuation and the original domain context.
- `ModelNestedInvariantFixedPoint` proves bounded locality directly for
  valuation-invariant families. `invariant_region_exact` shows the least fixed
  point of `region ∧ F R` is exactly the region intersected with the original
  least fixed point. Locality is required only for invariant R below that old
  family. Intersection with the old family is a proof device, absent from the
  resulting operator. `invariant_family_predicate_lfp` connects these invariant
  family fixed points to the ordinary predicate fixed points via invariant core.
- `ModelNestedLawfulSlices.v` derives source locality for arbitrary invariant
  subcandidates, then specializes it to the lawful-prefix restriction.
  `slice_lawful` retains both satisfaction of source universe constraints and
  agreement with abstract-instance substitution. `slice_candidate_head` proves
  owner lookup equality at such valuations; its invariance and subset bounds
  are derived. Arbitrary illegal valuations are not silently treated as legal.
- `completed_uniform_slice_exact` identifies the guarded region of the actual
  global `block_lfp (block_base (genv_of rest) kn md) kn md`. The singleton
  restriction matches the current container-opening rule. Original constructor
  fields, nonuniform parameters, result indices and projection guards remain.
- `NestedGuardedObservation.guarded_retraction_lfp` derives the operator
  commutation equation from a guard-respecting reconstruction map.
  `completed_uniform_specialization_exact` uses it to identify membership in the
  existing block fixed point with a monotone predicate least fixed point indexed
  by the remaining arguments, removing the fixed uniform prefix from its indices.
  Prefix reconstruction follows `firstn_skipn`; no inverse for arbitrary raw
  captures, chosen valuation representative or context strengthening is assumed.

The specialization operator contains the selected prefix as a value parameter
and restores it at recursive lookups. It contains neither the original fixed
point as an oracle nor an independently assumed source/auxiliary equivalence.
The proof still requires `model_small`, monotonicity between invariant
candidates, and staged certificates for all actual source constructors. Those
premises must be supplied from existing container-model resources and the source
checking/certification path in the eventual general construction. In particular,
this does not assert backwards transport of arbitrary completed comparisons or
automatic certificates for all declarations accepted by the old checker.

Verification: new invariant-slice tests reject illegal valuations and wrong
prefixes, retain lawful values, and exhibit why unrestricted-candidate locality
is too strong. Retraction tests retain recursive values at a fixed prefix and
reject other prefixes. Focused builds also passed existing SProp opacity,
parameter-let, primitive-projection/capture, computed observation and guarded
signature regressions. Assumption audits cover regional slicing, both actual
block/specialized fixed-point equalities and regressions; they use the existing
primitive/model assumptions and weak ChoiceOp, with no new axioms/admissions or
normalization/accessibility premises. No checker acceptance, support predicate,
consistency statement or other worktree changed.

Next: derive the coupled observed signature and its simultaneous positivity,
source correspondence and bounds from arbitrary checked finite expansions;
then integrate the model extension. The source fixed-point equality above
provides the missing semantic justification for specializing existing containers,
but is not itself that general compiler/construction theorem.

## Completed-branch source soundness after `b351f5b0b`

The staged/completed branch-interpretation boundary below is now resolved for
staged source certificates, without backwards transport of completed typing.

`ModelSound` only needs a branch equation when a constructor actually occurs
in the declared body. Both uses already have that lookup proof. The shared
`hbranch` contracts in `ModelSound`, `ModelFixSol` and `ModelFixType` now express
that weaker requirement. Existing completed environment models retain their
stronger branch equations. No checker acceptance or typing rule changed.

`ModelGlobal.gAr_source completed` supplies either the former arity-only base
or the full original constructor/branch base while typing still sees pending
arities. `arities_rec_sound_source` proves staged typing/conversion soundness
for both views: a declared constructor of the pending block is impossible, so
its arbitrary branch interpretation requires no equation. The old
`arities_rec_sound` remains a specialization at `false` with its old interface.

The source-candidate bounds/parameter-agreement proofs and checked constructor,
family, and operator locality are generalized to both views.
`completed_checked_operator_locality` and
`completed_bounded_operator_locality` specialize to `true`, giving exactly
`blockΨ (block_base (genv_of rest) kn md) kn md`, the operator used by the
existing global recursive model. They still retain original source values,
parameter lets, result indices and projection guards. The bounded theorem
requires bounds only on the modeled family, deriving those of smaller invariant
candidates.

Remaining work: connect this lawful-valuation, invariant-candidate operator
locality to least-fixed-point slicing; derive observations/signatures and all
obligations for arbitrary checked nested blocks; integrate the model extension
and consistency theorem. Source certificates remain explicit hypotheses:
existing completed-environment opening certificates have not automatically
been converted to staged ones. The cross-branch staged validator/adapter result
and primitive-projection compatibility limitation documented below still apply.

Verification: the full local SetModel build passed, including existing
`Consistency`, `CheckerConsistency`, projection/capture, parameter-let, SProp,
fixpoint and observation tests. This was `make -C setmodel -f Makefile.rocq`,
not root `make all`. Final locality tests and assumption audits for generalized
arity soundness and both completed-operator results passed. Dependencies remain
the existing primitive specifications, IZFU and weak ChoiceOp; no new axiom,
admission, normalization/accessibility premise or stronger choice was added.

## Constructor-observation locality after `ad6940d3a`

The staged certificate now preserves constructor observations and the actual
staged block operator, not merely interpreted type sets.

- `ModelNestedStagedUniformity.staged_type_proof_conflict` excludes an opaque
  proof certificate for a source known to be a type. Annotated typing uniqueness
  plus existing conversion soundness would otherwise put a sort interpretation
  inside `oneS`, contradicting singleton nonemptiness. No normalization premise
  or SProp body reduction is used.
- `staged_uniform_observation` handles the original constructor telescope,
  dependent fields, and certified reductions. `staged_checked_observation_locality`
  derives both candidate comparison resources from checked staged declarations.
- `ModelNestedStagedConstructorLocality.v` names arbitrary semantic parameter
  values with local variables and an assignment; it does not quote set values.
  Parameter lets are handled by the existing context-substitution/smashing
  semantics. `staged_telescope_body_sorted` uses the annotated let-body rule to
  retain sorted source typing. `staged_checked_constructor_types` derives raw
  and expanded source typings directly from `on_constructor` in staged arities.
- `staged_checked_constructor_fits` derives parameter closure/absence, source
  scope and typing from checked metadata, then proves original `ctor_fits`
  equivalence under prefix restriction. `staged_checked_family_values` retains
  original tags and fields. `staged_checked_operator_locality` retains all
  parameter, result-index and projection-validity checks of `blockΨ`.
- `staged_bounded_operator_locality` only needs bounds on one modeled family L;
  the bounds for an invariant R below L are derived, not new caller premises.
- `ModelNestedStagedConstructorLocalityTests.v` exercises two semantic actuals
  separated by a parameter definition; the one-assumption prefix selects the
  original first actual. The cyclic opaque-proof regression still compiles.

Historical boundary (resolved by the continuation above): these operator theorems originally instantiated `blockΨ`
with `block_base (genv_of rest) kn (arities_decl md)`, exactly the base for `gAr`.
The existing global recursive interpretation uses `block_base ... md` instead.
Their constructor encodings coincide, but owner branch lookup differs. Do not
identify their fixed points without proving the relevant source/soundness
transport. Also retain legal-valuation and invariant-candidate obligations when
connecting operator locality to the bounded fixed-point restriction theorem.
No claim of arbitrary-block model or consistency completion is made.

Verification: focused source/observation/locality tests, the cyclic SProp test,
parameter-let projection tests, original primitive-capture kernel fixture and
its semantic mutual model passed. Five assumption audits (proof/type separation,
observation locality, source typing, checked/bounded operator locality) use only
existing primitive specifications and model assumptions, including the existing
weak ChoiceOp where staged soundness uses it. No added axiom/admission, new
normalization/accessibility premise, checker acceptance change or root full build.

## Step 1: staged-certificate semantic adapter after `0e471a993`

The certificate route now has a checked semantic adapter. This is **not** a
proof that completed comparisons can be transported back to staged arities,
nor an extension of the general model/consistency theorem.

- `ModelNestedStagedUniformity.v` defines the explicit-count, single-owner
  specialization of the uniform-refactor declaration certificate. Its seven
  rules include an opaque typed SProp proof leaf, even when that proof mentions
  the owner. `staged_abstraction_certificate` also accepts the older abstraction
  when it is already established in the same environment.
- `staged_uniform_interpretation` proves source interpretation locality directly
  from that certificate, including original-domain products/lambdas and typed
  reductions. Proof leaves use proof-value uniqueness and are never reduced.
- `staged_checked_source_locality` derives both semantic comparison resources
  from the existing checked staged-candidate machinery and proves equality of
  source interpretations after restricting the candidate to its uniform prefix.
  No new normalization, accessibility, context-strengthening or choice premise
  is introduced. This is interpretation locality; the existing constructor-
  observation theorem for the older abstraction is not silently generalized.
- `ModelNestedStagedUniformityTests.v` certifies the existing well-typed cyclic
  SProp test proof despite its inaccessible head-reduction relation. The test
  uses its explicit permissive test guard, not a production-guard change.

`tools/test-staged-uniformity-capture.py --uniform-worktree PATH` checks the
actual other-branch interface without modifying that checkout. It copies the
exact local certificate definition into a temporary compilation and proves
`actual_staged_constructor_to_model` against that checkout's real
`constructor_uniform_source`, including its recorded count, smashed parameters,
staged environment and singleton block-head predicate. The adapter proof is in
`tools/fixtures/StagedUniformityBridge.v.in`. Its assumptions are primitive
string/int/float types only. This is stronger than claiming two certificates
look similar, but is not a cross-branch source merge.

The same script quotes the **actual** primitive-capture kernel fixture from
`NestedSourceCaptureKernelTests.v` and executes the newer staged validator and
public/core checkers. Against the existing built uniform-parameters checkout:

- staged declaration validation: **accepted**;
- nested core/public whole environment: **refused**;
- nested core prefixes Capsule, Family, Outer: **accepted**;
- adding Tree: **refused**.

Thus the staged certificate itself preserves this example; a wholesale merge
of the newer checker does not. This experiment identifies the failing prefix,
not the exact rejecting internal guard. It uses the existing compiled checkout
artifacts and does not rebuild or change the other worktree. Extracted runtime
success is not a Rocq definedness proof.

Next integration must consume the staged declaration certificate explicitly,
while preserving the current source-acceptance requirement. Do not replace the
old completed-opening witness by a staged one without justification, and do not
claim all currently accepted declarations already have this stronger evidence.
Connecting certificate-locality to constructor observations and the existing
container fixed point remains subsequent proof work.

Verification: focused module/test builds and the actual-interface adapter
compiled; the primitive-capture runtime test returned the results above.
Assumption audits of semantic locality and checked-candidate locality use only
existing model/primitive assumptions (including the existing weak `ChoiceOp`
where staged soundness uses it). No admissions, new axioms, SProp proof-body
reduction, checker acceptance changes, or root full build.

## Uniform-prefix locality continuation after `9eca4c009`

The general model remains incomplete. The next files are compiled, but do not
remove the need to derive a coupled signature from arbitrary checked sources.

- `ModelNestedUniformLocality.v` proves that typed source abstraction observes
  the owner only at its selected parameter prefix. It derives absence of the
  original owner in the abstracted output, transports both interpretation and
  constructor observations through marker environments, and preserves original
  context satisfaction when its declarations omit the owner. Its semantic
  slice is a subset of the original family and preserves its universe bound.
  Typed comparison, including proof irrelevance, is retained; proof bodies are
  not unfolded.
- `ModelNestedUniformCandidates.v` derives valuation invariance and fibre
  smallness for prefix-restricted candidates. Parameter-telescope agreement,
  parameter-fitting transport and owner absence of smashed parameters come
  from the checked declaration and fresh modeled prefix. Existing staged
  model soundness then supplies typing/conversion soundness for the restricted
  candidate, rather than leaving it as an additional caller contract.
  `uniform_checked_source_locality` uses these resources on a source abstraction
  checked in the **staged arity environment**. `uniform_below_staged_sound`
  derives the same resources for every invariant candidate below a bounded
  modeled family. `uniform_expanded_source_fits` connects expanded original
  constructor observations to `ctor_fits`, including parameter definitions.
- `NestedFixedPointLocalityTests.v` proves bounded locality can hold when
  unrestricted locality fails: an unreachable self-supporting component makes
  the distinction observable. Both tests and the exact bounded fixed-point
  equation are closed under the global context.

**Unresolved environment distinction:** the old nested-opening relation checks
its source comparisons in a completed environment. The theorem above needs a
source abstraction in the arity-only stage. Occurrence/reduction provenance is
not reverse transport of typed comparisons. In particular,
`TemplateNestedPositivityTypedProvenance.v` explicitly keeps the full reader's
classification/uniformity evidence opaque and does not reinterpret it in the
smaller prefix. Do not apply the new locality theorem to that evidence without
proving the missing conservativity/semantic transport result. The separate
uniform-parameter branch has a stronger staged declaration certificate, but it
has not been installed as a declaration invariant here and must not silently be assumed. The Step 1 section above records the now-checked semantic adapter. A wholesale merge
also needs acceptance review: this model work must preserve the authorized
primitive-projection example.

A second remaining distinction is that `gfe_closed` excludes the main owner
only; it may still contain active auxiliary markers. It does not on its own
prove independence from every component of a simultaneous candidate. The
original container's recursive positivity must participate in the general
signature/monotonicity derivation.

Verification: the new modules, bounded-locality tests, guarded signature,
expanded-source proof, primitive-projection model, computed-observation tests
and kernel capture fixtures build with development Rocq. Coverage reports 902
registered sources (897 main, 3 additional local, 2 external adapters).
Assumption audits for checked locality, restricted-candidate soundness and the
parameter-let source bridge use the existing set-theory/choice-operation
interface and primitive specifications. No axiom/admission declaration was
added, and no root full build or acceptance/support-predicate change was made.

## General observation/constraint continuation after `a3bdf1dc7`

The user asked to continue rather than stop at the projection example. Work
remains on this branch. This is a verified intermediate development, **not**
the general model-extension theorem. No support predicate/checker policy or
consistency statement has been broadened.

New compiled components:

- `NestedGuardedObservation` transports fixed points with a source-index/value
  guard; `NestedGuardedObservationTests` tests indexed lists, including rejection
  of a wrong length despite membership in the shared unindexed auxiliary.
  `ModelNestedSourceIndexGuard` derives the actual result guard from constructor
  metadata; its singleton-index regression proves that forgetting this guard
  would accept a wrong source index.
- `ModelNestedExpandedGuards` derives absence of the recursive owner in expanded
  conclusion arguments from finite generic positivity. It proves independence
  of the computed result guard when the recursive interpretation changes.
  `ModelNestedExpandedSource` connects original typed source telescopes to that
  guard and material-field membership, following certified lets/reductions and
  original dependent contexts. `expanded_constructor_fits` and
  `expanded_family_source_values` retain actual metadata and constructor codes.
  Their source typing/conversion resources remain explicit; no generated/pruned
  context typing is assumed.
- `ModelNestedObservedChildren` gives both bounded child correspondence directions
  for observation indices, without recovering the original argument list or even
  its length. The checked reconstruction theorem it reuses is still restricted
  to ordinary product-shaped recursive fields. Tests include discarded recursive
  payloads and different raw capture-list lengths.
- `ModelNestedProjectionData` proves that primitive projection of a nonrecursive
  field is unchanged by recursive-child reconstruction, skipping parameter/local
  definitions and deriving sort-valued observation bounds from telescope typing.
- `ModelNestedGuardedW`, `ModelNestedGuardedPathBound`,
  `ModelNestedConstrainedFibres`, and `ModelNestedConstrainedStratified` extend
  the existing reachable W-bound construction with candidate-independent node
  constraints. Constructor injectivity is required only for admissible nodes;
  the unique-tree argument still uses definite description, not arbitrary
  choice. Administrative family indices still need no global smallness bound.
  `ModelNestedObservationRecovery` recovers duplicated observation data from
  original constructor values through these constraints. Its regression stores
  only the recursive record and recovers its observed code, with no added field.
- `ModelNestedObservedTransport`/`ModelNestedObservedSignature` provide unguarded
  source realization. `ModelNestedGuardedTransport`/`ModelNestedGuardedSignature`
  provide guarded source realization, fixed-point equations, induction and
  per-fibre universe bounds. The guarded signature now uses the constrained
  reachable bounds above. Signature data, source commutation and domination
  are still premises to be derived for arbitrary checked sources.
- `ModelNestedInvariantFixedPoint` connects `ModelRecursive.block_lfp` to an
  ordinary predicate fixed point via the valuation-invariant core. It requires
  monotonicity between invariant candidates; it does not derive nested block
  monotonicity. `NestedFixedPointLocality` proves restriction to parameter
  regions, including a bounded version needing locality only below the existing
  source family. The semantic locality proof for general typed uniform-prefix
  certificates is still outstanding; one-step opening equations alone do not
  identify the source container with the required specialized least fixed point.

Verification: 25 focused registered targets passed, including the original
projection model, direct encoding round trips, computed observation fixture,
and source-capture kernel fixtures. Coverage accounts for 899 Rocq sources.
`git diff --check` passed. `/tmp/ObservedGeneralAssumptions.v` audits guarded
transport, bounded locality, indexed tests, the guarded signature/source-value
bridge, invariant fixed-point bridge, observation recovery, and projection
bounds. Predicate-only results are closed; set/model results use the existing
IZFU interface and, where syntax is involved, existing primitive types. No new
axiom/admission, stronger choice principle, root full build, or acceptance
restriction was introduced.

Next substantive obligations remain: construct the complete finite coupled
signature from arbitrary checked generic expansions; derive its data/domain
bounds, source-observation recovery and monotonicity; establish uniform-source
least-fixed-point locality; integrate the resulting source model into global
constructor/case soundness and consistency. Do not present the generic
signature theorem with these premises as completion of that work.

## Observation-based mutualization (current continuation)

Work resumed from `db42904ce` on `nested-inductive-set-model`, after the user
stopped the other agent. The active approach is to index auxiliary families by
nonrecursive **observed values**, rather than strengthen typing into a pruned
capture context. The old pruning results remain available; their missing
forward-typing lemma is not used by the new construction.

New registered and kernel-checked results:

- `NestedObservationMutual.v`: least-fixed-point transport along an observation
  map, using universal fibres for the backward direction. Neither injectivity
  nor surjectivity is required. The coupled theorem relates the original nested
  main/container predicates to the observation-indexed mutual fixed point.
  The operator commutation premise must still be derived for each source
  construction; the theorem is not itself an automatic signature extractor.
- `NestedObservationMutualTests.v`: recursive calls change a discarded capture;
  the map is noninjective and nonsurjective, and unreachable target indices may
  contain junk. This tests both directions without requiring a chosen inverse.
- `NestedObservedEncodingTests.v`: direct kernel-checked mutual encoding of
  `Box (f 0 * Source)` into `CopyBox (f 0)` and `CopyPair (f 0)`, with both
  round-trip identities. It retains `f 0` at its original use site.
- `ModelNestedObservedCapture.v`: the recursive primitive-projection shape has
  an observation-indexed mutual construction, derived monotonicity and universe
  bounds, exact source-style constructor values, and induction. Main values
  form a small set in `V (S n)`; each observed auxiliary fibre remains small in
  `V n`. No source/copy typing in a pruned context is assumed.
- `ModelNestedProjectionMutual.v`: instantiates that model with the actual
  `ngp_*` capsule/family/outer/tree metadata. It proves their constructor-value
  descriptions, the original source operator equation, a small set fixed point
  of the original tree constructor denotation, equality of membership with the
  observed mutual predicate, and induction over the original recursive record
  payload. The local semantic environments change type lookup only; this is
  not yet a completed global environment soundness theorem.

This establishes the value-based route for the non-prunable recursive
primitive-projection example and supplies the reusable fixed-point bridge.
It does **not** finish arbitrary eligible nested blocks, extend `only_supported`,
or integrate consistency. Next derive observation tables/child transports and
bounds from general checked source expansions, then combine their signatures
and connect constructor/case interpretations to the existing global model.
Do not replace those derivations with assumed factorization, bounds, or typing
of generated declarations. Preserve the primitive-projection example.

Validation uses focused dev-Rocq setmodel targets, including the existing source
capture and computed-observation fixtures; no root `make all`, checker edits,
new admissions/axioms, or additional normalization/accessibility premises.

All five new modules and the existing computed-observation/source-capture
targets passed. Build coverage accounts for 878 sources; `git diff --check`
passes. Assumption audits close the generic fixed-point bridge and both direct
encoding round trips under the global context. The semantic model theorems use
only the existing `IZFU` interface, plus existing primitive types when source
AST metadata is involved. No new axiom or admission declarations were added.

## Earlier checkpoint (historical)

- Branch: `nested-inductive-set-model`.
- Last proof commit: `4303834b9`, typed generic checking and semantic opening.
- Public checker repair: `1ec251b50`, Rocq-style handling of nonuniform
  parameters. It instantiates uniform parameters and inspects nonuniform
  parameters abstractly, retaining typed abstraction and SProp proof opacity.
- The working tree was clean before this documentation handoff. No proof work
  was added after `4303834b9`.

The source reference is Lamiaux, Forster, Sozeau, and Tabareau,
[*Nested Inductive Types: Justified and Usable Nested Inductive Types in Lean
and Rocq*](https://doi.org/10.1145/3808322), especially section 3.1. The
[author manuscript](https://hal.science/hal-05366368v2/document) and
[artifact](https://github.com/thomas-lamiaux/nested-eliminators) are available.
The artifact states additional recursive-reference exclusion conditions
(`rc_notin`) and disables guard checking in parts of its formalization. Treat
it as a reference; importing its code does not supply a checked proof here.

## Constraints

- Target the general eligible fragment, beyond the rose-tree example. Preserve
  the current consistency theorem's ordinary restrictions and assumptions.
- Preserve container-style nesting and ordinary non-nested positivity. Any
  additional acceptance restriction requires an explicit explanation and user
  decision; do not silently narrow the target to make a proof succeed.
- Do not add axioms, admissions, normalization/accessibility hypotheses, fuel,
  or disabled kernel checks. Preserve `direct_kernel_assumptions`.
- Do not reduce SProp proof bodies. Uniformity compares types and then uses
  proof irrelevance; typed abstraction and its fallback remain proof opaque.
- Do not modify or build `UntypedSafeChecker`. An existing loadpath is harmless.
- Distinguish completed-execution soundness from checker termination, and
  conditional signature theorems from construction of a signature for every
  accepted source block.

## Rebase onto `fully-annotated-syntax` (2026-11-06)

This branch was rebased onto `origin/fully-annotated-syntax` (`e795361ee`).
Requires were rewritten to the merged concept files (for example
`TemplateNestedKernelEnvironment` is now `TemplateNestedKernel`). The public
nested kernel upstream records uniform prefixes (`ind_npars_rec`) and bounds
nested opening by them; the branch's filtered public kernel was not
reapplied. The soundness gap observed after the first rebase (the public
kernel accepted `nested_nonuniform_bad` and the typed search accepted
`nnc_unsafe_specialization`, because the actual nonuniform suffix was
substituted when a container was opened) is fixed upstream by `679ddfc41`
("keep nonuniform container parameters abstract"); the branch was rebased
again onto it. `npa_nested`/`cpa_nested` now check the opened constructors in
`Γ ,,, nested_open_context u container nrec args` with
`nested_constructor_instance u (nested_open_arguments container nrec args)
abstracted`: only the first `nrec` (uniform) parameters are substituted, the
nonuniform ones are context variables. Both the public kernel and the typed
checker reject `nested_nonuniform_bad` / `nnc_unsafe_specialization` again,
and the tests expect rejection. The set model must rely on nonuniform
container parameters being abstract in the opened constructors; this matches
PLDI §3.1 / Appendix E, where only uniform parameters are substituted. The
duplicated fixtures and counterexample were deduplicated in favour of
upstream's (`TemplateNestedKernelTests`, `TemplateNestedNonuniformCounterexample`);
`TemplateNestedKernelNonuniformTests` keeps only the typed-generic policy
requests. `nested_kernel_environment_typed_policy` is now stated for the
explicit composition `typed_generic_kernel_environment` (public kernel followed
by the typed-generic filter); there is no separate ordinary fast path to
account for in item 1 below.

The untyped generic worker (`TemplateNestedGenericPositivitySoundness`,
`TemplateNestedGenericBlock`, setmodel `NestedGenericFieldReadback`,
`NestedGenericReflection`, `NestedGenericBlockChecking` with
`generic_validate_and_compile`) depended on the raw untyped abstraction that
upstream deleted, so it was dropped; the typed-generic chain is the maintained
one. `TemplateNestedNonuniformCounterexample` now runs its two queries through
the typed checker: it rejects both the unsafe specialization and the generic
parameter.

Adaptations to `679ddfc41`: `nfe_open` (`NestedPositivityExpansion`) now
records child expansions in `Γ ,,, nested_open_context u container nrec args`
with instance `nested_constructor_instance u (nested_open_arguments container
nrec args) abstracted`, mirroring `cpa_nested`; `NestedCopyCaptures`
(`nco_constructors`, `nested_copy_child_expansion`) follows that shape, with
the new lemmas `nested_open_context_assumptions` and
`nested_open_context_scoped`. The typed-generic checker keeps the
full-substitution opening through local copies
(`nested_generic_exhaustive_{constructors,prefixes,open,argument_body}_with`
in `TemplateNestedPositivityTypedGeneric` and the raw judgments
`nested_generic_raw_{argument,constructor}_using` in its soundness file):
its constructor search already closes the nonuniform parameters under a
product (`nested_template_generic_source`), so substituting all actual
parameters into that source still leaves nonuniform parameters abstract,
which is what `gpa_nested` expects. The upstream open-context path would
only check a weakening of the same term. The upstream public kernel rejects the three
`--model-environments` fixtures of `NestedGenericMaterialCapturesTests`
(`ngm_public_environment`, `ngm_beta_public_environment`,
`ngp_public_environment`), and the harness now expects rejection. Confirmed
cause: the `rc_notin` capture gate. After opening `outer tree`, the recursive
binder (`y : tree`, resp. `c : capsule tree`) is passed as a uniform parameter
of an inner nested container; the paper's `pos_arg_is_nested` rejects this
too. Rocq accepts them, a known incompleteness (no induction-induction). The
model does not rely on their public acceptance.

For step 2 (capture feasibility): `npa_nested`/`cpa_nested` now carry the
checker-enforced premise `nested_capture_free Σ Γ (tInd ind u args)` (the
paper's `rc_notin`). Capture-feasibility arguments may use this premise from
accepted certificates instead of deriving it. Step 2 itself is **not** done.

## Finishing plan (2026-11-07)

This section supersedes "Ordered plan and completion gates" (kept below as a
short pointer).

### Target theorem

A decidable `only_supported_nested Σ` (`theories/SupportedNestedSpec.v`):
every inductive is `supported_decl ∧ plain_decl` as today, or
`nested_supported` in the declarations before it. Target:

    wf_ext (uniform_comparison_positivity_criterion (convSpec0 typing)) Σ ->
    only_supported_nested Σ.1 -> axiom_free Σ.1 -> retro = empty ->
    no closed proof of False

with the SProp/Prop/empty-inductive variants, the old `ConsistencySpec.v`
theorems as corollaries, and no caller-supplied premises.

**Status (M1):** stated in `theories/NestedConsistency.v`
(`nested_consistency_gen`, `nested_empty_inductive`,
`NestedConsistency.nested_{sprop,prop}_consistency`) with one premise, the
record `nested_model_obligations` (field `nmo_model`: for such a `Σ` that is
`~ only_supported`, a `realized_env_model Σ.1 g`). M2-M6 discharge it; M7
removes it. The core `realized_model_for` takes
`only_supported Σ.1 + (~ only_supported Σ.1 -> sigT (realized_env_model Σ.1))`
and uses `env_model_wf` + `ordinary_realized_environment` in the plain case,
so the old theorems are re-derived from the same core **without** the
obligation (`plain_consistency_gen`, `plain_empty_inductive`, module
`NestedConsistency.Plain : ConsistencySig`). They are not literally instances
of the nested statement: that one asks for the uniform criterion, which is
stronger than the production one (`uniform_wf_ext_production`). Making them
literal corollaries needs "plain production-positive => uniform", or stating
the old premise as a disjunct. Left for M7.

### Effect of upstream changes

- `rc_notin` (`nested_capture_free`) is now part of the criterion. Capture
  feasibility (old step 2) becomes a bridge from certificates (M2), not an
  open question.
- Abstract nonuniform parameters (`nested_open_context` /
  `nested_open_arguments`, upstream `679ddfc41`) make copy indices plain
  variables, so the old step 3 gets simpler.
- The neutral-projection and material-capture fixtures are now rejected
  publicly and are no longer needed (see the later sections of this file).

### M0: semantic route (decided)

Interpret a nested block by its compiled mutual target. Evaluate the
original container only at the completed main family
(`completed_polynomial_set`, `polynomial_set_always_small`,
`ModelNestedPolynomialSets.v`). Do not evaluate it at intermediate stages:
the universe-guard counterexample (`ModelNestedUniverseGuardTests.v`) rules
that route out. The realized-model interface (`ModelRealizedEnvironment.v`,
`realized_env_model`, `realized_consistency`) is the target of the
construction. `nested_model_obligations` asks for exactly that.

### Milestones

- **M0** semantic route (above). *Done.*
- **M1** `nested_supported` / `nested_supportedb` / `nested_supportedP`,
  `only_supported_nested(_decls)` / `only_supported_nestedb` /
  `only_supported_nestedP` (`SupportedNestedSpec.v`, `SupportedNestedDec.v`),
  `only_supported_nested_of_supported`, the target statements
  (`NestedConsistency.v`), and regressions (`SupportedNestedTests.v`).
  *Done* (2026-11-07). Old theorems re-derived (not as literal corollaries,
  see above).
- **M2** captures from certificates. `cpa_nested` gives capture and opening
  data, read after the reduction prefix. Done when the capture step is total
  on `nested_supported` blocks.
  *Partial, blocked on R* (2026-11-07), in `NestedCaptureCertificates.v`:
  - Totality of the capture step itself needs no hypothesis.
    `nested_capture_checked_block` (and `_assessed`) were already total for
    every `on_inductive` block, because `capture_prune_total` always gives a
    mask. The opening data (`nested_opening_request`, including `nor_open`
    and `nor_captures`) is already produced from `cpa_nested` by
    `nested_select_positive_argument`. What is left is to show that the
    computed captures are *block free*, i.e. that the left disjunct of
    `nested_copy_capture_assessment` always holds.
  - `nested_capture_free_recursive_absent` /
    `nested_capture_free_block_free`: if the owner is undeclared,
    `rc_notin` (`nested_capture_free`) excludes from the occurrence's
    skeleton every local whose type mentions the owner.
  - `capture_prune_block_free_of_scope` / `_total` (the bridge): if the
    roots, the protected set and the block-free locals only depend on
    block-free locals (`capture_bf_closed`, `capture_bf_scope`), then the
    pruned mask is block free.
  - `capture_opening_prefix`: the certificate spine
    `cpa_product`/`cpa_let`/`cpa_reduction` before an opening. Captures are
    read on the reached occurrence, after reductions and let substitution.
    `capture_opening_prefix_scope` / `_closed` carry the invariant along it,
    using `capture_support_reduction` for `positivity_reduction`.
    `capture_opening_prefix_block_free` gives total, block-free captures.
  - `nested_field_opening_captures_block_free`: an owner field satisfying
    `rec_args_ok` (the `rel_block` part of `nested_supported`), with any
    prefix. This generalises `capture_rec_args_reduced_opening_total`, which
    only covered a pure reduction prefix.
    `nested_opening_captures_certificate` also gives agreement with `rc_notin`.
  - `nested_field_selection_prefix`, `nested_request_captures_block_free`:
    the same statement for the `nested_opening_request` selected from a
    certificate (`nested_selected_request`), using its `nor_captures`.
  - A note pointing to these lemmas sits above `nested_model_obligations` in
    `NestedConsistency.v`. The obligation is unchanged.

  Round 2 (2026-11-07): skeleton captures and child openings. *Blocked
  by a genuine counterexample.* What was proved, in `NestedCaptureCertificates.v`:
  - `capture_unflagged_mask` (the complement of `nested_rec_flags`) and
    `capture_unflagged_mask_only`: if the owner is undeclared, every
    unflagged assumption is block free.
  - `capture_prune_block_free_of_unflagged`: the general bridge for any
    opening context, child openings included. If the unflagged mask is
    closed under dependencies, the roots read only unflagged locals (through
    `on_free_vars`, so annotations count), and `protected` is unflagged,
    then the pruned captures are block free.
  The two hypotheses of that bridge form the precise restriction **R**:
  (R1) no unflagged declaration mentions a flagged local, and (R2) roots
  avoid flagged locals in their annotations as well. `rc_notin` provides
  neither. `NestedCaptureCertificatesTests.v` checks two failures by
  computation. In each, `nested_capture_free` holds by `reflexivity`, yet
  every valid raw mask keeps a non-block-free local
  (`capture_prune_only_obstruction`):
  - `ncc_junk_*` (violates R2). The root's `tApp` codomain cache is
    `(fun _ : Tree => Type) x`, with `x : Tree`. PCUIC types such a cache
    by cumulativity, since `type_App` only asks `t : tProd A B` up to
    conversion. It fits inside `nested_supported`: take the MVP container
    `W A := w : Container A -> W A`, where `Container A := make : forall
    x : A, Box (J x) -> ...` and `J x` carries the junk cache. The
    certificate opens `Container` and then `Box` in children, and the MVP
    syntax does not constrain those deeper containers. This means native
    PCUIC typing does **not** guarantee R2. The typing of the fixture is
    argued in the file header, not formalised. Template-sourced blocks
    produce canonical caches, so this is a PCUIC-only phenomenon.
  - `ncc_taint_*` (violates R1, even on the skeleton:
    `ncc_taint_skeleton_obstruction`). The context is `B : Tree -> Type`
    (an open parameter), `x : Tree`, `y : B x`, `f : B x -> Type`, and the
    root is `f y`. Reaching this context needs a block-free suffix argument
    of type `Tree -> Type`. I believe typing excludes that (every typed
    term of that type syntactically names `Tree` or a flagged local), but
    there is no such typing-forcing metatheorem. With markers instead of
    `Tree` (e.g. `B : M C -> Type`), the locals are flagged but still block
    free for the owner, so that variant is harmless.

  Why captures were not moved to the skeleton: the copy emits
  `capture_term mask` (a renaming) of the full constructor terms, and the
  typing of the generated block (`NestedCaptureTyping.capture_typing_restore`
  and the `ncompiled_capture_supported` check) needs full `on_free_vars`.
  If a skeleton-only mask drops a variable that a cache mentions, the
  copied term is ill scoped. Erasing caches is not PCUIC-typable.
  Re-elaborating them would need an annotation strengthening theorem (a
  typed cache can be replaced by one over fewer variables), and nothing in
  the tree provides it. `annotation_skeleton` is only used for the guard.

  Remaining:
  (a) Choose a fix. Options: (i) make `rc_notin` (`noccur_plain`) read
  annotations, i.e. full `noccur_between`, in the upstream spec, and also
  require R1, which amounts to flagging by dependency closure rather than
  by the declaration's own type. (ii) Prove annotation re-elaboration and a
  typing-forcing lemma for R1. (iii) Restrict the supported fragment to
  canonical caches and nondependent deeper containers. None of these was
  done, to avoid silently narrowing the result.
  (b) After (a): the block-level wiring. Iterate over constructor
  telescopes through `cpc_let` and `nested_select_positive_constructor`,
  identify request contexts with `nco_context`, and get `_assessed` to
  always take the block-free branch.
  (c) Protected sets must be block free (`fun _ => false` is fine).

  Round 3 (2026-11-07, after rebasing onto `fully-annotated-syntax`
  `f0829b59e`): **R1 is discharged by the spec, only R2 remains.**
  Upstream now flags by dependency closure: `nested_rec_flags` is a
  fixpoint and `nested_rec_flag Σ flags d` also flags a declaration whose
  type (or body) reads a flagged local on the skeleton (or whose body names
  an undeclared inductive). In `NestedCaptureCertificates.v`:
  - `nested_rec_flags_length`, `nested_rec_flags_nth` (the flag of the
    `i`-th local is computed from the flags of the suffix `skipn (S i) Γ`),
    `nested_recursive_decl_flag`. `nested_capture_free_recursive_absent`
    is re-proved over them.
  - `capture_unflagged_mask Σ Γ := map negb (nested_rec_flags Σ Γ)`
    (simpler: the complement of the flags, no separate recursivity test).
  - `nested_capture_free_flags_plain`: `nested_capture_free_flags flags k t`
    (with `t` scoped) gives `on_free_vars` on `plain_view t` (the
    annotation-erased view of `PCUICNestedPositivityPlainOccurrence`) for
    the unflagged scope. So capture-freedom is exactly R2-free scoping.
  - `capture_annotations_faithful Σ Γ roots`: the precise residue **R2**:
    for each unflagged declaration and each root, `on_free_vars` on the
    erased view implies `on_free_vars` on the term itself, for the unflagged
    scope (annotations read nothing more than the skeleton does).
  - `capture_unflagged_dependencies`: R2 on the context + closed context
    give `capture_dependencies (unflagged mask) Γ`, i.e. R1 now **follows**
    from the dependency-closed flags.
  - `capture_prune_block_free_of_annotations`: the bridge without R1: owner
    undeclared, closed assumption context, `nested_capture_free Σ Γ (tInd
    ind u args)`, R2 for the context and the roots, protected ⊆ unflagged
    ⇒ the pruned captures are block free.
  Tests: `ncc_taint_*` is now a regression: `nested_capture_free` is
  `false` (`ncc_taint_rc_notin_rejected`, all four locals flagged), and the
  unflagged mask is dependency closed. `ncc_junk_*` still passes
  `nested_capture_free`; `ncc_junk_not_faithful` shows it is exactly an R2
  failure. Remaining: (a) is reduced to R2 (annotation re-elaboration, or a
  spec reading annotations, or restricting to canonical caches); (b), (c)
  unchanged.
  Round R2 (2026-11-07, `theories/NestedFaithfulAnnotations.v`): R2 is now
  an explicit decidable **restriction** of the supported fragment.
  `SupportedNestedSpec.faithful_syntax k t` (boolean): either `closedn k t`,
  or `t` is a `tRel`/`tVar`/`tSort`/`tConst`, a `tProd`, `tInd` or
  `tConstruct` of faithful subterms, a `tLambda` whose body-type cache is
  `closedn (S k)`, or a `tApp` whose domain/codomain caches are `closedn k`
  / `closedn (S k)` (caches read only locals bound inside the term).
  `nested_annotations_faithful mdecl` asks it for every parameter type and
  every constructor argument type; it is the fourth conjunct of
  `nested_supported` (and of `nested_supportedb`, so `nested_supportedP`,
  `only_supported_nestedP` decide it). Proved: `faithful_syntax_sound`
  (fv of `t` ⊆ fv of `plain_view t` under any selection),
  `capture_annotations_faithful_of_syntax` (R2 for a context and roots that
  satisfy it), `nested_annotations_faithful_params` / `_args`,
  `faithful_syntax_ind_args`, `faithful_syntax_context_app` and
  `nested_supported_annotations_faithful` (R2 for an opening context made of
  parameters/arguments and the roots of a nested occurrence among them).
  Tests `snt_faithful_supported` / `snt_unfaithful_rejected`
  (`SupportedNestedTests.v`): an application cache reading the parameter is
  rejected; all earlier fixtures still pass. Still open: (b) the block-level
  wiring, i.e. identify `nco_context` / the roots of every copy origin of a
  supported source with parameters ++ constructor arguments (iterate the
  constructor telescopes via `cpc_let` / `nested_select_positive_constructor`),
  so that `nested_capture_checked_block_assessed` takes the block-free branch;
  (c) protected sets ⊆ unflagged.
  Round R2b (2026-11-07): stability of the restriction, first layer:
  `faithful_syntax_mono` (k ≤ k'), `faithful_syntax_lift` (`lift n j`, j ≥ k)
  and `faithful_syntax_subst` (`subst σ j`, σ faithful at 0, j ≥ k). Next
  layer needed by (b): the copy origins come out of
  `nested_container_expansion`, whose `nfe_let` / `nce_let` steps are
  substitutions (covered) but whose `nfe_reduction` / `nce_reduction` steps
  are `positivity_red` (delta, iota, fix, proj): preserving `faithful_syntax`
  through those needs every unfolded constant body and every container branch
  in Σ faithful too, i.e. an environment-level restriction (not yet stated),
  plus the opening context `nested_open_context u container nrec args`
  (container params instantiated by faithful args: use `_subst`). In the MVP
  fragment, the constructor fields are `nondep_fields` and directly `tInd`
  shaped, so the expansion can be chosen without reductions; the cleanest
  route for (b) is therefore to construct the expansion of an MVP source
  explicitly (no `*_reduction` steps) rather than to reason about an
  arbitrary one.
  Round R2c (2026-11-08, user decision: explicit route for (b)).
  (c) is closed: the protected set is a caller choice of
  `nested_capture_checked_block(_assessed)`; the empty choice (the one the
  pipeline and the tests use) is unflagged
  (`capture_protected_none_unflagged`), any other choice must be supplied
  unflagged. For (b), `theories/NestedRigidExpansion.v` gives the reduction
  layer: `positivity_step_rigid` / `positivity_red_rigid` (no positivity
  step fires on a `tRel`/`tVar`/`tSort`/`tProd`/`tLambda`/`tInd`/
  `tConstruct` root, so a positivity reduction from such a term is the
  stutter `pos_red_refl`), and `rigid_faithful k t` (= `faithful_syntax`
  minus open applications: every node not closed in `k` is rigid) with
  `rigid_faithful_syntax`, `_reduction` / `_red` (stable under positivity
  reduction: closed nodes reduce to closed terms, open nodes do not reduce),
  `_mono`, `_lift`, `_subst`.
  Finding: a from-scratch construction of the expansion is not possible
  syntactically. `nfe_open` needs, for each container constructor, a
  `comparison_abstract_nested_constructor` whose `canc_recursive` /
  `canc_inductive` / `canc_product` nodes carry typing data
  (`nested_comparison_nonproof`, `nested_comparison_uniform` by `Pcmp`), and
  that data only comes from the source certificate (`cpa_nested`). The
  workable explicit route is therefore: keep the certificate expansion and
  prove its reduction steps are stutters on rigid positions, so its origin
  contexts are syntactic subterms of the instantiated constructor types.
  Planned restriction (to be added to `nested_container`, documented in "MVP
  restriction"; not added yet): every container's parameter types and
  constructor field types satisfy `rigid_faithful 0`, **hereditarily**
  (containers mentioned in a container's fields are checked too, by
  structural recursion on the environment suffix, no fuel). With depth 0,
  caches never mention locals outside the term, so instantiation
  (`rigid_faithful_subst` with the faithful owner arguments) keeps every
  pushed domain `faithful_syntax 0`, which is what
  `capture_annotations_faithful_of_syntax` consumes. Remaining proof steps:
  (1) owner sources: also ask `rigid_faithful 0` of the owner's parameter /
  argument types (strengthening `nested_annotations_faithful`), (2)
  invariant by mutual induction on `nested_field_expansion` /
  `nested_container_expansion`: context entries `faithful_syntax 0`, current
  term `rigid_faithful 0` (reduction case: `rigid_faithful_red`; product /
  field cases: subterms; let case: `rigid_faithful` excludes open lets;
  open case: the abstraction `canc_*` of a rigid-faithful container source
  is rigid-faithful (canc_reduction stutters by `positivity_red_rigid`,
  closed subterms stay closed), then `rigid_faithful_subst` for
  `nested_constructor_instance`, and the open context from the container
  parameter types), (3) `nested_capture_free` at each origin: `nfe_open` does
  not record it (only `cpa_nested` does), so either add it to `nfe_open` /
  `nested_copy_origin` (propagated by `nested_expand_argument` and
  `nested_constructor_copy_origins`) or derive it from `nondep_fields`, (4)
  conclude with `capture_prune_block_free_of_annotations` for every copy of
  `nested_capture_checked_block_assessed` with protected unflagged.
  Round R2d (2026-11-08, user decision: first complete version with a rigid
  restriction, generalise later). **(b) done for supported sources.**
  - R3, `SupportedNestedSpec.rigid_source ok t` (no closed escape: only
    `tRel`/`tVar`/`tSort`/`tProd`/`tLambda` with cache closed above its
    binder/`tInd`/`tConstruct` with names accepted by `ok`), hereditary
    `rigid_containers decls k` (first declaration of `k` is a
    `rigid_container`: smashed parameter types and
    `nested_constructor_source`s rigid over itself and earlier accepted
    names; structural on the declarations), and the owner conjunct
    `nested_rigid_sources Σ kn mdecl` (parameter, constructor and argument
    types rigid over `kn` and `rigid_containers Σ`), 5th conjunct of
    `nested_supported` and of `nested_supportedb` (reflect lemma unchanged:
    `tauto`). Tests in `SupportedNestedTests.v`:
    `snt_faithful_rigid_rejected` (the R2 application fixture is now
    rejected whatever its cache), `snt_constant_container_rejected`,
    `snt_hereditary_rigid_supported` / `_rejected`. The closed escape of
    `faithful_syntax` is deliberately absent: `closedn` does not exclude
    `tInd owner` nor junk caches under binders that the expansion pushes into
    contexts.
  - `nfe_open` and `nested_copy_origin` now store `nested_capture_free`
    (`nco_capture_free`), propagated from `cpa_nested`.
  - Interface: `NestedCopyCaptures.expansion_invariant Σ owner Inv` (fields
    `ei_product`, `ei_domain`, `ei_let`, `ei_reduction`, `ei_open`) and
    `nested_field_copy_origins_inv` / `nested_constructor_copy_origins_inv`
    (every copy origin carries `Inv (nco_context) (tInd copy ...)`); the old
    origins are the `unit` instance.
  - R3 is used **only** in `theories/NestedRigidSources.v`:
    `nested_rigid_invariant Σ owner (nodup) : expansion_invariant Σ owner
    (rigid_inv Σ)` (`rigid_inv Γ t` = context and term `rigid_source
    rigid_ok`, `rigid_ok k` = hereditarily rigid or undeclared, which covers
    the owner and the markers via `smf_lookup`), and `rigid_inv_faithful`
    (origins are `faithful_syntax 0`). Supporting lemmas:
    `rigid_source_{positivity_rigid,mono,faithful,lift,subst,subst_instance}`,
    `rigid_context_*`, `rigid_containers_declared`,
    `rigid_containers_container`, `rigid_source_canc` (abstraction keeps
    sources rigid; `canc_reduction` stutters).
  - Block wiring, `theories/NestedRigidCaptures.v`:
    `nested_capture_checked_block_free` (fresh owner, `on_udecl`,
    `on_inductive`, `nested_block_rigid` ⇒ the checked expansion and
    numbering, and for every copy a `nested_copy_block_free_plan`: origin,
    mask computed by `capture_prune` with the empty protected set, its
    certificate, and `All (capture_block_free owner)` of the pruned
    context), `nested_block_rigid_of_sources` (R3 ⇒ `nested_block_rigid`),
    `nested_copy_block_free_assessed` (a block-free plan is an assessed plan
    in the `inl` branch), and `nested_supported_capture_block_free` (the
    statement for `nested_rigid_sources`).
  - **Planned generalisation** (not done): to cover All-like containers
    needed for PCUIC typing (applications, constants), prove
    `faithful_syntax` preservation under positivity reduction (delta/iota
    need the environment faithful) and provide another
    `expansion_invariant` instance; only `NestedRigidSources.v` changes,
    `NestedRigidCaptures.v` consumes the invariant through
    `rigid_inv_faithful`-shaped facts.
- **M3** the compiled target is well formed and `only_supported`. Done when
  the compiled mutual block of a `nested_supported` block satisfies `wf` and
  `supported_decl ∧ plain_decl`.
  Status (2026-11-07): **Partial, strongest clean intermediate**, in
  `theories/NestedSupportedTarget.v` (+ `NestedSupportedTargetTests.v`).
  Scope: the MVP fragment. Captures there are empty or closed, so they are
  specialized away and copies carry no capture indices. M2's open problem
  (restriction R: annotation junk and dependency taint in child openings)
  does not arise in this fragment. The MVP target shape is the decidable
  `nested_mvp_targetb target universes params originals copies`: for every
  body in `originals ++ copies`, no captures and no indices, a
  non-propositional sort, and every constructor with `nondep_fields 0` fields
  and a result that is exactly the uniform parameters
  (`skipn #|params| result = []`).
  Proved, generic over any `nested_declaration_block` of that shape:
  - `nested_compiled_target_supported` / `_supportedb`: from
    `nested_binders_valid source target [] params`, per-constructor
    `nested_constructor_valid`, and `nested_mvp_targetb`, get
    `supported_decl target md /\ plain_decl target md` (the `rel_block` branch;
    `rec_args_ok` via `nondep_rec_args_ok`).
  - `nested_compiled_target_checked_supported Σ`: the same, with constructor
    validity read off the production check `Alli (nested_body_check ..)`
    (`nested_body_checks_valid`).
  - `nested_compiled_target_block_shape sel`: `block_shape target md sel` for
    **every** selection, including the M5 copy selection.
  - `nested_compiled_target_on_inductive` and `nested_compiled_target_environment`
    (`wf` of the extended env × `on_inductive` × supported/plain × block shape).
  - `NestedSupportedTargetModel.nested_compiled_target_model`: `wf × env_model`
    of the extended env. This is `nested_declaration_model` with its
    `supported_declb`/`plain_declb` premises discharged.
  Regressions (in `NestedSupportedTargetTests.v`): rose/list (`nmd_rose`),
  Box→Tree (`nmb_block`) and Box→Rose→Tree (`nrs_mutual`) are MVP-shaped by
  computation. The generic theorems give their support, their
  copy-selection shape, and (for `nrs_mutual`) `on_inductive`.
  Remaining:
  (i) **Still open.** The typing premises of the production check (`nested_binders_typed`,
  `nested_body_check`, i.e. `ncc_typed`, `ncc_indices`, `nbc_sorts`) are still
  caller premises. They are not derived from the source `on_inductive` under
  `uniform_comparison_positivity_criterion`. That also needs a theorem
  connecting the generic compiler output (`NestedGenericCompilation`) to
  `nested_declaration_block` views, for `nested_supported` sources.
  Assessment: the repository has no typing-transport theorem for renaming a
  global inductive (source `kn` ↦ `target`, container `C` ↦ copy) or for
  instantiating container parameters inside the arities environment
  `arities_env Σ target md`. So `ncc_typed`, `ncc_indices` and `nbc_sorts`
  cannot be read off the source derivation without first proving such a
  transport lemma over PCUIC typing (with variance and universes). For the
  same reason there is no end-to-end "source `on_inductive` ⇒ target
  installed" theorem yet. The end-to-end statements available are
  `nested_compiled_target_model` (typing premises supplied by the caller)
  plus `nested_compiled_block_realization`.
  Round 3 (2026-11-07): **environment side of the renaming transport done,
  typing transport still open.** `theories/NestedInductiveRenaming.v`
  (renaming `f : kername -> kername` acting by `nested_map_names f`, the
  safechecker's syntactic renaming, which already commutes with
  lift/subst/subst_instance/fix_subst/unfold_fix/expand_lets/iota):
  - `rename_agree Σ Σ'`: every inductive `kn ↦ m` of `Σ` is declared at
    `f kn` with `rename_mib_agree m m'` (finite, npars, universes, variance
    equal; params renamed; every body of `m` renamed at the same index —
    `m'` may have extra bodies, e.g. the appended copies); constants renamed
    (`map_constant_body`); universes `⊂_cs`; retroknowledge extends.
  - `rename_consistent_instance`, `rename_wf_sort` (universe judgements
    transfer, via a universe view and `lookup_agree`),
    `rename_declared_constant/_inductive/_constructor`.
  - `rename_ind_telescope`, `rename_cstr_telescope`, `rename_cstr_node_type`,
    `rename_fix_context`, `rename_subst_telescope`, `rename_context_app`,
    `rename_context_assumptions`; `rename_ctx_inst` (ctx_inst transfers along
    any judgement commuting with renaming).
  - `rename_agree_add`, `rename_agree_arities_env`: agreement extends to the
    staged environments `arities_env Σ src m` / `arities_env Σ' (f src) m'`
    (target fresh), i.e. exactly the environments of `ncc_typed`.
  Round 4 (2026-11-07): **typing transport under renaming done.**
  - `theories/NestedInductiveRenamingCases.v`: renaming commutes with
    `it_mkProd/Lambda_or_LetIn`, `app_spine`, `lift/subst/subst_instance/
    expand_lets/smash_context`, `to_extended_list`, `inst_case_context`,
    `ind_predicate_context`, `cstr_branch_context`,
    `case_predicate_context`, `case_branch_type`, `case_motive`,
    `case_type`, `iota_red`, `make_projections`, `record_projections`/
    `record_eta`, `eta_record`, `constructor_fields_are_proofs`,
    `wf_predicate`, `wf_branches`.
  - `theories/NestedInductiveRenamingTyping.v`, section premises
    `rename_agree f Σ0 Σ'`, `f` injective, uniform prefix preserved
    (`prefix_agree`), `rename_rec_agree Σ0 Σ'`,
    `NoDup (map fst Σ'.(declarations))` (since Round 5; `guard_rename_stable`
    was dropped, see below):
    `typing_rename_all` (mutual, by `typing_convSpec0_ind`, all 15 typing
    and all convSpec0 cases incl. iota_rel/iota_irrel/fix/cofix_proj/
    delta/proj/quot_lift/quot_ind/PI/η_fun/η_record) and its corollaries
    `typing_rename_inductives : Σ ;;; Γ |- t : T ->
    (Σ',φ) ;;; rename_context f Γ |- rn t : rn T`,
    `convSpec0_rename_inductives`, `wf_local_rename_inductives`.
    Helpers proved there: `csc_rn`/`cbt_rn` (case side conditions / branch
    typing), `wffix_rn`/`wfcofix_rn` (via `rename_check_one_fix`),
    `cindu_rn`/`cctru_rn` (global variance at renamed refs), `cumpred_rn`,
    `cumbrs_rn`, `cummfix_rn`, `cumprims_rn`, `obs_rn`, `primc_rn`,
    `rename_declared_projection_sig`.
  - Premises, precisely:
    Guard (Round 5, 2026-11-07): the former premise `guard_rename_stable`
    is **gone**. `GuardCheckerCorrect` now has a global-renaming law
    (pcuic `PCUICGuardSpecification.v` /`PCUICGuardObligations.v`):
    `guard_rename_inductives_condition` (fix and cofix: under
    `rename_inductives_agree f Σ Σ'`, acceptance transfers to
    `nested_map_context f Γ` / `map (nested_map_def f) mfix`) and
    `guard_obligations_rename_inductives` (if the renamed source
    obligations are typed in the target, the target obligations are exactly
    `map (rename_ob f)` of the source ones). `rename_inductives_agree`
    (pcuic `PCUICInductiveRenaming.v`) = `rename_agree` + `f` injective +
    `uniform_prefix (f kn) m' = uniform_prefix kn m` on matched blocks. The
    typing file assumes the last two as section premises `injective` and
    `prefix_agree`, builds `rename_ria`, and derives `rename_fix_guard`,
    `rename_cofix_guard` and `obs_rn` from the laws. Why these conditions:
    the structural guard tests inductive names for equality (so a
    non-injective `f` can add an IH and change the obligations), and it
    reads `uniform_prefix` over all bodies of the block (so appended
    bodies can lower the prefix and make the guard reject); counterexamples
    for both were built. The law is proved for `structural_guard_checker`
    (`safechecker/theories/template-typechecker/GuardChecker/PCUICFixShapeRenameInd.v`) and the
    trivial guards. `rename_agree`/`rename_mib_agree`/`rename_cstr`/... and
    `nested_map_names`/`nested_map_def`/`nested_map_context` now live in
    pcuic (`PCUICInductiveRenaming`, `PCUICInductiveRenamingFacts`);
    `NestedInductiveRenaming.v` reuses them (`rename_context` is an
    abbreviation for `nested_map_context`) and
    `NestedInductiveRenamingCases.v` re-exports
    `safechecker/theories/template-typechecker/PCUICNestedRenamingCases.v`.
    `prefix_agree` (Round 6, `theories/NestedInductiveRenamingPrefix.v`):
    on the staged environments of `ncc_typed` it is automatic. A staged
    block `arities_decl m` has no constructors, so `uniform_prefix kn
    (arities_decl m) = ind_npars m` (`uniform_prefix_arities`), and
    `prefix_agree_arities_env` extends `prefix_agree_on f Σ Σ'` to
    `add_global_decl Σ (src, arities_decl m)` /
    `add_global_decl Σ' (tgt, arities_decl m')` whenever `f src = tgt`, only
    `src` maps to `tgt`, and the parameter counts agree, whatever extra
    bodies (copies) `m'` has. `prefix_agree_on_fixed` gives the base case
    for a renaming that fixes the base environment. On *full* declarations
    `prefix_agree` is false in general for compiled targets: the compiler
    (`canc_recursive`, then the marker) rewrites the uniform prefix of a
    recursive occurrence to the canonical parameters but keeps the other
    arguments, so the target prefix can be larger (a direct source field at
    a convertible, syntactically different parameter) or smaller (a nested
    occurrence whose non-recursive arguments are not syntactically the
    parameters) than the source one. Only the arities case is needed for
    the constructor typings.
    `rename_rec_agree`: `check_recursivity_kind`/`check_no_projections`
    transfer from `kn` to `f kn`. Needed because `m'` may have extra bodies.
    Discharged by `rename_rec_agree_of_lengths` when the renamed blocks
    have the same number of bodies.
    `NoDup` of the target names: `declared_minductive` is `In`-based, so it
    is needed to read `lookup_env`. It holds for any `wf Σ'`.
  Round 7 (2026-11-08, `theories/NestedStagedTyping.v`): the staged typing
  premise `nested_binders_typed (arities_env Σ target md) [] params` is
  **derived**. `nested_declaration_arities_checked` (the arities of a
  checked block are an `on_inductive` `arities_decl`, from
  `nested_binders_typed Σ [] params` and `nbc_arity`/`nbc_relevance`),
  `nested_arities_env_wf` (the staged environment is `wf`),
  `nested_arities_extends`, `nested_binders_typed_weaken` (needs
  `GuardCheckerCorrect`), `nested_staged_binders_typed`, and
  `nested_declaration_environment_checked_unstaged`. In
  `NestedSupportedTarget.v`: `nested_compiled_target_environment_unstaged`
  and `NestedSupportedTargetModel.nested_compiled_target_model_unstaged`
  (instantiated at `structural_guard_checker_correct`), i.e. the M3 target
  theorems with only `nested_binders_typed Σ [] params` and the body checks
  as typing premises. The base premise itself follows from the source:
  `nested_binders_typed_of_wf_local` (converse of
  `nested_binders_context_typed`) and `nested_binders_typed_of_on_inductive`
  (`onParams` of any `on_inductive` whose parameters are
  `nested_binders_context bs`). What remains of the typing premises is the
  body check (`nbc_arity` is generic; `ncc_typed`/`ncc_indices`/`nbc_sorts`
  need the field-by-field transport of (4)).
  Still open: (4) container ↦ copy is **not** a pure renaming: `tInd C u [A]` becomes
  `tInd copy u' pars` (arguments change), so (ii) of the task — substituting
  the container's uniform parameters in `arities_env` — needs a separate
  "saturated node replacement" transport on top of renaming (instantiate
  the container's parameters by `subst (List.rev args)`, then rename; the
  instantiation step is `PCUICSubstitution` on the container's constructor
  types). Consequently `nested_binders_typed`/`ncc_typed`/`ncc_indices`/
  `nbc_sorts` for the compiled target, the `NestedGenericCompilation` ↦
  `nested_declaration_block` link, the end-to-end theorem without caller
  typing premises, and general `pars_fit` all remain open.
  (ii) **Done for the M5 interface (2026-11-07, round 2)**, in
  `theories/ModelNestedSupportedCorr.v` (+ `ModelNestedSupportedCorrTests.v`).
  A copy specializes a container occurrence `tInd C u args` when it passes the
  decidable certificate `nested_copy_certb kn md selc kt mt selt copies args`.
  The certificate compares the container classification with the copy
  classification, field by field. A recursive field must map to a recursive
  field along `copies`. A function field must keep its sorts, and its domain
  must be `subst (List.rev args) q X` with `X` scoped
  (`wfm _ (q + npars) X`). A fixed field must be the scoped container field
  under `subst (List.rev args) q`. Theorems (functor
  `ModelNestedSupportedCorr`):
  - `nested_fixed_field_corr`: interpretation commutes with the parameter
    substitution (`interp_subst` + `interp_closed`), given
    `nested_copy_parameters` (the container parameter values `As` are the
    interpretations of `args` in the target parameter environment).
  - `nested_compiled_blocks_corr`: `nested_copy_certb .. = true -> blocks_corr ..`.
  - `nested_compiled_block_realization b j`: certificate + `pars_fit` on both
    sides + `nth_error copies b = Some j` give
    `block_original Σ kt j u v Bs ≡ block_original Σ kn b u v As`.
  - `nested_copy_parameters_of_args`: builds `As := map (interp ..) args` for
    containers with assumption parameters.
  Regressions: `nsc_rose_realization` (the list copy of `nmd_rose` ≡ `list`
  at `Tree`), `nsc_box_realization` (the Box copy of `nmb_block` ≡ `Box` at
  `TreeM`) and `nsc_three_box_realization` (the Box copy of `nrs_mutual` ≡
  `Box` at the Rose copy). The certificates are decided by `vm_compute`.
  `pars_fit` is discharged semantically: the target family is small
  (`block_family_small`) and the abstract instance is stable. Only
  `declared_minductive` hypotheses on the container and the target remain
  (section context, not axioms).
  Limits of (ii):
  - The occurrence is read at the target's universe instance (`uc = ut`).
    Monomorphic blocks satisfy this. A different occurrence instance needs
    `interp_subst_instance` on the fields.
  - The Rose copy of Box→Rose→Tree is not certified. Its field
    `Box (Rose A)` is fixed in the container but recursive (copy) in the
    target, which is the circular case of M5 item (1) and needs M6.
  - `pars_fit` for a general MVP source is left to the caller. It is
    discharged only in the regressions (parameter-free targets, `Type0`
    container parameter).
  - The certificate is checked per block. There is no theorem saying that
    every MVP source's compiled copies pass it, because that is the missing
    compiler link of (i).
  (iii) Beyond the MVP (open or dependent captures, indices, Prop
  containers), (i) and (ii) depend on M2 / restriction R.
- **M4** signature obligations transported from typing (monotonicity,
  smallness of non-recursive data, child indices, constructor injectivity).
  Done when they hold without caller premises.
- **M5** N-ary joint fixed point (generalize `ModelNestedFinitePair.v`).
  `completed_container_realization` by induction on the positivity
  derivation, plus smallness of the completed family. Done when every
  `nested_supported` block gets a realized family.
  *Partially done* (2026-11-07, branch `setmodel-m5`). Delivered:
  - `ModelNestedFiniteFamily.v` (N-ary decomposition). In the context of a
    declared finite target, a `main` family, and copies selected by
    `copies : nat -> bool` with `copies main = false`:
    `finite_family_nested_main a : a ∈ completed main ↔ nested_main
    finite_family_main finite_family_copy a` (the joint lfp of the copies is
    the inner nested container), and `finite_family_at_completed j a :
    copies j = true -> (a ∈ completed j ↔ nested_lfp (finite_family_copy
    (∈ completed main)) (j,a))`. Also `finite_family_nested_induction`, list
    versions `finite_family_list_nested_main`/`finite_family_list_at_completed`
    (copies indexed by `nth_error copies b`, `~ In main copies`), the pair
    as an instance (`finite_family_pair_nested_main`: same `nested_main` as
    `ModelNestedFinitePair` with `copies := Nat.eqb copy`), and
    `finite_family_main_small`.
  - `ModelNestedContainerRealization.v` (generic realization for
    first-order containers). `container_source_shape kn md templates`
    describes an arbitrary, possibly mutual, container block with `n`
    uniform `Type`-sorted parameters, no indices, Monomorphic, informative,
    and non-dependent fields, each either a parameter `cr_param p` or a
    body of the block at the same parameters `cr_self b` (one field list
    per constructor and body in `templates`). Semantics:
    `container_original_fixed_point As b x : #|As| = n -> (small As) ->
    x ∈ g_ind (mkInd kn b) [] v As ↔ nested_lfp (container_operator
    templates (container_params As)) (b,x)`. These are proved once for
    every such shape, from `em_ind`/`em_rec`, by induction on the
    constructor telescopes. Copy side: `container_copy_shape families
    templates params copies` (body `b` is copied as family `nth b copies`,
    with parameter `p` sent to family `nth p params`).
    `completed_container_copy` gives `completed_container_realization b j :
    nth_error copies b = Some j -> completed j ≡ container_original Σ kn v
    b (map completed params)`, the original container evaluated at the
    completed families. `completed_container_small` gives smallness at
    `type0`. These generalize `completed_polynomial_set` /
    `completed_polynomial_equivalence` (one parameter, one body) and the
    Box half of `completed_rose_realization`.
  - `ModelNestedContainerRealizationTests.v`: `family_rose_realization` /
    `Example family_rose_regression` re-derive `completed_rose_realization`
    from the N-ary theorem. The old theorem is kept. Because of generative
    functor instances, the statement is restated with this instance's
    `finite_completed`. `completed_box_container_realization` /
    `completed_box_container_small` instantiate the generic theorem on
    `nmd_parameter_block`.
  Superseded remaining list of the first round: (a) closed-capture fields,
  (c) non-`type0` sorts and (d) the `nested_container` link are closed by
  the second round below; (b) is only partly closed.
  *Second round* (2026-11-07), `ModelNestedBlockRealization.v` +
  `ModelNestedBlockRealizationTests.v`, works on the declaration directly
  (no templates):
  - `block_shape kn md sel`: monomorphic, assumption parameters with
    `#|ind_params| = ind_npars`, selected bodies non-propositional,
    index-free, with `nondep_fields 0 (rev cstr_args)`. The link is
    `nested_container_block_shape : nested_container md md.(ind_npars) = true ->
    ind_universes md = Monomorphic_ctx -> block_shape kn md sel`, and
    `finite_target_block_shape` covers every finite target.
  - Fields are classified by `uniform_rec` (a uniform occurrence of a
    selected body at exactly the block parameters). Every other field is read
    by its fixed semantics in the parameter environment `block_env`, which is
    sound because of `nondep_fields` (`interp_noccur` with
    `noccur_between_sub`). That covers parameters, closed captures, closed
    function types, earlier inductives, and unselected bodies of the same
    block.
  - `block_fixed_point As b x : #|As| = npars -> pars_fit g md w As ->
    sel b = true -> x ∈ block_original Σ kn b v As ↔ nested_lfp
    (block_operator Σ kn md sel v As) (b,x)`, for any parameter types and any
    informative sort.
  - `block_family_small`: `block_original Σ kn b v As ∈ 𝕍 (lvl w
    body.(ind_sort))` at the *declared* sort (via
    `modeled_completed_family_small`; needs `ind_informative body`).
  - `blocks_corr` (the M3 interface): a copy map `copies` from container
    bodies to target bodies. Constructor lists match pairwise, and so do
    fields: recursive goes to recursive along `copies`, and any other field
    has equal fixed semantics.
    `block_transport_fwd/bwd` and `block_realization b j : blocks_corr ... ->
    #|As| = npars_c -> pars_fit As -> #|Bs| = npars_t -> pars_fit Bs ->
    nth_error copies b = Some j -> block_original Σ kt j v Bs ≡
    block_original Σ kn b v As` hold between *arbitrary* block shapes, not
    only finite targets. A general compiled target with parameters and
    capture fields fits directly.
  - `completed_block_realization`: the instance with a completed finite
    target and any `nested_container` block, and `completed_block_small`.
  - Tests: `completed_box_block_realization` / `completed_box_block_small`
    re-derive the Box realization from `nested_container` alone
    (`box_nested_container` by `reflexivity`, `box_blocks_corr` by
    computation).
  *Third round* (2026-11-07), same files, generalized in place (the
  second-round statements are kept as special cases; all take a universe
  instance `u` now, the Box tests instantiate it at `[]`):
  - Universe polymorphism (*extended*, not restricted): `block_shape`
    no longer has a monomorphy field, and `nested_container_block_shape :
    nested_container md md.(ind_npars) = true -> block_shape kn md sel` has no
    `Monomorphic_ctx` hypothesis. The Block section takes `φ`, `u` and
    `instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u`. A
    recursive occurrence is the block at its abstract instance
    (`uniform_rec kn sel (abstract_instance univs) ...`), read at
    `subst_instance_valuation u v` and identified with `g_ind _ u v` by
    `abstract_ind_stable` (from `inst_agree_abstract` and `genv_ok`).
    `block_original Σ kn b u v As := g_ind (mkInd kn b) u v As`.
    `block_fixed_point`, `block_family_small`, `block_realization` (with
    independent instances `uc`/`ut` for container and target) and
    `completed_block_realization`/`completed_block_small` hold at every
    consistent instance. No change to `SupportedNestedSpec` was needed.
  - Π-recursive fields: `classify_field` returns `fk_rec b` (uniform
    occurrence), `fk_pi na s1 s2 X b` (a field `X -> C_b A` with `X` not
    mentioning the earlier fields, which `nondep_fields` guarantees, and a
    non-propositional codomain sort), or `fk_fixed`. `block_field` reads
    `fk_pi` as `a ∈ D ⇒ 𝕍 m ∧ ∀ d ∈ D, P (b, setAppArr D (𝕍 m) a d)` with
    `D` the fixed semantics of `X` and `m` the product level. The
    `block_recursion` step (leastness) feeds `em_rec`'s `rec_ih` the
    one-binder telescope element `⟨d;∅⟩` (`pair_in_dsetp`, `app_graph`).
    `field_corr` has an `fk_pi`/`fk_pi` case (copy relation, equal level,
    equal domain semantics), transported by `pi_field_transport`.
    Examples `classify_pi_example`/`classify_rec_example`/
    `classify_fixed_example`.
  - Non-informative bodies: `block_family_small_selected (wellformed) As b
    body : sel b = true -> nth_error bodies b = Some body -> pars_fit ->
    block_original ∈ 𝕍 (lvl w body.(ind_sort))` for *every* selected body
    (a constructorless body is empty by `em_noctors`, hence small by
    `empty_in_univ`; an informative one uses `modeled_completed_family_small`).
    `completed_block_small` no longer needs `ind_informative`.
  Remaining for M5:
  (1) Nested-through fields inside the container, e.g. `list (C A)` in
  `C`. Such a container is itself nested, so under `only_supported_nested`
  it is `nested_supported` and its semantics is given by *its own*
  realization (M6 of the earlier block). `block_fixed_point` still holds
  for it (the field is `fk_fixed`, read by its fixed semantics, which
  mention `g_ind C`). But a transport where the target turns `list (C A)`
  into a copy family needs (a) an inner-container case in `field_corr`
  relating `list (C A)` to an inner copy family, and (b) leastness through
  `list`. (b) cannot come from `em_rec` alone: `rec_ih` only gives
  hypotheses for fields whose head (after `decompose_prods`) is the block
  `kn` itself, not for `tInd list [tInd C ..]`. The missing ingredient is
  the inner container's realization, by declaration order:
  `list (g_ind C As) ≡ copy family` from `completed_block_realization` for
  `list`, plus the nested induction of C through it, which is M6's
  `nested_block_ok` for the earlier block. Plan: once M6 gives a nested
  earlier block `C` a realized model, reduce `C` to its compiled target
  (no nested fields left, only `fk_rec`/`fk_pi`/`fk_fixed`), then compose
  realizations (`block_realization` is transitive through targets).
  (2) M3 must provide, for its compiled target: `block_shape` with the copy
  selection (automatic for finite targets via
  `finite_target_block_shape`), `pars_fit` at the target parameters, and
  `blocks_corr` against each nested container occurrence. Field by field,
  that means: recursive goes to recursive along `copies`, Π goes to Π with
  equal domain, and any other field has equal fixed semantics.
  Prop/SProp containers stay out of the MVP.
- **M6** nested branch in `ind_of`/`ctor_of`/`branch_of` (`ModelGlobal.v`).
  `rm_ind/ctor/branch/rec` give `nested_block_ok`, the analogue of
  `block_ok_of` (`ModelBlocks.v:94`). Done when a nested block extends a
  realized model.
- **M7** nested case of `env_model_wf_gen`, discharge of
  `nested_model_obligations`, obligation-free public theorems, and fixtures
  checked by `vm_compute`.

Dependencies: M1 → M2 → M3 → M4. M5 runs in parallel. M6 needs M4 and M5.
M7 needs M6.

### MVP restriction (`nested_supported`, first version)

As implemented in `SupportedNestedSpec.v`: `rel_block` (all sorts in Type,
lets free of the block, `rec_args_ok`, so later arguments do not depend on a
nested argument), block-free parameters, and constructor assumptions that
are block-free, `prod_ind_shape`, or `nested_occ`. A nested occurrence is
`tInd container u args` where:

- `container` is declared **earlier** and is not the block;
- `ind_npars = ind_npars_rec = #|ind_params| = #|args|`, and the params are
  assumptions (all uniform, empty open context);
- no indices, sorts in Type, and constructor fields are assumptions that do
  not mention earlier fields (`nondep_fields`);
- each argument is a direct `tInd (kn,_) _ pars` with block-free `pars`, or a
  closed block-free term (closed capture).

In the MVP route (`mvp_env_okb`), a `nested_occ` field is a copy key only
from the first genuine occurrence (one that mentions the block) of its
constructor on (`mvp_first_occ`). Earlier block-free fields, such as
`n : nat` or `l : list nat`, are plain fixed fields (G13 fix, 2026-11-08,
see "G1 part: classification fix").

Restrictions R2 and R3 moved to the capture-route note below (G0,
2026-11-08). They are not part of `mvp_env_okb`.

**Capture route (historical, not on the route-(B) critical path).** Two more
restrictions were added to `nested_supported` for the old capture route
(`SupportedNestedSpec.v`/`SupportedNestedDec.v`, `NestedCaptureCertificates.v`,
`NestedFaithfulAnnotations.v`, `NestedRigidExpansion.v`,
`NestedRigidSources.v`, `NestedRigidCaptures.v`, `NestedCopyCaptures.v`).
Route (B) (`ModelNestedEnv.v`, `NestedEnvConsistency.v`) uses none of them:
`mvp_env_okb` (`ModelNestedEnv.v:115-144`) contains neither R2 nor R3, and
no route-(B) file imports these files. All-like containers are excluded by
"no indices" (`mvp_source_shapeb`, `nested_container`), not by R3. The
files stay in the build. They are kept for reference and still compile.

- (R2, restriction added 2026-11-07) `nested_annotations_faithful`: every
  parameter and constructor argument type satisfies `faithful_syntax 0`
  (annotation caches read only locals bound inside the term, or the subterm
  is closed). This excludes, e.g., a direct parameter `F A` whose cached
  domain type mentions a parameter.
- (R3, restriction added 2026-11-08) `nested_rigid_sources`: parameter,
  constructor and argument types of the block are `rigid_source`s (no
  constant, application, let, case, projection, fixpoint; abstraction
  caches closed above their binder) mentioning only the block and
  `rigid_containers` (containers whose smashed parameters and constructor
  sources are rigid over themselves and earlier rigid containers,
  hereditarily). Generalisation planned (see M2 Round R2d).

Smallness of captures is not syntactic and is left to the model (M4). The
container itself need not be plain: Rose-through-Box then Tree-through-Rose
is accepted. Later versions: abstract nonuniform params, indices, dependent
fields, captures mentioning variables.

### Guard check (2026-11-07): no recursion through containers

The structural guard used by `ConsistencySpec.v`
(`structural_guard_checker`, `safechecker/theories/template-typechecker/GuardChecker/PCUICStructuralGuard.v:103`;
`GuardDef.structural_guard Fix = FixShape.skeleton_accepted`, l.55-58,
CoFix rejected) **cannot** recurse through a nested container:

- `PCUICFixShape.v:472-489` (`ih_entries_at`): an argument gets induction
  hypotheses only when its declared type decomposes to `tInd ind' _ _` with
  `kn == ind'.(inductive_mind)` (l.475), i.e. a direct occurrence of the
  block being recursed on. A field `list rose` has head `list` and gets
  `Some []` (l.486-487), so no IH.
- `PCUICFixShape.v:542-564` (`branch_call`) and `find_ih` (l.514-536): a call
  is accepted only on a variable bound by the current branch
  (`k + nih <= jj < k + nih + nB`) that has an IH. Every occurrence of a
  block function goes through this check (`abstract`, l.358). So
  `map f l`, or an inner `fix g` over the list calling `f x` on an element
  `x` bound by `g`'s match, is rejected.
- `PCUICFixShape.v:638-660` (`fix_obligations_lk`): all definitions of a
  block recurse on the same inductive block (`fs_ind.(inductive_mind) == kn`),
  so the mutual `fix f (t : rose) … with g (l : list rose) …` encoding is
  rejected too.

**Consequence:** fixpoints over a nested block recurse only on direct
recursive arguments, and container fields are opaque data for `fix`. M6's
weak induction (`rm_rec` over direct recursive arguments) is enough. No guard
restriction or eliminator translation is needed. If the guard is ever
extended to recurse through containers (as Coq's recargs trees do), M6 has
to be revisited.

### Open decisions

- Dependent container fields: extend `rec_args_ok`/`rel_block` to the
  compiled target, or keep excluding them (current choice).
- Indexed containers (excluded for now).
- Universe level and smallness without cumulativity (`conv_Sort` is
  Conv): a captured type may live above the constructor-value universe.
- SProp/Prop nested blocks (excluded: `rel_block` requires Type).
- Template-inductive container instances (the instance `u` of `nested_occ`
  is not inspected).
- Guard: see above. No recursion through containers, so nothing to decide
  unless the guard changes.
- **M6 direct route: closed (2026-11-08).** The idea was to keep
  `ind_of`'s generic `block_lfp` for nested blocks and only add a nested
  case to `mpos_arg`/`pos_arg_mono`, under monotonicity of the container's
  interpretation in its parameter. That monotonicity is false for the
  current global interpretation:
  `ModelNestedUniverseGuardTests.actual_box_not_covariant_on_bounded_candidates`
  and `actual_nested_block_not_monotone`/`actual_nested_lfp_loses_inhabited_node`
  (GuardBox/GuardTree: under EM, `block_lfp` loses `node (wrap leaf)`).
  GuardTree is inside the restricted fragment, R2 and R3 included
  (`guard_tree_nested_supported`, `guard_tree_rigid` in the same file, both
  by `reflexivity`). The cause is the parameter-size guard of the
  container's semantics (`pars_fit`: `A ∈ 𝕍 n`, while the large candidate
  fibre is `𝕍 n ∉ 𝕍 n`), not syntax. So no decidable syntactic
  restriction excludes it. Repairing the direct route would mean changing
  the global semantics (candidates with small fibres, whose least fixed
  point is not small impredicatively), so the plan stays with route (b):
  realization through the compiled plain target (M3 transport, M5 chaining).
  Route (b) work breakdown, for the next sessions:
  (b1) an explicit MVP compiler `mvp_compile Σ kn md` (originals = source
  bodies with container occurrences replaced by copy references; one copy
  per container body, with fields `subst (rev args) q` of the container
  fields as in `nested_copy_certb`). Prove that it satisfies
  `nested_copy_certb` and `nested_mvp_targetb`.
  (b2) typing of the originals' fields: block-free fields and the
  container arguments by `typing_rename_inductives` from the source arities
  env to the target arities env. `rename_mib_agree` allows trailing bodies
  (the copies), so `rename_agree_arities_env` + `prefix_agree_arities_env`
  apply. Copy references are typed by `type_Ind` against the target
  arities.
  (b3) typing of the copies' fields: `PCUICSubstitution` instantiation
  of the container's `on_constructor` typing at the (renamed) arguments,
  plus `type_Ind` for the recursive container fields. Sorts:
  `conv_Sort` is Conv, so the copy sort must be the source sort, which is
  enforced by the compiler.
  (b4) `nbc_sorts`/`ncc_indices` (no indices in the MVP: trivial ctx_inst
  over `[]`), then the end-to-end target theorem from
  `nested_compiled_target_environment_unstaged`.
  (b5) `pars_fit` for the copy selection, then M5 chaining for containers
  that are themselves nested (the Rose copy of Box→Rose→Tree), and M6/M7
  through the target.
  Progress on (b1) (2026-11-08): `NestedMvpCompile.v` defines the total
  compiler `mvp_compile Σ kn target md` (occurrence keys
  `(container, instance, args lowered and renamed kn ↦ target)`, deduplicated;
  one copy per container body; `mvp_classify` mirrors `classify_field`;
  `mvp_view_of_term` turns target references into `nfv_recursive` /
  `nfv_product`, with `mvp_view_of_term_target` showing the view denotes the
  term back; `mvp_spine_below` with lift/subst lemmas).
  `NestedMvpCompileTests.v`: on GuardTree it reproduces the constructor types
  of the hand-written `nmb_block` and satisfies `nested_mvp_targetb`.
  `ModelNestedMvpCorr.v` (functor): `classify_mvp`, `uniform_rec_mvp`,
  `classify_canonical(_pi)`, `classify_spine_fixed`, and the field-level
  certificate `mvp_copy_field_certb` (each copy field passes
  `nested_field_certb` with copies `o + base + b` and selection `o <=? j`).
  Premises: container field `wfm` at `q + npars`, `no_ind_occ target`,
  own-block references below the body count (`mvp_container_fields_ok`), and
  occurrence arguments naming the target only at original bodies.
  (b1) DONE (2026-11-08, commits ffd7893fd, 71d487120, 51a26125c):
  - `ModelNestedMvpCorr.v`: `mvp_copies_nth` / `mvp_compile_body` (the
    body of `mvp_compile` at `o + (mvp_base k + b)` is the compiled copy of
    container body `b`), `mvp_copy_fields_certb`, and
    `mvp_compile_copy_certb` (`nested_copy_certb` for one key, premises
    `hargs`, `In k mvp_keys`, `mvp_container Σ k = Some cmd`,
    `mvp_container_ok`). Whole block: `mvp_compile_copies_certb` under the
    decidable `mvp_occurrences_okb Σ kn target md` (per key: container
    exists, `mvp_container_ok`, and `forallb (mvp_spine_below target o) k.2`).
  - `NestedMvpTarget.v` (non-functor): `mvp_compile_targetb :
    mvp_source_okb md -> nested_mvp_targetb target md.(ind_universes)
    (mvp_params md) (mvp_originals ..) (mvp_copies ..)`. Container-side
    conditions come from `nested_occ` → `nested_container` (`mvp_keys_ok`).
    Syntax helpers: `noccur_between_nested_map_names`,
    `closedn_noccur_between`, `noccur_between_subst_closed`,
    `mvp_fields_nondep`, `mvp_fields_result`.
  - Documented restriction `mvp_source_okb md` (decidable): source bodies
    not propositional, constructors with `cstr_indices = []`,
    `nondep_fields 0 (rev cstr_args)`, and fields closed in the parameter
    context (`mvp_fields_closedb #|ind_params| 0`; the last is a typing
    consequence, derived in Task 4 by `mvp_fields_closed_typed`, so
    `mvp_env_okb` only checks `mvp_source_shapeb`). Non-propositional sorts already follow from `rel_block`;
    nil indices and non-dependency are genuine MVP restrictions (not in
    `nested_supported`). Test: `nmc_source_ok`, `nmc_mvp_general`
    (GuardTree).
  - (Task 4: now derived, `mvp_occurrences_okb_typed`; see the Task 4
    status entry.) Original derivation plan:
    `hargs` from `nested_arg kn` (direct occurrences: index < `o` from the
    declared source arities; block-free args: freshness of `target`, i.e.
    `no_ind_occ target` on the source); `mvp_container_ok`: `wfm` from the
    container's typing (wfm rejects tVar/tEvar/tCoFix/tPrim; needs an
    on_global_env-based lemma or an extra restriction), `no_ind_occ target`
    from freshness of `target` w.r.t. the earlier `Σ`, spine bound from the
    container's own `on_constructor` positivity/typing.
  (b2) PARTIAL (2026-11-08, commits fae11c6db .. b89258777), all in
  `NestedMvpTarget.v`:
  - `ncc_uniform` DONE: `mvp_compile_parameters` (every constructor of
    `originals ++ copies` satisfies `nested_constructor_parameters`).
  - `ncc_valid` DONE modulo one checked premise: `mvp_compile_valid :
    kn <> target -> mvp_source_okb md -> mvp_fields_okb Σ kn target md ->
    mvp_copies_validb Σ kn target md -> All (All nested_constructor_valid ..)
    (originals ++ copies)` (context `nested_binders_context (mvp_params md)`).
    - Originals are derived (`mvp_original_constructor_valid`,
      `mvp_original_field_valid`, `mvp_view_rec_valid`). New documented
      decidable restriction `mvp_fields_okb` (every source field is
      target-free and is either a `nested_occ` occurrence, kn-free, or a
      direct recursive shape `mvp_rec_shapeb`: products with kn-free
      domains ending in `tInd kn i (mvp_instance md) args`, `i < #bodies`,
      `#|args| = npars`, args kn-free). The rec-shape part is a typing
      consequence (full application at the abstract instance) but is kept
      decidable.
    - Copies: checked by the reflected decision procedure
      `nested_constructor_validb` / `nested_field_validb` (soundness
      `nested_constructor_validb_spec`), premise `mvp_copies_validb`.
      Not derivable from `nested_supported` alone: a target-mentioning
      occurrence argument substituted into a pi domain or into a
      non-spine position of a container field gives a non-retained
      domain. Deriving it needs a further restriction ("parameters of the
      container instantiated by direct occurrences occur only as whole
      fields or spine codomains"), i.e. the chaining condition of (b5).
    - Tests: `nmc_fields_ok`, `nmc_copies_valid` (GuardTree).
    - Helpers: `mvp_keys_complete`, `mvp_dedup_complete`,
      `mvp_fields_valid`, `mvp_retained`, `mvp_compile_original_body`;
      the copy-locating lemmas (`mvp_copies_nth`, `mvp_compile_body`) were
      moved here from `ModelNestedMvpCorr.v`.
  - `ncc_typed` NOT STARTED. Obstacles identified (2026-11-08):
    1. Base environment: `rename_agree mvp_rename Σ Σ` needs
       `rename_cst d = d` / `rename_mib_agree m m` for every earlier
       declaration, i.e. "a name fresh in a well-formed env occurs in no
       earlier declaration". No such lemma exists in pcuic; prove it from
       `on_global_env` (each decl typed in its prefix; `declared_*` of the
       fresh `kn` impossible) or add `all_ind_occ` freshness of `kn` and
       `target` over `Σ` as a decidable restriction.
    2. Per-field source typing: take it from `on_cargs`
       (`sorts_local_ctx (arities_env Σ kn md) ind_params (cstr_args) cunivs`),
       giving `j_decl_s` per field in `params ,,, earlier fields`; then
       `typing_rename_inductives` with `rename_agree_arities_env`
       (`rename_mib_agree (arities_decl md) (arities_decl mt)`: mt's first
       `#|bodies|` arities are the renamed source ones; mt has extra copy
       bodies, so also `rename_rec_agree` - `rename_rec_agree_of_lengths`
       does NOT apply, the kind/no-projection checks of mt's arities must be
       shown directly; they are trivial for `arities_decl`, which has no
       constructors) and `prefix_agree_arities_env` (npars agree).
       Non-occurrence fields: `rn t = nested_field_target .. (mvp_original_field ..)`
       by `mvp_view_of_term_target`.
    3. Occurrence fields are not renamings: `tInd C i ui args` becomes
       `tInd target (o+base+i) u params`; typing via `type_Ind` of the copy
       arity in `arities_env Σ target mt` plus applying the parameter
       `tRel`s; the sort is the container body sort at instance `ui`, so a
       sort restriction is needed (monomorphic containers, or the copy body
       sort `ind_sort` of the container must be `<=` the source field sort;
       use `type_Cumul`).
  (b2) `ncc_typed` PROGRESS (2026-11-08, commits 71eadc0b4, 8b3532c6c):
  - Obstacle 1 DONE (user decision: option a, no freshness restriction):
    new generic file `theories/FreshNameInvariance.v` (pcuic-independent of
    setmodel; can move to pcuic). `fixed_env_prop : env_prop fixedP Pj
    fixedPΓ` by `typing_ind_env`: a renaming `f` fixing every declared name
    (`fixes_names Σ f`) fixes every typed term, its type and its context.
    Corollaries `typing_fixed`, `fixed_env_rename_agree : wf Σ ->
    fixes_names Σ f -> rename_agree f Σ Σ`, `fresh_rename_agree` (f moves
    only undeclared names). Declaration part: `on_constructor_fixed`,
    `on_ind_body_fixed`, `on_inductive_fixed`, `on_global_env_fixed`.
  - `rename_rec_agree` for trailing copies DONE: `theories/NestedMvpTyping.v`,
    `rename_rec_agree_arities` (base fixed + arities blocks with same
    finiteness, target nonempty when source is), from
    `rename_rec_agree_add`, `rename_rec_agree_fixed`.
  - Occurrence-field sorts: checked premise `mvp_copy_sorts_okb`
    (NestedMvpTarget.v; container body sort literally equals the source
    field's `decl_sort`; no monomorphic restriction). Test `nmc_copy_sorts`.
  - BLOCKER (decision needed): typing STRENGTHENING. `ncc_typed` types each
    target field in `params ,,, earlier TARGET fields`. At an occurrence
    position the target context holds `tInd target (o+base+i) u params`
    where the source context (from `on_cargs`) holds the renamed occurrence
    `tInd C ui args'`. Later fields do not mention the variable
    (`nondep_fields`), but moving their typing derivations to the changed
    context is typing strengthening for an unused variable (derivations may
    go through intermediate types/conversions mentioning it). PCUIC here has
    no strengthening lemma (`NestedCaptureTyping.v` explicitly leaves it
    out), and no substitution trick applies (no closed inhabitant of the
    occurrence type). The same problem hits (b3): a copy turns the
    container's recursive fields into `tInd copy`, so later container
    fields change context. Options:
    (i) prove typing strengthening for unused variables in pcuic (large:
        needs the confluence-based argument for conversions);
    (ii) documented decidable restriction: in source constructors every
        occurrence field comes after all non-occurrence fields, and in
        container constructors every recursive field comes after all
        non-recursive ones (Rose `node : A -> list Tree -> Tree`, `list`
        `cons : A -> list A -> list A` pass; `node : list Tree -> nat -> Tree`
        fails); then later fields are occurrence/rec fields typed directly
        by `type_Ind` in any well-formed context, so no strengthening;
    (iii) change the compiled telescope (reorder fields) - breaks the
        field-by-field correspondence certificate, not recommended.
    Remaining (after the decision): `rename_mib_agree (arities_decl md)
    (arities_decl mt)` needs further documented restrictions: `ind_finite md
    = Finite`, `ind_variance md = None`, `ind_npars_rec md = #|params|`,
    `ind_indices = []` for every body (the compiled block hard-codes
    Finite / None / npars_rec = #|params| / no indices); `ind_npars =
    #|params|` and `params = rnc params` follow from `on_inductive`
    (`onNpars` with assumption params; `fixed_env_prop` on `onParams`).
  Next: (b2) `ncc_typed`, in the order 1, 2, 3 above; then (b3).

  (b2) DECISION + RESTRICTIONS DONE (2026-11-08, commit 7d21cc202):
  - User chose option (ii). `NestedMvpTarget.v`, section "Ordering and
    block restrictions": `trailingb` (falses then trues) with
    `trailingb_spec : reflect (exists n m, l = repeat false n ++ repeat true
    m)`; `mvp_occ_flags Σ kn c` (occurrence flags of `rev cstr_args`),
    `mvp_rec_flags C c` (fields mentioning container `C`);
    `mvp_occ_orderb`, `mvp_rec_orderb`, `mvp_containers_orderb` (over
    `mvp_keys`), `mvp_order_okb := occ && containers`, specs
    `mvp_occ_orderb_spec`, `mvp_rec_orderb_spec`,
    `mvp_containers_orderb_spec`.
  - Block facts: `mvp_block_okb md` (Finite, variance None, `ind_npars_rec =
    #|params|`, every body `ind_indices = []`), `mvp_block_okb_spec`.
  - Tests (NestedMvpCompileTests.v): `nmc_order_ok`, `nmc_block_ok`
    (GuardTree over Box), `nmc_rose_order_ok`, `nmc_rose_block_ok` (Tree over
    Rose over Box, env `nrs_env`), rejection `nmc_misordered_rejected` /
    `nmc_misordered_flags` (`node : Box Tree -> Type0 -> Tree`, flags
    `[true; false]`).

  (b2) `ncc_typed` - PLAN (kept for reference; now DONE, see the next entry):
  Resources found:
  - `MetaRocq.PCUIC.PCUICAbstractUniverseIdentity` (in the setmodel
    load path, built): `abstract_instance_consistent Σ : wf_ext_wk Σ ->
    consistent_instance_ext Σ Σ.2 (declaration_instance Σ)` and
    `abstract_instance_identity Σ u : wf_ext_wk Σ -> wf_instance Σ u ->
    u@[declaration_instance Σ] = u` (`declaration_instance Σ =
    Instance.of_level_instance (abstract_instance Σ.2)`, i.e.
    `abstract_ind_instance md` when `Σ.2 = ind_universes md`).
    `wf_ext_wk Σ = wf Σ.1 * on_udecl_prop Σ.1 Σ.2`.
    `subst_instance_id_mdecl` (PCUICUnivSubstitutionConv.v:1617).
  - NOT available in this pcuic: inversion lemmas (`inversion_Ind`,
    `inversion_Prod`; only `inversion_Prod_codom` in PCUICTelescopeWf.v),
    a `ctx_inst` lemma for `to_extended_list` (identity instantiation of a
    parameter telescope), typing strengthening.
  Steps:
  1. Generic `ctx_inst_extended_params`: for an assumption-only `Δ` and
     wf `Γ ,,, Δ ,,, Ξ`, `ctx_inst (typing Σ) (Γ,,,Δ,,,Ξ)
     (to_extended_list_k Δ #|Ξ|) (rev (lift_context #|Ξ| 0 Δ))`-style
     statement in the exact form of `rev (ind_telescope md body u)`
     (use `type_Rel`, `PCUICLiftSubst` simpl_lift/subst-lift lemmas,
     `PCUICCtxInst` `subst_telescope_*`). Note `mvp_params_at np q =
     to_extended_list_k (nested_binders_context params) q`
     (`mvp_fields_parameters` / `nested_binders_extended`).
  2. Trailing fields + result: with step 1, `abstract_instance_consistent`
     on `(arities_env Σ target mt)` (its `Σ.2 = ind_universes md`),
     the abstract-instance identity on `params` (closedu / identity),
     `nested_constructor_result_typed` (NestedMutualTyping.v:60) gives
     `nct_result`; the same for each trailing occurrence field (copy
     `tInd`, sort from `mvp_copy_sorts_okb` up to `@[u]` identity).
  3. Leading (non-occurrence) fields: `on_cargs` (sorts_local_ctx in
     `arities_env Σ kn md`) transported with `typing_rename_inductives`
     for the swap `kn <-> target` (injective), base agreement from
     `fresh_rename_agree` (kn, target undeclared in Σ), arities agreement
     `rename_agree_arities_env` with `rename_mib_agree (arities_decl md)
     (arities_decl mt)` (needs `mvp_block_okb`, params assumptions,
     `on_inductive_fixed`/`ind_arity_eq` for `ind_type`), prefix via
     `prefix_agree_arities_env`, recursivity via
     `rename_rec_agree_arities`. Relate swap and `mvp_rename` on typed
     terms: `fixed_env_prop` with `h := target ↦ kn` gives `rn h t = t`,
     then DONE (NestedMvpTyping.v): `nested_map_names_compose` (`rn g (rn h
     t) = rn gh t` when `g (h k) = gh k` pointwise; also gives
     extensionality), `mvp_swap kn target`, `mvp_swap_injective`,
     `mvp_swap_rename` (`rn (target ↦ kn) t = t -> rn mvp_swap t = rn
     mvp_rename t`). Leading fields are exactly the
     non-occurrence fields by `mvp_occ_orderb`, so their target context is
     the renamed source context (no strengthening).
  4. Copy constructors (b3): container fields before the recursive ones are
     substituted (`subst (rev k.2)`) from the container's own `on_cargs`;
     recursive (trailing, `mvp_rec_orderb`) ones by step 2.
  Then (b4) `nbc_sorts`/`ncc_indices` (indices are nil: `mvp_block_okb`,
  `nested_container`), and assemble
  `nested_compiled_target_environment_unstaged` with no typing premises.


  (b2) `ncc_typed` DONE for original constructors (2026-11-08,
  `theories/NestedMvpCtorTyping.v`, no strengthening needed):
  - `ctx_inst_rels`, `ctx_inst_params` (plan step 1: the parameter variables
    instantiate `rev Δ` for a closed assumption context Δ);
  - Section Env (Σ0 kn target md, `wf Σ0`, `on_udecl`, both names fresh,
    `kn <> target`, `on_inductive Σ kn md`, `mvp_source_okb`, `mvp_block_okb`,
    and the new documented decidable premise `forallb is_assumption
    md.(ind_params)`, already part of the MVP restriction "params are
    assumptions"):
    - renaming setup for `mvp_swap kn target` from the source arities
      environment to the target one: `mvp_rename_arities`
      (`rename_mib_agree` on the arities), `mvp_agree`, `mvp_prefix_agree`,
      `mvp_rec_agree`, `mvp_fresh_target`, then `mvp_typing_swap`,
      `mvp_lift_typing_swap`, `mvp_wf_local_swap`;
    - universes: `mvp_wf_ext_wk`, `mvp_sort_id`, `mvp_params_inst`,
      `mvp_consistent`; `mvp_type_ind` (plan step 2: `type_Ind` for any
      compiled body without indices, applied to the parameter variables);
    - `mvp_fields_typed` (plan step 3: induction on the fields, outermost
      first; leading non-occurrence fields come from `on_cargs`, transported
      by the swap, and the compiled context is `rnc` of the source prefix;
      trailing occurrence fields use `mvp_type_ind` on the copy and the sort
      from `mvp_occ_sorts_okb`; ordering from `mvp_occ_orderb`);
    - `mvp_original_ncc_typed (hord : mvp_order_okb ..) (hsorts :
      mvp_copy_sorts_okb ..) i b j c`: `nested_constructor_typed Σt target
      (abstract_ind_instance mt) #|mvp_originals| i b.(ind_sort)
      (nested_binders_context (mvp_params md))
      (mvp_original_constructor .. c).2` where `Σt = arities_env (Σ0,
      md.(ind_universes)) target mt`.
  Next: (b3) the same for copy constructors (container fields from the
  container's `on_cargs` with `subst (rev k.2)`, trailing recursive fields
  by `mvp_type_ind`), then (b4), (b5).

  (b3) BLOCKER ANALYSIS (2026-11-08, no code change; decision needed):
  Proof route for a copy constructor of key `k = (C, u, args')` (container
  `cmd`, `n = #|args'|`), field `d` at depth `q`, compiled type
  `subst (rev args') q tc` in `params md ,,, Ξt`:
  - container typing: `on_declared_minductive` (PCUICWeakeningEnvTyp.v)
    gives `on_inductive` at `(Σ0, ind_universes cmd)`; `on_cargs` is typed in
    `arities_env _ C cmd`, moved to `Σ0` by `typing_complete`
    (PCUICCompletion.v); then `Σ0 -> Σs` (`weakening_env` along
    `nested_arities_extends`) and `Σs -> Σt` by `mvp_typing_swap`
    (`rn t = t` on `Σ0`-typed terms by `typing_fixed`/`mvp_swap_fixes`);
  - lift by `#|params md|` is the identity (closed fields / closed params),
    then `PCUICSubstitution.substitution` with
    `subslet Σt (params md) (rev args') (params cmd)`; for leading
    (C-free, hence `mk_fixed`) fields `subst_context (rev args') 0 Ξ1` is
    exactly the compiled prefix, so no strengthening there;
  - trailing `mk_rec` fields by `mvp_type_ind`.
  Four gaps, each needs a decision (new restriction or new theory):
  1. ARGUMENT TYPING (main blocker). The `subslet` needs every key argument
     typed in `params md` ALONE. The only typing available is the source
     occurrence's (`inversion_tInd`, PCUICAlphaAdmissible.v) in
     `params md ,,, earlier source fields`; going to `params md` is typing
     strengthening again (also for `closedn 0` arguments). Options:
     (i) prove strengthening in pcuic (large);
     (ii) restriction: occurrence arguments are direct occurrences only
          (`direct_occ kn`, e.g. `list Tree`, `Box Tree`), typed in
          `params md` by `mvp_type_ind`, plus the decidable check that the
          instantiated container parameter type is literally
          `tSort (ind_sort body)` (conv_Sort is Conv-only);
     (iii) like (ii) but also admit closed arguments from a decidable
          self-typing fragment (e.g. `tInd I u []` of a parameterless,
          index-free body, `tSort`), typed by `type_Ind`/`type_Sort` in
          any well-formed context.
  2. UNIVERSES. `mvp_copy_field` uses the container fields without
     `subst_instance k.1.2`, so polymorphic containers give ill-typed
     copies. Either restriction `ind_universes cmd = Monomorphic_ctx`
     (then `typing_subst_instance_decl` at `[]` plus
     `abstract_term_identity` at `(Σ0, Monomorphic_ctx)` moves the typing to
     `(Σ0, ind_universes md)`), or change the compiler to apply
     `subst_instance k.1.2` (touches NestedMvpCompile, the certificates in
     ModelNestedMvpCorr/NestedMvpTarget, and the tests).
  3. `mk_pi` RECURSIVE FIELDS after another recursive field: the domain
     `X` is typed in the container context, whose earlier recursive fields
     are `tInd C ..`, while the copy context has `tInd target ..` there
     (strengthening again). Restriction option: container recursive fields
     are `mk_rec` only (or `mk_pi` only as the first recursive field).
  4. RECURSIVE FIELD SORTS: a trailing `mk_rec` field's `decl_sort` must be
     literally the referenced container body's `ind_sort` (decidable check,
     the container-side analogue of `mvp_copy_sorts_okb`).
  Recommended (smallest, decidable): 1(ii), 2 monomorphic, 3 `mk_rec`
  only, 4 checked; expected to cover the GuardTree/Box and Rose/list
  fixtures (to be confirmed by `nmc_*` tests once the checks exist).
  (b3) DONE (2026-11-08): `ncc_typed` for copy constructors.
  - Restrictions (user decision 2026-11-08), all decidable, in
    NestedMvpTarget.v "Copy restrictions": `mvp_copy_okb Σ kn target md`
    (spec `mvp_copy_okb_spec`), per key/container the conjunction
    `mvp_container_okb` of `mvp_monomorphicb` (container universes are
    Monomorphic_ctx), `mvp_args_okb` (key arguments are direct occurrences
    `tInd target j (mvp_instance md) (mvp_params_at #|params| 0)` and the
    container parameter they instantiate has type literally
    `tSort (ind_sort body_j)`), `mvp_rec_fields_okb` (container fields
    mentioning the container are `mk_rec`) and `mvp_rec_sorts_okb` (an
    `mk_rec b` field's decl_sort is literally body b's sort). Tests in
    NestedMvpCompileTests.v: GuardTree/Box and ListTree/list accepted,
    Rose (nested container: b5 chaining case), polymorphic list,
    wrong rec sort, wrong parameter sort rejected.
  - Theorem `mvp_copy_ncc_typed` (NestedMvpCtorTyping.v, after
    `Section Copy`): premises `mvp_order_okb`, `mvp_copy_okb` (+ the Env
    section premises). Route: container `on_cargs` (at
    `arities_env (Σ0,Monomorphic_ctx) C cmd`) -> `mono_complete_typing`
    (PCUICCompletion.typing_complete + universe instance []) -> weaken to Σs
    -> `weakening_typing` by md params -> `substitution` with the source-side
    arguments `map rn (rev k.2)` (`copy_subslet_src`, typed by
    `mvp_type_ind_src`) -> `mvp_typing_swap` to Σt (`copy_lead`). Trailing
    `mk_rec` fields: `mvp_type_ind` on the copy body. Generic induction
    `copy_fields_typed`.
  - KEY GENERALISATION ITEM: typing strengthening. With strengthening the
    direct-occurrence-only argument restriction (1ii) and the
    mk_rec-only restriction could be lifted (arguments closed in params and
    function-domain recursive fields). Monomorphic containers would be
    lifted by applying subst_instance in `mvp_copy_field`.
  (b4) DONE (2026-11-08): end-to-end target theorem, no caller typing
  premises. File theories/NestedMvpBodyCheck.v:
  - `nested_mvp_body_check_of` (generic): `ncc_indices` from
    `nested_mvp_targetb` (skipn of the result and body indices are nil, so
    `ctx_inst_nil`).
  - `mvp_check_ind_sorts` (generic): source `check_ind_sorts` transports
    to `Some (kelim or IntoAny)` for a non-propositional sort under a
    constraint subset; `mvp_fields_universes(_rev)` +
    `sorts_local_ctx_assumptions` / `on_ind_body_cunivs` identify
    `nested_constructor_universes` with the source `ind_cunivs`;
    copies go through `mono_constraints_subset`.
  - Section Env: `mvp_original_body_check`, `mvp_copy_body_check`,
    `mvp_bodies_check` (Alli over originals ++ copies, copy indices
    decoded by `mvp_copies_in_inv` + `mvp_dedup_nodup`),
    `mvp_params_valid` (closedness + `no_ind_occ_of_fixed` from
    `mvp_params_fixed`), `mvp_params_typed`, `mvp_compile_targetb_true`.
  - `mvp_compiled_target_environment` (gc/gcc generic) and
    `MvpCompiledTargetModel.mvp_compiled_target_model` (wf × env_model of
    the extended env). Premises: wf base (+ env_model), `on_udecl`, the
    source `on_inductive`, freshness of kn/target, `kn <> target`, and the
    decidable checks `mvp_source_okb`, `mvp_block_okb`,
    `forallb is_assumption ind_params`, `mvp_fields_okb`,
    `mvp_copies_validb`, `mvp_order_okb`, `mvp_copy_sorts_okb`,
    `mvp_copy_okb`.
  - Instance test theories/NestedMvpBodyCheckTests.v:
    `nmbc_guard_tree_target`, `NmbcModel.nmbc_guard_tree_model`
    (GuardTree over GuardBox; all checks by `reflexivity`; only wf/model of
    the base env and source `on_inductive` assumed).
  Next: (b5) `pars_fit` and Rose chaining.

- (b5) `pars_fit` DONE (2026-11-08), `theories/ModelNestedMvpParsFit.v`
  (functor `ModelNestedMvpParsFit Z C`, includes `ModelNestedSupportedCorr`).
  * `mvp_arg_ok_compiled` (outside the functor): an argument accepted by
    `mvp_arg_okb` (stated on the source block) is `tInd (mkInd target j)
    (abstract instance of mt) (mvp_params_at mt.npars 0)` with
    `nth_error mt.bodies j = Some body` and parameter type `tSort
    body.ind_sort`, for `mt := mvp_compile ...`.
  * Section `ParsFit` (generic target `kt mt` with `block_shape kt mt
    (fun _ => true)`, declared, `env_model`, `wf`, consistent instance,
    satisfying valuation): `mvp_target_arg_small` (such an argument denotes,
    in `penv g w mt Bs`, a member of `interp_sort w body.ind_sort`, via
    `block_args_interp` + `abstract_ind_stable` +
    `block_family_small_selected`), `mvp_target_args_tsat`,
    `mvp_container_pars_fit`.
  * `mvp_copy_pars_fit`: for `mt := mvp_compile Σ kn target md`, a key `k`
    with container `cmd` (assumption params, `#|params| = npars`) and
    `mvp_args_okb target md k cmd = true`, `pars_fit g mt w Bs` implies
    `pars_fit g cmd w (map (interp g w (penv g w mt Bs)) k.2)`.
  * Rose chaining (nested fields inside the container) needs no new work:
    it is excluded by the settled `mvp_copy_okb` restriction
    (`nmc_rose_copy_rejected`); container fields mention only the
    container's own block and its parameters.
  Remaining for b5-to-M6 glue: `pars_fit g mt w Bs` for the target itself
  is supplied by the caller (it is the source's parameter fit, transported
  along `mvp_params_context`).

- M6: route (B) chosen (coordinator decision, 2026-11-08). The plain
  `genv_of` and all existing proofs stay unchanged. A separate
  interpretation is used only for `nmo_model`.
  Done so far:
  * `ModelRealizedEnvironment` now includes `ModelNestedMvpParsFit` instead
    of `ModelNestedFinitePair`. Only the Include changed, which puts
    `realized_env_model`, the target realization and the `pars_fit` lemmas
    in one functor chain and avoids duplicated generative copies.
  * `mvp_compile_pars_fit` (`ModelNestedMvpParsFit.v`) closes the b5 gap:
    with assumption parameters and `npars = #|params|`, `pars_fit g md w Bs`
    implies `pars_fit g (mvp_compile ..) w Bs`, because the parameter
    telescopes are equal (`mvp_params_context`).
  * `theories/ModelNestedGenv.v`:
    - `mvp_target_name decls kn` is a virtual target name, with depth one
      more than every module path in `decls`/`kn`. Lemmas:
      `mvp_target_name_neq`, `mvp_target_name_fresh`.
    - Functor `ModelNestedGenv`: `block_step` (exactly `genv_of`'s block
      case), `nested_step g kn tg mt` (`mkInd kn i` ↦ target family
      `mkInd tg i`, likewise for constructors and branches), `plain_blockb`,
      and `genv_nested decls` (`block_step` when `plain_blockb`, otherwise
      `nested_step` over `mvp_compile rest kn tg md` with `tg :=
      mvp_target_name rest kn`).
    - Lemmas: `genv_nested_plain` (equal to `genv_of` when every block is
      plain), `const_step_ok`, `block_step_ok`, `nested_step_ok`,
      `genv_nested_ok`.
  * (B1) **DONE** (2026-11-08), `theories/ModelGenericBlocks.v` (module
    `ModelGenericBlocks.G`, section variable `{g : genv}`). Copy-and-
    generalize of `gself`/`block_ok`/`decl_ok` (now `block_ok Σr g kn m`,
    `decl_ok Σr g kn d`), `gV_agree_rest`, `block_projs_ok`, `Section Rec`
    (extra context `gok : genv_ok g`), `env_model_cons`, `block_ok_arities`,
    `gV_agree_rest'`, `gAr g`/`gAr_source`, `arities_rec_sound(_source)`,
    `ModelRelBlock` `Section RelOk` (`rel_small`, `rel_field_prop`) and
    `block_ok_of`, all over `realized_env_model rest g` and
    `realized_sound_in`/`realized_indices`. Helpers: `step_of g kn d`
    (constant step / `block_step`), `step_ok`, `block_step_rec`,
    `step_fresh`, `step_head`, generic `genv_agree_fresh`/`genv_agree_other`/
    `interp_genv_fresh`. Originals untouched. Final statements:
    `G.realized_cons_decl`, `G.realized_cons_const` (step
    `mk_genv (const_of g kn cb) ..`, exactly `genv_nested`'s constant case),
    `G.realized_cons_block` (wf rest, fresh, realized rest g, on_udecl,
    on_inductive, `supported_decl`, `plain_decl` ⇒ realized
    `(kn, md) :: rest` at `block_step g kn md`).
  * (B2) **DONE** (2026-11-08), `theories/ModelNestedStep.v` (functor
    `ModelNestedStep`, includes `ModelGenericBlocks`). Decidable
    `mvp_block_checksb rest kn md` = conjunction of `mvp_source_okb`,
    `mvp_block_okb`, assumption params, `mvp_fields_okb`,
    `mvp_copies_validb`, `mvp_order_okb`, `mvp_copy_sorts_okb`,
    `mvp_copy_okb` at `tg := mvp_target_name rest kn`.
    `nested_target_step`: wf rest, realized rest g, on_udecl, `fresh kn`,
    source `on_inductive`, `mvp_block_checksb` ⇒ wf × realized model of
    `(tg, mvp_compile rest kn tg md) :: rest` at `block_step g tg mt`
    (from `mvp_compiled_target_environment` + `G.realized_cons_block`).
  Remaining M6(B) work, in order:
  (B3) Source transfer. Each `rm_*` field for declared `mkInd kn i` in
       `(kn, md) :: rest` at `nested_step g kn tg mt` comes from the
       target's field at `mkInd tg i`:
       - arities agree for originals (`nested_declaration_body`, captures
         and indices nil);
       - constructor types agree up to container ↦ copy (M5
         `nested_compiled_block_realization`, with `pars_fit` from
         `mvp_copy_pars_fit` + `mvp_compile_pars_fit`);
       - eliminator facts (`rm_rec`, `rm_recarg`, `rm_branch`) through the
         target's, using the guard result (no recursion through
         containers);
       - closedness/`wfm` facts from `no_ind_occ tg` of source terms.
       The other fields (sorts in Type, `rm_single_*`, `rm_irr`,
       `rm_field_prop`, `rm_proj_rec`, `rm_prim_free`, `rm_idxcl`/`rm_cidx`
       with nil indices) are expected to be short.
       B3a generalization step DONE (2026-11-08):
       `theories/ModelGenericBlockRealization.v` (functor
       `ModelGenericBlockRealization`, includes `ModelNestedStep`; submodule
       `GR`). Copies of `block_env`/`block_field(s)`/`block_operator`/
       `block_original` taking `g : genv`, Sections `Block`, `Transport`,
       `Correspondence` over `(Σ) (g) (modeled : realized_env_model Σ g)`
       (`GR.block_fixed_point`, `GR.block_family_small_selected`,
       `GR.block_realization`, `GR.nested_compiled_block_realization`),
       `GR.realized_completed_family_small`, `GR.nested_copy_parameters_of_args`,
       `GR.mvp_container_pars_fit` and `GR.mvp_copy_pars_fit` (compilation
       environment `D` arbitrary, so it applies at `Σ := (tg, mt) :: rest`
       with `mt := mvp_compile rest ..`). Originals untouched.
       B3b first step DONE: `GR.genv_rename f g g'` (g reads `ind` as g'
       reads `nested_map_inductive f ind`, constants equal) and
       `GR.interp_rename : genv_rename f g g' -> interp g v γ t ≡ interp g' v γ
       (nested_map_names f t)` (no scoping premise). Use: non-occurrence
       source fields are compiled to `nested_map_names (mvp_rename kn tg) t`
       (`mvp_original_field`), so with `f := mvp_rename rest kn tg`,
       `g := nested_step g0 kn tg mt`, `g' := block_step g0 tg mt`, the
       fixed fields transfer once `genv_rename` holds. Since at `tg` the
       two differ, the restricted variant is the one used:
       `GR.genv_rename_off x f g g'` (relation only on names `≠ x`),
       `GR.interp_rename_off` (premise `no_ind_occ x t`),
       `GR.nested_step_rename_off : genv_rename_off tg (rename_to kn tg)
       (nested_step g kn tg mt) (block_step g tg mt)`, `GR.mvp_rename_to`
       (`mvp_rename kn tg = rename_to kn tg`), and the packaged
       `GR.nested_step_interp_renamed : no_ind_occ tg t -> interp (nested_step
       g kn tg mt) v γ t ≡ interp (block_step g tg mt) v γ (nested_map_names
       (mvp_rename kn tg) t)`. Status: the fixed-field case of B3b is DONE.
       B3b DONE (2026-11-08): `theories/ModelNestedSourceTransfer.v`
       (functor `ModelNestedSourceTransfer`, includes `ModelNestedMvpCorr`,
       which now includes `ModelGenericBlockRealization` instead of
       `ModelNestedSupportedCorr`; submodule `ST`). Section `Container`
       (context: `mt := mvp_compile rest kn tg md`, `Σt := (tg, mt) :: rest`,
       `gt := block_step g0 tg mt`, `gs := nested_step g0 kn tg mt`,
       `wf Σt`, `realized_env_model Σt gt` (from B2), `kn <> tg`,
       `fresh_global tg rest`, target `block_shape`, `mvp_transfer_okb`,
       `mvp_copy_okb`, a valuation satisfying `(Σt, φ)`; everything at the
       instance `[]`, `w := subst_instance_valuation [] v`):
       - `ST.container_field_transfer`: a container occurrence denotes its
         copy (via `GR.nested_compiled_block_realization` with the
         certificate of `mvp_compile_copies_certb`);
       - `ST.field_transfer`, `ST.tset_fields_transfer`,
         `ST.tsat_fields_transfer` (field by field);
       - Section `Ctor`: `ST.ctor_fields`, `ST.ctor_assumptions`,
         `ST.ctor_indices`, `ST.ctor_tsat_transfer`, `ST.ctor_tset_transfer`;
       - under `mvp_params_noocb kn tg md`, assumption parameters and
         `ind_npars md = #|ind_params md|`: `ST.gs_g0_agree`,
         `ST.g0_gt_agree`, `ST.params_tagree`, `ST.pars_fit_transfer`
         (`pars_fit gs md` ⇒ `pars_fit gt mt`), `ST.ptel_target`,
         `ST.penv_transfer`;
       - Section `Body`: `ST.body_target`, `ST.carrier_transfer`,
         `ST.is_ctor_val_transfer`, `ST.ind_sem_transfer`
         (`ind_sem gs md b [] v args ≡ ind_sem gt mt b' [] v args`, where
         `b'` is the compiled original body).
       New decidable restrictions introduced here (to be added to
       `mvp_env_okb` in B4, candidates for Task 4 derivation):
       `mvp_transfer_okb rest kn tg md` := `mvp_occurrences_okb` (the
       certificate premise) && `mvp_monomorphicb md` (the source block is
       monomorphic) && every occurrence key has the empty instance; and
       `mvp_params_noocb kn tg md` (parameter types mention neither `kn` nor
       `tg`; derivable from typing of the parameters in `rest`). Monomorphy
       keeps container and target at the same instance `[]`, so the
       single-instance `Section Correspondence` of `GR` applies unchanged.
       B3c/B4/M7 DONE (2026-11-08), commits 04e96ff31, f24d37016, d7e2069fe,
       4eaf94f60, 3c9cc051d:
       - decision (a): `ind_occ_ok`, `kn_bounded`, `src_occb`
         (top level in ModelGenericBlockRealization.v), `GR.genv_rename_on`,
         `GR.interp_rename_on` (old `genv_rename_off`/`interp_rename_off`
         kept as corollaries), `GR.nested_step_rename_on`,
         `GR.nested_step_interp_renamed` (premise `src_occb kn tg nb t`);
         `nested_step g kn tg mt nb` (∅/[] for `ind >= nb`), `genv_nested`
         passes `#|ind_bodies mdecl|`; `mvp_bounded_okb kn md` with
         `mvp_bounded_okb_spec`/`_complete` (ModelNestedSourceTransfer.v),
         hypothesis `bnd` of ST Ctor/Body, `source_field_facts`, NewInd.
       - `ni_rec_new`, `nested_new_ind_model`, `nested_env_model_cons`
         (ModelNestedNewInd.v); `ST.ctor_fits_transfer`.
       - B4 (ModelNestedEnv.v): `mvp_nested_okb rest kn md` bundles
         `mvp_block_checksb`, `mvp_transfer_okb`, `mvp_params_noocb`,
         `mvp_bounded_okb`, `closedu_mindb md`, `closedu_mindb mt`,
         `no_projsb md`, `mvp_closedb` (names declared in
         `(kn, md) :: rest`) [Task 4 later dropped `mvp_params_noocb`,
         `mvp_bounded_okb`, `mvp_closedb`, `mvp_occurrences_okb` and the
         closedness of `mvp_source_okb`: see the Task 4 status entry]; `mvp_env_okb decls` asks
         `plain_blockb || mvp_nested_okb` per inductive block;
         `mvp_env_ok` + `mvp_env_okbP` (reflect), `mvp_nested_okb_spec`,
         `plain_blockb_spec`; `nested_cons_checked`; `nested_env_model`:
         retro empty, `on_global_univs`, `on_global_decls`, `axiom_free`,
         `mvp_env_okb` ⇒ `realized_env_model Σ (genv_nested decls)`.
         `ind_npars = #|ind_params|` is derived (onNpars + assumption
         params), not checked. Tests (ModelNestedEnvTests.v, vm_compute):
         GuardTree over GuardBox passes (`guard_env_ok`), Tree over Rose
         over Box fails (`rose_env_rejected`, `rose_tree_rejected`).
       - M7 (NestedEnvConsistency.v): `checked_model`,
         `checked_consistency_gen`, `checked_empty_inductive`, uniform
         variants `checked_uniform_*`; public `NestedEnvConsistency(Z)`:
         `checked_sprop_consistency`, `checked_prop_consistency`,
         `checked_empty_inductive`, premises exactly those of
         `ConsistencySig` with `only_supported` replaced by `mvp_env_okb`.
         `Plain : ConsistencySig` is re-derived as a corollary
         (`only_supported_mvp_env`). Print Assumptions: only the IZFU
         functor parameters and primitive-type axioms.
         `nested_model_obligations` (premise `only_supported_nested`) is not
         discharged as such and cannot be: Rose chaining is
         `only_supported_nested` but rejected by `mvp_copy_okb`; the checked
         theorems are its restatement under the documented restriction.
       Historical B3c status (before decision (a) was implemented):
       (was: B3c STATUS 2026-11-08, partial)
       - DONE, commit 571a0d882: satisfaction premise added to `rm_sub` and
         `rm_rec` (realized_env_model) and to the consumer hypotheses
         `hind_sub` (ModelSound), `hind_sub`/`hpfit`/`fix_ok_block` `hind_sub`
         and `hrec`/`hparsem` (ModelFixType). Reason: the nested `rm_sub` and
         `rm_rec` are read through ST, and ST needs `satisfies v` (container
         = copy depends on universe bounds). This only weakens the
         hypotheses of the soundness theorems (stronger results); every
         consumer site already had `hv` in scope. `env_model`'s
         `em_sub`/`em_rec` are unchanged (callers ignore the new argument).
       - DONE, commit 1df345e8d: `ModelNestedEnvCons.v` (new file, in both
         _RocqProject files after ModelNestedSourceTransfer.v). Record
         `new_ind_model Σ g kn` (the inductive fields of realized_env_model
         restricted to `ind.(inductive_mind) = kn`), and
         `env_model_cons_ind univs retro kn md rest g g' : fresh_global kn rest ->
         realized_env_model Σrest g -> genv_ok g' ->
         genv_agree (fun c => negb (kn == c)) g' g -> new_ind_model Σc g' kn ->
         realized_env_model Σc g'`, with all old-declaration fields
         transported as in `G.env_model_cons`. So `nested_env_model_cons`
         reduces to proving `new_ind_model Σc (nested_step g0 kn tg mt) kn`
         (use `ST.gs_g0_agree` for the agreement).
       - DONE, commit ed8fed2ff: `ST.tsmall_fields_transfer` and
         `ST.ctor_tsmall_transfer n` (iff, at w), the `tsmall` analogues of
         the tsat transfers.
       - DONE (commits bf9f9c113, 593ae3aa8, 900383894, f797c49a8,
         2e45c2d5a): `ModelNestedNewInd.v` (new file, both _RocqProject
         files, after ModelNestedEnvCons.v).
         * Decidable restrictions, documented in the file:
           `closedu_mindb md` (params, body sorts, body indices, ctor args
           and indices are universe-closed; to be checked on md AND
           mt := mvp_compile rest kn tg md), `no_projsb md` (source
           `ind_projs = []`), and `mvp_closedb P md` (boolean mirror of
           `ind_closed P md b` for every body, P = declared names of the
           environment of the block). The plain path derives `ind_closed`
           from typing in `block_ok_of`; deriving it here is Task 4 material.
           Spec lemmas: closedu_mindb_params/_body, closedu_bodyb_sort/
           _indices/_ctor, closedu_ctorb_args/_indices, no_projsb_spec,
           ind_closedb_spec, mvp_closedb_spec.
         * Valuation bridge: closedu_interp/closedu_lvl/closedu_tagree/
           closedu_ind_agree (+ the `2` variants between two instances).
         * Section NewInd: the `new_ind_model` fields are proved as
           separate lemmas ni_ind_new, ni_sub_new, ni_empty_new,
           ni_noctors_new, ni_ctor_new, ni_branch_new, ni_closed_new,
           ni_udecl_new, ni_small_new, ni_single_ctors_new,
           ni_single_args_new, ni_irr_new, ni_proj_rec_new,
           ni_field_prop_new, ni_recarg_new, ni_idxcl_new, ni_cidx_new.
           Section hypotheses: wft, modeled, genv_ok g0, fresh kn,
           block_shape, mvp_transfer_okb, mvp_copy_okb, mvp_source_okb,
           mvp_fields_okb, mvp_params_noocb, assumption params,
           npars = #params, closedu_mindb md/mt, no_projsb, mvp_block_okb,
           on_udecl; ni_closed_new also takes `mvp_closedb (declared_name Σc) md`.
       - BLOCKED (decision needed): ni_rec. It is FALSE for the current
         `nested_step`. `nested_step g kn tg mt` reads `mkInd kn j` as
         `mkInd tg j` for EVERY j, so for j >= #|ind_bodies md| the source
         name exposes the target's copies. `rm_rec` quantifies over all j.
         Counterexample: GuardTree (one source body, list copy at index 1,
         nil ∈ copy); P j _ _ := if j =? 0 then TrueS else FalseS
         satisfies the source rec_step (only j = 0 is constrained), but the
         conclusion at j = 1, x = nil, is FalseS. In the plain path the
         out-of-range g_ind is ∅, so the problem is specific to nested_step.
         Fix options:
         (a) guard nested_step: pass nb := #|ind_bodies md| and read
             `mkInd tg j` only when j < nb (∅ / [] otherwise). genv_nested
             has md at hand. This needs a bound check on kn-occurrences in
             field types for `GR.nested_step_interp_renamed` (decidable:
             every `tInd kn j` in ctor args has j < nb; it is implied by
             typing) and re-proving ~25 nested_step sites.
         (b) add `j < #|ind_bodies mdecl|` (or `nth_error bodies j <> None`)
             to `rm_rec`/`em_rec` and the consumer hypotheses `hrec`
             (ModelFixSol/ModelFixType). Producers get an extra unused
             premise. The fix-soundness consumers must supply it (j is the
             index of a typed `tInd`, hence declared). This changes the core
             interface.
         DECISION (coordinator, 2026-11-08): option (a). Implementation plan
         (not started; tree clean at the commit recording this):
         * ModelGenericBlockRealization.v: add a structural Fixpoint
           `ind_occ_ok (p : inductive -> bool) t` (same shape as PCUIC
           `no_ind_occ`, testing `p ind` at tInd/tConstruct/tCase ci_ind/
           tProj proj_ind), `genv_rename_on p f g g'` (as genv_rename_off
           with `p ind` instead of `negb (x == mind)`), and copy
           `interp_rename_off_box` to `interp_rename_on_box` (the proof
           only uses the hypothesis via `ltac:(assumption)`). Keep the old
           lemmas as corollaries via `no_ind_occ x t -> ind_occ_ok (fun i =>
           negb (x == mind i)) t` and an `ind_occ_ok_and` lemma.
         * ModelNestedGenv.v: `nested_step g kn tg mt nb`, branch
           `if mind == kn then (if ind <? nb then gt at (tg, ind) else ∅/[])`;
           genv_nested passes `#|ind_bodies mdecl|`. Users: nested_step_ok,
           genv_nested_ok, GR.nested_step_rename_off (becomes genv_rename_on
           with p ind := negb (tg == mind) && ((mind == kn) ==> (ind <? nb))),
           GR.nested_step_interp_renamed (extra premise: kn-occurrences in t
           are < nb), ST (Let gs, field_transfer l.232/257,
           gs_g0_agree l.444), ModelNestedNewInd (gs_ind_kn etc. need j < nb).
         * New decidable check `mvp_bounded_okb kn md`: every `tInd kn j`
           (all kn occurrences) in source ctor args has j < #|ind_bodies md|
           (= ind_occ_ok on decl_type); spec lemma; add as an ST Container
           hypothesis and to source_field_facts. Derivable from typing.
         * ni_rec_new for j >= nb: g_ind (kn, j) = ∅, conclusion vacuous.
         Once fixed, the planned proof stands: u = [], target predicate
         P' j := if j <? nb then P j else TrueS, target rec_step from
         source rec_step (direct recursive fields: rec shape gives j < nb
         and the same instance; `decompose_prods_rename`, `dsetp_renamed`,
         `uncn_rename`, `tenv_assumptions_env` in ModelNestedNewInd.v are
         ready), then target rm_rec. Then nested_env_model_cons :=
         env_model_cons_ind + ST.gs_g0_agree + nested_step_ok, B4, M7.

       B3c plan (worked out 2026-11-08, not started):
       - Shape. `G.env_model_cons` (`ModelGenericBlocks.v:433-766`, with
         Section `Rec` l.236-430) is fixed to the genv `step_of g kn d`, so
         it cannot be reused at `gs`. A nested analogue
         `nested_env_model_cons` is needed, with premises: the IH
         `realized_env_model rest g0`, the B2 model of `Σt` at `gt`, and the
         B3b section hypotheses. Old declarations (mind ≠ kn) follow its
         pattern: `gs` agrees with `g0` off `kn` (`ST.gs_g0_agree`), and
         `genv_agree_fresh` / `genv_agree_other`. New `mkInd kn i` fields
         are read through the target's fields at `mkInd tg i` (definitionally
         `g_ind gs (kn,i) = g_ind gt (tg,i)`; same for ctor/branch):
         `rm_ind`/`rm_sub` via `ST.ind_sem_transfer` +
         `ST.pars_fit_transfer`; `rm_ctor` (`ctor_sem` depends only on
         sort/npars); `rm_branch` (`branch_sem` uses `tenv` over `ctel`, and
         the fields are assumptions, so `ST.tenv_assumptions` applies);
         `rm_rec` from the target's `rm_rec` (the guard has no recursion
         through containers, so `rec_step` at the source gives `rec_step` at
         the target); `rm_noctors`, `rm_empty` (sources are informative by
         `mvp_source_okb`), `rm_single_*`/`rm_field_prop`/`rm_proj_rec`
         (non-propositional, `ind_projs = []` is to be checked or derived),
         `rm_idxcl`/`rm_cidx` (nil indices), `rm_recarg`, `rm_closed`,
         `rm_udecl` (`on_udecl`), `rm_uniq` (`fresh_global kn`).
       - Valuation gap. `rm_small`, `rm_single_args`, `rm_field_prop` and
         `rm_cidx` quantify over an arbitrary `v`, but `ST` works at
         `w := subst_instance_valuation [] v`, because `GR`'s `pars_fit` is
         at `subst_instance_valuation u v`. Planned bridge: a further
         documented decidable restriction `closedu 0` on the source
         parameter types, field types and sorts (derivable for well-formed
         monomorphic declarations, Task 4). With `closedu_subst_instance`
         and `interp_subst_instance` (`ModelInterp.v:634`), this gives
         `interp g v γ t ≡ interp g w γ t` and a `tagree g v g w` lemma. The
         chain for the source at `v` is then: closedu to `w`, then `ST`, then
         the target fact at `w` (`satisfies w` from `satisfies v`, since the
         global constraints have no `lvar`; see
         `ModelPCUICLemmas.satisfies_subst_instance`). A `tsmall` analogue of
         `ST.tsat_fields_transfer` is also needed (same induction, using
         `ST.field_transfer`).
       Analysis after B2 (2026-11-08):
       (B3a) `rm_ind`/`rm_sub` reduce, by `ind_sem`'s definition
       (`ModelInductive.v:166`, a subset of the constructor telescopes),
       to a field-by-field `tset` equality between the source
       constructors (container occurrences `tInd C u (pars ++ [tInd kn i
       pars])`, read by `nested_step`) and the target constructors (copy
       occurrences `tInd tg j pars`, read by `block_step g tg mt`). The
       only nontrivial field case is container ↦ copy:
       `g.(g_ind) C u w [target family] ≡ (block_step g tg mt).(g_ind)
       (mkInd tg j) u w Bs`. That is `block_realization`
       (`ModelNestedBlockRealization.v`, Sections from l.308/570) /
       `nested_compiled_block_realization`
       (`ModelNestedSupportedCorr.v:179`), but both are stated over
       `genv_of Σ` and `env_model Σ` (`block_original`, `block_fields`,
       `block_env`, `block_operator` hard-code `genv_of Σ.(declarations)`;
       about 20 uses of `genv_of`/`em_*`). First step: a second
       copy-and-generalize (as B1) of `ModelNestedBlockRealization`
       l.190-570 and `ModelNestedSupportedCorr` `Section Correspondence`
       over `realized_env_model Σ g`, applied at `Σ := (tg, mt) :: rest`,
       `g := block_step g0 tg mt` (B2). The certificate is available:
       `ModelNestedMvpCorr.mvp_compile_copies_certb` (under
       `mvp_occurrences_okb`, to be added to `mvp_block_checksb` or derived,
       Task 4). `pars_fit` comes from `mvp_copy_pars_fit` (also
       `env_model`-specific, to generalize) and `mvp_compile_pars_fit`
       (generic).
       (B3b) The source/target constructor correspondence itself (which
       target body/field is the image of which source field) must be read
       off `mvp_compile` (`nested_declaration_body`, `NestedMvpCompile.v`).
       (B3c) The remaining fields per the list above; old declarations by
       `genv_agree_other` as in `env_model_cons` (`nested_step` agrees with
       `g` off `kn`, and `g` agrees with `block_step g tg mt` off `tg`,
       which does not occur in `rest` or in source terms).
  (B4) Induction over `on_global_decls` for `only_supported_nested`
       environments whose non-plain blocks pass the MVP checks. A
       decidable `mvp_env_okb` collects, per non-plain block,
       `mvp_source_okb`, `mvp_block_okb`, assumption params,
       `mvp_fields_okb`, `mvp_copies_validb`, `mvp_order_okb`,
       `mvp_copy_sorts_okb` and `mvp_copy_okb`, all with target
       `mvp_target_name rest kn`. Result: `realized_env_model Σ
       (genv_nested Σ.(declarations))`.
  (M7) Restate `nmo_model` with the `mvp_env_okb` premise (a documented
       decidable restriction that is strictly stronger than
       `only_supported_nested`: e.g. Rose chaining is rejected by
       `mvp_copy_okb`), and derive the consistency theorem without
       obligations.
  M4 (signature obligations: monotonicity, smallness, child indices,
  injectivity) is not proved separately on route (B). The target is a plain
  block, so these facts are the `block_ok` fields of the target, produced
  by `block_ok_of` on the extended environment (B2). Source smallness then
  follows by the (B3) transfer. This is a claim about the plan, not yet a
  theorem.
  (B4, M7: DONE, see "B3c/B4/M7 DONE" above.)
  M4 status: still a claim about the plan; no separate theorem is needed
  since `nested_env_model` uses the target's realized model directly.
  Task 4 (deriving checked premises from typing): DONE (2026-11-08),
  commits a49234055, dd54025cf, 9c5ed115b, 497b21e20. Derived in
  `nested_cons_checked` (ModelNestedEnv.v) from `wf`, `on_inductive`,
  `on_udecl` and the realized model of `rest`, and dropped from
  `mvp_nested_okb` (the old boolean definitions stay, since the model
  theorems consume them):
  - `ind_npars = #|ind_params|` (earlier, via `onNpars`).
  - `mvp_params_noocb`: `mvp_params_noocb_typed` (ModelTypedOccurrences.v).
    It rests on `typecheck_ind_occ_ok`/`typed_ind_occ_ok`: a typed term
    has `ind_occ_ok (decl_indb Σ)`, i.e. every inductive reference is
    declared in Σ with an in-range index. The proof is a `typing_ind_env`
    induction, then `wf_local_ind_occ` on `onParams` plus the freshness of
    `kn` and of `mvp_target_name` (`decl_indb_fresh`,
    `ind_occ_ok_no_ind_occ`).
  - `mvp_bounded_okb`: `mvp_bounded_okb_typed`, by
    `sorts_local_ctx_ind_occ` on `on_cargs` in `arities_env`
    (`wf_arities_env`).
  - `mvp_closedb`: `mvp_closedb_typed`. The `bo_closed` proof of
    `block_ok_of` is factored out as `G.ind_closed_typed`
    (ModelGenericBlocks.v), plus `ind_closedb_complete`
    (ModelNestedNewInd.v).
  - The closedness conjunct of `mvp_source_okb`: `mvp_fields_closed_typed`,
    which uses PCUIC `subject_closed` through
    `sorts_local_ctx_fields_closed`. `mvp_source_okb` is split into
    `mvp_source_shapeb && mvp_source_closedb` (`mvp_source_okb_of_shape`,
    NestedMvpTarget.v). `mvp_nested_okb` checks
    `mvp_nested_block_checksb` (`mvp_block_checksb` with
    `mvp_source_shapeb`; `mvp_block_checksb_of` rebuilds the full check).
    The split lives in ModelNestedEnv.v because ModelNestedStep cannot
    import ModelTypedOccurrences (ModelGenericBlockRealization includes
    ModelNestedStep).
  - `mvp_occurrences_okb`: `mvp_occurrences_okb_typed`, which uses:
    - `container_fields_typed`: the container's constructor fields are
      target-free and in range, by `on_global_decls_lookup_ind`;
    - `rm_closed` of the container, for `wfm` at `ind_npars` = `#params`
      (from `nested_container`);
    - `mvp_bounded_okb_typed` and the target freeness from `mvp_fields_okb`
      for the key spines (`spine_below_lower`, `spine_below_map_names`).
    `mvp_nested_okb` now checks `mvp_nested_transfer_okb` (monomorphy and
    empty key instances only); `mvp_transfer_okb_of` rebuilds the full
    check.
  Kept: `mvp_copies_validb`. It is a syntactic check on the container's
  constructor fields after the key arguments are substituted in (retained
  fields closed and block-free, recursive and container views in range).
  Typing gives no syntactic positivity of a container in its parameters.
  The production criterion (`comparison_positivity_criterion
  (convSpec0 typing)`) works up to conversion, so a container field such
  as `(fun X => X) A` would presumably be accepted, but after substitution
  it is a constant that mentions the target, which is invalid. Deriving
  the check would need a syntactic positivity of containers in their
  parameters, which is a strengthening, not a consequence of `wf`.
  Genuine restrictions, untouched: `closedu_mindb` (source and
  target), `no_projsb`, monomorphy, order, copy and sort checks,
  `mvp_block_okb`. (R2 and R3 were listed here too, but they are not
  conjuncts of `mvp_nested_okb`/`mvp_env_okb`. They belong to the capture
  route only, see the capture-route note under "MVP restriction" (G0).)
  Final `mvp_nested_okb rest kn md` = `mvp_nested_block_checksb` (source
  shape, `mvp_block_okb`, assumption params, `mvp_fields_okb`,
  `mvp_copies_validb`, `mvp_order_okb`, `mvp_copy_sorts_okb`,
  `mvp_copy_okb`) && `mvp_nested_transfer_okb` && `closedu_mindb md` &&
  `closedu_mindb mt` && `no_projsb md`.

## Generalization plan (2026-11-08)

The nested set model is finished for the restricted fragment `mvp_env_okb`
(`ModelNestedEnv.v`, `NestedEnvConsistency.v`). This section plans how to
lift that fragment's restrictions.

### Findings

- R2 (`nested_annotations_faithful`) and R3 (`nested_rigid_sources`) are
  not part of `mvp_env_okb` (`ModelNestedEnv.v:115-144`). They only matter
  for the old capture route (`SupportedNestedSpec`/`SupportedNestedDec`'s
  `nested_supported`, `NestedFaithfulAnnotations`, `NestedRigidCaptures`),
  which route (B) does not use. All-like containers are excluded by "no
  indices" (`mvp_source_shapeb`, `nested_container`), not by R3.
- No typing strengthening exists in the repo. The UntypedSafeChecker
  strengthening lemmas cover conversion and certificates only, and they
  assume `DeepNormalizationIn`, which cannot be used in the model. The
  obstacle is the middle term of `conv_Trans`.
- The plain model already handles indices, dependent non-recursive fields
  and non-uniform parameters (`rel_block`/`rec_args_ok`,
  `SupportedSpec.v:30-55`). So most of the generalization means compiling
  more and proving the correspondence.

### Milestones

Effort is in sessions.

| Id | Lift | Effort | After |
|----|------|--------|-------|
| G0 | Take R2/R3 and the capture route off the critical path (documentation only). **Done 2026-11-08**, see below. | 0.5 | - |
| G13 | Feasibility probe on PCUICTyping. **Done 2026-11-08**, see below. | 1-2 | - |
| G1 | Decidable syntax-directed type inference for occurrence arguments (`key_type_of`) with a soundness lemma, replacing strengthening. Lifts `mvp_order_okb`, the direct-argument part of `mvp_arg_okb`, and the mk_rec-only part of `mvp_rec_fields_okb`. The spurious-occurrence classification fix found by G13 is **done** (2026-11-08, see "G1 part: classification fix" below). **Order and mk_pi parts done 2026-11-08** (see "G1: late fields and mk_pi containers"); closed key arguments still open (semantic side). | 2-3 | G0 |
| G1a | (optional, high risk) Real typing strengthening. | 6-10+ | - |
| G2 | (Containers done 2026-11-08, sources remain as G2b; see the G2 entry.) Universe-polymorphic containers and sources. Lifts `mvp_monomorphicb`, the empty key instances and `closedu_mindb`. Needs `subst_instance` in `mvp_copy_field`, and ST at an abstract instance. Risks: key dedup up to instance equality, source variance (G2b), template containers. | 2-3 | independent |
| G3 | Dependent fields that depend only on non-recursive fields, via a telescopic `field_corr`. **Phase 1 done 2026-11-08** (source fixed fields depending on earlier fixed fields; see "G3: dependent fields"). Open: occurrence arguments and recursive fields mentioning fixed fields (G3b, mostly needed with G4), dependent container fields. | 3 | G1 |
| G4 | Indexed source blocks. Phase 1 done (indexed bodies without genuine occurrence, setmodel-m5); phase 2 (indexed constructors with occurrences) open, see G4 entry. Phase 2 is needed by EVERY failing field of the typing block; designed as G7a (2a) and G7b (2b) in "G7 design pass" (2026-11-10). | 3-4 | G3 |
| G5 | Indexed containers. Non-uniform container parameters become copy indices. Gives All, All2i, All_local_env, ctx_inst. **Uniform-parameter indexed containers done 2026-11-09** (stage 2 steps 1-3, see the notes below): `vec T n` / `vlist T l` containers are accepted end to end. Open: nonuniform container parameters (decision (a)), containers whose index types mention their parameters (rejected by `mvp_copy_indices_okb`), higher-order key arguments (G6). | 3-4 | G4 |

**G5 stage 2, step 1 (committed, green).** The syntactic and typing side of indexed containers is done.
- Gate switch: `mvp_genuine`/`mvp_occurrence` use `mvp_iocc`; `mvp_key_ok` = `mvp_icontainer` + `ind_npars = #|k.2|`.
  `mvp_keys_index_free`, `mvp_compile_targetb` and the false `mvp_occurrence_indices` are deleted. New Compile lemmas
  `mvp_iocc_split(_at)` and `mvp_iocc_lookup`. `copy_icontainer`/`copy_body_ishape` (CtorTyping, BodyCheck).
- `mvp_depsb`: an occurrence at q >= g checks `mvp_occ_depsb` (the key args are `noccur_between 0 q`; the index args may
  mention earlier fixed fields but not nf). `mvp_depsb_occurrence` (key part) and `mvp_depsb_occurrence_free` (index-free).
- `mvp_orig_instb`/`mvp_orig_leadsb`/`mvp_orig_lead_okb` (Target), the user-approved restriction: the index args of
  an original occurrence are typed in the leading fixed prefix by `mvp_inst_check`. Third conjunct of `mvp_order_okb`.
- CtorTyping: `wf_local_decl_universes`, `orig_index_inst` (inst_check_sound in Σs -> `rename_ctx_inst` -> fixed
  telescope -> `mvp_params_app` -> `ctx_inst_weaken_ctx` -> closed-telescope lift) and `orig_occ_typed` (Section Copy).
  `mvp_fields_typed` takes a new hypothesis `hocc` (typing of the target field of an occurrence) and a prefix-form
  invariant `hinv : ∑ Ξr, Ξc = Ξr ++ nmc sw (rev (firstn g Ξ1))`, with helpers `mvp_prefix_eq/firstn/cons`.
  `mvp_original_ncc_typed` is moved after `End Copy` and takes `hcopy`.
- A transitional check `ST.mvp_keys_nestedb` (old `nested_container` on every key container) kept the end-to-end
  theorem at HEAD strength during step 1. It was removed in step 2.

**G5 stage 2, step 2 (commit 307bd2ed9, green).** Semantic transfer for indexed containers.
- ST: new `mvp_key_free rest q t` (for `tInd ind u args`, the first `mvp_ind_npars` args are `noccur_between 0 q`;
  this is exactly what `mvp_depsb_occurrence` provides). It replaces `noccur_between 0 q (decl_type d)` in
  `container_field_transfer` and in the `field_transfer` / `tset|tsat|tsmall_fields_transfer` hypotheses.
  `source_field_facts` derives it from `mvp_depsb_occurrence` and no longer needs `transfer`.
- ST: new `mvp_icontainer_iblock_shape : mvp_icontainer cdecl -> iblock_shape cdecl sel`. `container_field_transfer`
  splits the args into key `P := firstn npars args` and indices `I := skipn npars args`, and applies
  `GR.nested_compiled_iblock_realization` at `Is := map (interp gt w γ) (renamed I)`. Index args need no freeness.
- Dropped: `ST.mvp_keys_nestedb` (4th conjunct of `ST.mvp_transfer_okb`, 3rd of Env `mvp_nested_transfer_okb`),
  `mvp_keys_nested_indices`, and conjuncts 3-4 (empty body / ctor indices) of `mvp_key_certb`, which is now
  spine_below && `mvp_container_ok`. `mvp_compile_copies_certb` (unused, comments only) takes those index-free
  facts as hypotheses. Env `mvp_occurrences_okb_typed` no longer takes the key hypothesis; it uses `mvp_icontainer`.
- No new restriction: the gate only lost checks, so `checked_sprop_consistency` got stronger.

**G5 stage 2, step 3 (commit 9b3967fcc, green).** Tests in `ModelNestedEnvTests.v` (vm_compute):
- accepted: `node (n : nat) (v : vec Tree n)` with `vec : Type0 -> nat -> Type0`, and `node (l : list nat)
  (v : vlist Tree l)` with `vlist : Type0 -> list nat -> Type0` (container envs and the nested blocks);
- rejected: nonuniform container parameter (`vec` with `ind_npars_rec := 0`: no keys, fields_okb false);
  lambda key argument (`pbox (fun n => Tree)`: fields_okb false); index type mentioning the container
  parameter (`eqbox`: order_okb/copy_okb false); original index argument mentioning an earlier occurrence
  (`node (l : list Tree) (v : vec Tree l)`: deps_okb/order_okb false);
- all earlier verdicts unchanged (GuardTree, UWTree, ulist, natbox, dep_tree, G4 indexed T accepted; Rose rejected).
- G13 probe (Probe10 on PCUIC `typing_block`): output identical to before. The same fields still fail
  (All_local_env, ctx_inst, All, case_side_conditions, case_branch_typing, and `app` heads), so these need more than
  uniform-parameter indexed containers (predicate parameters / higher-order key args, G6; nonuniform parameters).
| G6 | Higher-order occurrence arguments (lambdas, relation parameters), with β/δ in the compiler. Risks: `pars_fit` for Π-typed parameters, the GuardTree size issue. **Probe and design done 2026-11-09** (see the G6 entry): no typing-block field is blocked by G6 alone. User chose (B) then (A). **B1 (closed, block-free key arguments) done 2026-11-09**; B2 skipped (B2b): a block-referencing key argument in an index type cannot be compiled (the copy arity would mention the block); closed-key index substitution needs a rework of G5's copy-index proofs, deferred. **(A) done 2026-11-09** (layers 1-3: lambda key occurrences, `mvp_beta`, semantic β, cert; compiler β-reduces fixed fields, β gate `mvp_beta_key_okb`, β-aware copy typing; `mvp_lam_arg_okb`, lambda typing, pars-fit, transfer). `pfbox (fun _ => Tree)` accepted. Deferred: closed redex arguments (`P 0`), multi-binder lambdas, lambda keys with indexed containers. **G6b design pass 2026-11-09:** open key arguments (captures) are necessary for 4/7 probe rows but sufficient for none; captures-as-copy-indices breaks copy/container set identity (same obstruction as G5 (b)); stopped for the user's choice S1/S2/S3, see the G6b entry. **G6b done 2026-11-10 (S1, value translation τ):** capture-mode gate `mvp_nested_cap_okb` (`mvp_copy_capb` + `tau_block_okb`), interpretation `nested_tau_step`, `ctxbox`/`node` accepted; restrictions for capturing blocks only: closed captured field types, capture sort, no function field into the block, τ dependency discipline. | 3-4 | G1, G2 |
| G7 | Rose chaining via copy-set closure with fuel, and an inner-container `field_corr`. (Renumbered by the 2026-11-10 design pass: G7a-G7f, see "G7 design pass"; this row is G7e's chain part.) | 3-4 | G5, G6 |
| G8 | Non-uniform source parameters and let-parameters. | 2-3 | G4 |
| G9 | Keep `mvp_copies_validb` as a check. Possible later routes: SR for positivity steps, or a syntactic positivity spec. | - | - |
| G10 | Prop/SProp nested blocks (low priority). | 2 | - |
| G11 | Projections (low priority). | 1-2 | - |
| G12 | Guard through containers, for nested fixpoints like `typing_size`. This is a guard-checker change and reopens GuardTree (high risk). | 6+ | - |

Recommended order: G0 + G13 → G1 ∥ G2 → G3 → G4 → G5 → G6 → G7 → G8 →
(G10, G11, G12 as needed). The critical path G0-G8 is about 22-30
sessions. PCUICTyping's declarations become reachable after G2-G8, and only
if G13 passes (it does, see below).

These cannot be lifted:

- later fields that mention an occurrence or recursive field (e.g.
  `node (l : list T) (_ : length l = 2)`);
- the direct uncompiled interpretation (GuardTree, see M6 above);
- deriving `mvp_copies_validb` from wf;
- coinductives (a separate project).

### G0 (done 2026-11-08)

This change is documentation and structure only. No theorem changed and
nothing was deleted.

- Handoff: the top pointer was added. In "MVP restriction", R2/R3 moved
  into a "Capture route (historical)" note that says they are not part of
  `mvp_env_okb`. The "Genuine restrictions" list in the Task 4 notes no
  longer names R2/R3.
- README: a "Capture route (historical)" paragraph was added before the
  `NestedFaithfulAnnotations`/`NestedRigid*` descriptions, and R2/R3 are
  marked "not of `mvp_env_okb`".
- `_RocqProject.in`: comment lines mark the capture-route group
  (`NestedCaptureCertificates.v` … `NestedCaptureCertificatesTests.v`).
- Import check: no file in route (B) (`ModelNestedEnv`, `NestedMvp*`,
  `ModelNestedNewInd`, `ModelNestedSourceTransfer`, `ModelNestedStep`,
  `NestedEnvConsistency`, `NestedConsistency`) mentions faithful or rigid
  definitions. The capture-route files `NestedRigidSources`,
  `NestedRigidCaptures` and `NestedCopyCaptures` are imported by no other
  file. `SupportedNestedSpec` stays on the critical path only for
  `nested_occ`, `nested_container`, `is_assumption` and `is_nil`.

### G13: feasibility probe on PCUICTyping (done 2026-11-08)

**Production positivity: passes (reused, not re-encoded).**
`PCUICNativeTypingPositivityTests.v` (with the Basic/Case files) proves
`nested_positive_constructor typing_sigma native_owner.(inductive_mind)
typing_block 0 [] (typing_ctype i)` for all 15 constructors
(`native_typing_all_constructors_positive`). It also proves all 31
constructors of the nested `convSpec0` block, as a nested occurrence via
`npa_nested` (`native_conversion_all_constructors_positive`). So the
production check accepts `typing` through All_local_env/lift_typing0,
ctx_inst, All, All2i, convSpec0, case_side_conditions and the other
containers.

**`mvp_env_okb` on the quoted typing block: fails, as expected.** The probe
is a scratch file (not committed) that imports `PCUICNativeTypingData` and
the setmodel files. It evaluates each conjunct of `mvp_nested_okb` by
`vm_compute` with `md := typing_block` (annotated PCUIC block),
`rest := typing_environment.(declarations)`,
`kn := native_owner.(inductive_mind)` and `tg := mvp_target_name rest kn`.
It runs in about 3 min, most of it forcing the lazily annotated environment.
Block shape: 2 parameters (`gc : GuardChecker`, `H : checker_flags`),
`ind_npars_rec = 2`, `Monomorphic_ctx`, `Finite`, no variance, one body
`typing` with **4 indices** (Σ, Γ, t, T) in a monomorphic `Type`, and 15
constructors.

| Conjunct | Result | Why | Lifted by |
|----------|--------|-----|-----------|
| `plain_blockb` | false | nested (`supported_declb` true, `plain_declb` false) | n/a (the nested disjunct is the relevant one) |
| `mvp_source_shapeb` | false | every constructor has 4 `cstr_indices`, and `nondep_fields` fails in all 15 (fields depend on earlier non-recursive fields Γ, t, …) | G4 (indices), G3 (dependent fields) |
| `mvp_block_okb` | false | `ind_indices` has length 4 | G4 |
| params are assumptions | true | - | - |
| `mvp_fields_okb` | false | see the field classification below: recursive premises with indices, indexed containers, lambda/constant arguments, constant-headed fields | G4, G5, G6 (G3 for open arguments) |
| `mvp_copies_validb` | true | vacuous: all 17 keys are spurious non-recursive containers (see below) | stays a check (G9) |
| `mvp_order_okb` | false | `mvp_occ_orderb` false (spurious occurrence fields such as `t : term` precede other fields) and `mvp_containers_orderb` false (for example `term`) | G1 + classification fix |
| `mvp_copy_sorts_okb` | false | 14 of 15 constructors (only `type_Sort` passes): spurious keys whose body sort is not the field sort | G1 + classification fix, G2 |
| `mvp_copy_okb` | false | `list` keys: not monomorphic, args not direct, rec sorts. `context_decl`, `binder_annot`, `predicate`, `def`: `mvp_args_okb` fails. `term`: `mvp_rec_fields_okb`/`mvp_rec_sorts_okb` fail (`list term` inside `term`) | G2 (list), classification fix / G6 (args), G7 (`term` through `list`) |
| `mvp_monomorphicb md` | true | - | - |
| key instances nil | false | the `list` keys carry a universe instance | G2 |
| `closedu_mindb md` | true | - | - |
| `closedu_mindb (mvp_compile …)` | false | the copies of `list` carry universe levels | G2 |
| `no_projsb md` | true | - | - |

Field classification (fields outermost first; "BAD" means neither
`nested_occ`, nor block-free, nor `mvp_rec_shapeb`):

- recursive premises `typing Σ Γ t T`: 15 fields (Prod 1, Lambda 2,
  LetIn 2, App 3, Case 3, Proj 2, Cumul 2). There are 6 arguments
  (2 params + 4 indices) against `mvp_npars = 2`, and the index arguments
  are open (they mention earlier fields). Lifted by G4 (+G3).
- `All_local_env (lift_typing0 (typing Σ)) Γ` in Rel, Sort, Const, Ind,
  Construct, Fix, CoFix and Prim: indexed container (1 param, 1 index),
  argument a lambda that mentions the block. Lifted by G5 + G6.
- `ctx_inst` in Ind, Construct and Proj (2 params, 2 indices, lambda
  argument): G5 + G6.
- `All` in Fix (×3) and CoFix (×2) (2 params, 1 index; the argument is an
  application of `on_def_type`/`on_def_body` to the block): G5 + G6 (δ).
- `case_side_conditions` and `case_branch_typing` in Case: 12 params and
  no indices, so `nested_container` holds. But arguments 2-3 are lambdas
  over the block and the rest are open. Lifted by G6 (Π-typed params,
  `pars_fit`) + G3.
- `primitive_typing_hyps` in Prim (4 params, 1 index, lambda argument):
  G5 + G6.
- `convSpec0` in Cumul (6 params, 3 indices, argument 3 a lambda over the
  block): G5 + G6. The convSpec0 block itself (31 constructors, relation
  parameter) is a further G6/G7 instance.
- one constant-headed field each in Prod, Lambda, LetIn and App (the head
  is not a `tInd`: `lift_typing`-style judgments): needs δ in the
  compiler, G6.
- **No later field mentions a field that mentions the block.** The probe
  checked, for every constructor, every pair (j < i) with field j
  block-mentioning and field i referring to `tRel` of j, and found none.
  So the typing block does not hit the "cannot be lifted" item on later
  fields.

**Spurious occurrences (new finding).** `nested_occ` accepts any earlier
inductive applied to block-free closed arguments, because `nested_arg`
allows `no_ind_occ && closedn 0`. So `mvp_occurrence` classifies plain data
fields such as `n : nat`, `t : term` or `l : list term` as nested
occurrences, and it makes them copy keys. On the typing block all 17 keys
are of this kind: nat, context_decl, binder_annot, term, constant_body,
inductive, list (3 instances), mutual_inductive_body, one_inductive_body,
constructor_body, case_info, predicate, projection, projection_body and def.
None of the genuine nested occurrences is a key, because they are all BAD.
The same effect already restricts the current fragment. For example, a
source `node : list nat -> list T -> T` is rejected, because the key
`(list, [nat])` fails `mvp_arg_okb`, which requires direct target
arguments. The fix is cheap and belongs to G1: test `no_ind_occ kn`
before `nested_occ` in `mvp_occurrence`/`mvp_field_okb`, or require at
least one `direct_occ` argument. Block-free fields are then read by their
fixed semantics. This is a proof change in `NestedMvpCompile`/`ModelNestedMvpCorr`.
(Done, see "G1 part: classification fix" below.)

**Verdict.** G13 passes. The production check accepts the typing (and
conversion) blocks. Every `mvp_env_okb` failure maps to G1-G7 (G8 only if
Σ is turned into a non-uniform parameter), and nothing hits the
"cannot be lifted" list. `typing_size`-style fixpoints over the typing
derivations would additionally need G12, but that is not needed for the
declarations' consistency.

### G1 part: classification fix (done 2026-11-08, commit 6fa4b6d8d)

Only the MVP route changed; `nested_occ`, `nested_arg`, `nested_tel` and
the historical `only_supported_nested` chain are untouched.

- `NestedMvpCompile.v`: `mvp_genuine Σ kn t := nested_occ Σ kn t &&
  negb (no_ind_occ kn t)`; `mvp_first_occ Σ kn T` is the position of the
  first genuine field of a constructor telescope (outermost first), or
  `#|T|`. `mvp_occurrence Σ kn target g q t` is a key iff `nested_occ` and
  `g <=? q`. `mvp_field_keys`/`mvp_ctor_keys`/`mvp_keys`,
  `mvp_original_field ... g` and `mvp_original_constructor` use
  `g := mvp_first_occ (rev cstr_args)`.
- So block-free fields **before** the first genuine occurrence are fixed
  fields of the compiled original, with the same type up to the renaming
  (identity on block-free terms); `ST.field_transfer` treats them through
  `nested_step_interp_renamed`. Block-free nested occurrences **after** the
  first genuine one stay keys, as before: classifying them as fixed would
  put a fixed field after a copy field, which needs typing strengthening,
  and would reject sources accepted before (`Box T -> nat -> T`).
- `NestedMvpTarget.v`: `mvp_occ_flags` covers only `skipn (mvp_first_occ
  T) T`, and `mvp_occ_orderb` requires all of them to be `nested_occ`.
  `mvp_occ_orderb_of_trailing`: the old trailing check implies the new
  one, so `mvp_order_okb` only accepts more. `mvp_occ_sorts_okb`,
  `mvp_copy_sorts_okb`, the copy checks and `mvp_occurrences_okb` range
  over the new keys. `mvp_field_okb`/`mvp_fields_okb` are unchanged (they
  already accepted block-free fields). New lemmas `mvp_first_occ_before`,
  `mvp_occurrence_some` (`nested_occ /\ g <= q`), `mvp_occurrence_none`
  (`nested_occ = false \/ q < g`).
- Proofs repaired: `NestedMvpTarget` (`mvp_original_field_valid`),
  `NestedMvpCtorTyping` (`mvp_fields_typed` now carries the invariant
  `#|Ξ1| <= g -> Ξc = nested_map_context sw (rev Ξ1)`),
  `ModelNestedSourceTransfer`, `ModelNestedNewInd`, `ModelNestedEnv`.
- Tests (`NestedMvpCompileTests.v`, `ModelNestedEnvTests.v`):
  `node : list nat -> nat -> Box Tree -> Tree` and
  `node : list nat -> list Tree -> Tree` pass `mvp_env_okb`, with exactly
  the genuine key; the fixed fields of the compiled `node` are the source
  ones; `Box Tree -> list nat -> Tree` keeps two keys; GuardTree passes,
  Rose is rejected. `Print Assumptions checked_sprop_consistency`:
  unchanged (IZFU parameters and primitive axioms only).
- G13 probe after the fix (`typing_block`): 0 keys (was 17); every
  constructor has `mvp_first_occ = #|args|` (no genuine occurrence is
  `nested_occ`, they are all BAD). `mvp_occ_orderb` and
  `mvp_containers_orderb` true (were false), `mvp_copy_sorts_okb` true for
  all 15 constructors (was 1/15), `mvp_copy_okb` true (was false),
  `mvp_copies_validb` true, key instances nil vacuously true (was false),
  `closedu_mindb` of the compiled block true (was false). Still false:
  `mvp_source_shapeb`/`mvp_source_okb` (indices, dependent fields: G3, G4),
  `mvp_block_okb` (indices: G4), `mvp_fields_okb` (G4-G6).

### G1: late fields and mk_pi containers (done 2026-11-08, commits 55b8e7155..614119fbb)

Route: no strengthening. A field that the old order checks forbade is now
required to be *typable in the parameter context alone* by a decidable
inference, and the compiled field is typed by weakening into the compiled
context (which differs from the source one only at occurrence positions,
which the field does not reference by `nondep_fields`).

- `NestedMvpInfer.v` (new): `mvp_infer lk oki Γ t` (tRel, tSort, tProd with
  annotation/relevance checks, tConst, fully applied tInd with a structural
  `ctx_inst` over assumption telescopes; syntactic equality instead of
  conversion), `mvp_check`. Soundness `mvp_infer_sound`/`mvp_check_sound`
  (needs `lk = lookup_env`, `oki` implies `consistent_instance_ext`,
  `wf_local`, `wf_universes t`), `mvp_check_weaken`. Lookups
  `mvp_ext_lookup rest kn md` (= arities env, `mvp_ext_lookup_spec`),
  `mvp_mono_inst` (Monomorphic and `u = []`).
- Originals: `mvp_late_fieldb Σ kn md q d := lift0 q (mvp_lower q ty) == ty &&
  mvp_check (mvp_ext_lookup ..) (mvp_src_oki md) params (mvp_lower q ty)
  (tSort decl_sort)`; `mvp_late_okb` requires it for non-key fields at
  positions >= `mvp_first_occ` (spec `mvp_late_okb_spec`). `mvp_src_oki`
  is monomorphic-only (comparing `universes_decl` with `==` pulled in
  `ProofIrrelevance`).
- Containers: `mvp_copy_late_fieldb`/`mvp_copy_late_fieldsb`: fixed fields
  after a recursive field are checked in `cmd.params` (container env
  `lookup_global rest`, `mvp_mono_inst`). `mvp_copy_pi_domsb`: an `mk_pi`
  field `forall x : X, C_b params` needs `X` late-checked at `s1`, the body
  sort `= s2` and `sort_of_product s1 s2 = decl_sort`. `mvp_copy_orderb`
  (specs `mvp_copy_orderb_spec`, `mvp_copy_orderb_pi`).
  `mvp_containers_orderb` now uses `mvp_copy_orderb`;
  `mvp_order_okb := mvp_late_okb && mvp_containers_orderb`.
  `mvp_rec_fields_okb` accepts every non-`mk_fixed` classification (old
  check kept as `mvp_rec_fields_direct_okb`).
- Old implies new: `mvp_late_okb_of_occ_orderb`, `mvp_copy_orderb_of_rec_orderb`,
  `mvp_order_okb_of_old`, `mvp_rec_fields_okb_of_direct`,
  `mvp_copy_okb_of_direct`.
- Typing: `mvp_fields_typed`/`copy_fields_typed` take `wf Σt.1` and the late
  hypotheses instead of the trailing ones. `wf Σt.1` (arities env of the
  compiled block) comes from the arity checks only:
  `NestedStagedTyping.nested_declaration_arities_typed`,
  `nested_arities_env_wf_of_arities`, `NestedMvpBodyCheck.mvp_target_arities_wf`.
  mk_pi copy fields: `type_Prod` + `mvp_type_ind`, binder relevance by
  inversion of the source `tProd` typing (`prod_dom_rel`), domain by
  `copy_late_typed`. The semantic side needed no change (it already handled
  `fk_pi` and per-field `noccur`).
- Tests: `nmc_misordered_accepted` (order check), `nmc_latefun_*` and
  `ModelNestedEnvTests.latefun_nested_ok/latefun_env_ok`
  (`node : Box Tree -> (nat -> nat) -> Tree`, rejected by the old check),
  `nmc_wtree_*`, `wtree_nested_ok/wtree_env_ok`
  (`Tree := node : WTree Tree -> Tree`, `WTree A := wnode : (nat -> WTree A) -> WTree A`),
  `latenat_*` (a late `nat` stays a parameterless key). GuardTree still
  accepted, Rose still rejected. `nmc_misordered` (source in Type1) passes
  every check but `mvp_copy_okb` (Box parameter is Type0, as `nmc_bigtree`).
- `Print Assumptions checked_sprop_consistency`: IZFU parameters and
  primitive axioms only.

Remaining (not lifted):
- Closed key arguments (`mvp_args_okb`, direct `tInd target j uabs params`
  only). The typing side is easy with `mvp_check` (`copy_subslet_src` from
  `subslet_sorts` + `mvp_check_sound` in `params`), but the semantic side
  uses the direct shape: `ModelNestedMvpParsFit.mvp_copy_pars_fit` (via
  `mvp_arg_ok_compiled`, interpretation of each argument in the parameter
  sort through `block_family_small_selected`), the generic
  `ModelGenericBlockRealization.mvp_copy_pars_fit`, and
  `ModelNestedSourceTransfer.container_field_transfer`
  (`interp_closed ... ST.wfm_container_args`, `mvp_target_args_tsat`).
  Allowing closed arguments needs an interpretation lemma for closed
  `mvp_check`-typed terms (interp in `interp_sort` of the inferred sort),
  i.e. a small model-soundness fragment for the inferred syntax.
- Later fields that mention an occurrence/recursive field (dependent
  fields, G3); late fields referencing a universe-polymorphic block at its
  abstract instance (G2); late terms outside the inference fragment
  (lambdas, applications, lets, conversion).

### G2: universe-polymorphic containers (done 2026-11-08, branch setmodel-g2)

Lifted:
- `mvp_monomorphicb cmd` on containers (`mvp_container_okb`). It is replaced
  by the decidable check `closedu_instance 0 k.1.2` on the key instance.
- The "empty key instances" conjunct (`forallb (is_nil k.1.2) keys`) of
  `mvp_transfer_okb` (ST) and `mvp_nested_transfer_okb` (ModelNestedEnv).
  `mvp_nested_transfer_okb` is now just `mvp_monomorphicb md`.
- Template containers: they are quoted as polymorphic with irrelevant
  variance. Container variance is never read (copies get
  `ind_variance = None`), so they are covered by the same path.

Compiler (`NestedMvpCompile.v`). `mvp_copy_field` classifies the raw
container field at the container's abstract instance, then instantiates
the outputs at the key instance `ui := k.1.2`: the fixed type
`subst (rev args) q (tc@[ui])`, the product domain `X@[ui]` and the
sorts `s1@[ui]`, `s2@[ui]`. Field sorts go through `mvp_inst_sorts ui`
(a sort-only map over the context, so `mvp_fields` is unchanged), and the
copy body sort is `ind_sort@[ui]`. `mvp_arg_okb ui` checks
`p.decl_type@[ui] == tSort b.ind_sort`, and `mvp_occ_sorts_okb` checks
`b.ind_sort@[ui] == d.decl_sort`.

Typing (`NestedMvpCtorTyping.v`, `NestedMvpBodyCheck.v`):
- `mvp_key_consistent`: a key instance is consistent for its container. It
  is read off the source constructor typing (`mvp_keys_inv`, then
  `inversion_tInd` on the field).
- `poly_complete_typing`: `typing_complete` followed by
  `typing_subst_instance_decl`.
- The Copy section takes `hcons : consistent_instance_ext Σ cmd.univs ui`
  instead of `hmono`, and works in `cmd.params@[ui]`.
- `mvp_check_ind_sorts_inst` instantiates `check_ind_sorts`, via
  `consistent_instance_valid_constraints` and `leq_sort_subst_instance`.
- `noccur_between_subst_instance` and `nondep_fields_inst_sorts` are new
  helpers in `NestedMvpTarget.v`.

Semantics:
- `nested_field_certb` takes the key instance `ui`. The Correspondence
  sections of `ModelNestedSupportedCorr.v` and GR now take `uc`, `ut` with
  `closedu_instance 0 uc`, which lifts the old `uc = ut` limitation.
- New lemmas in `ModelInterp.v`: `vagree_closedu_instance` and
  `interp_closedu_instance`
  (`interp (siv u v) (t@[ui]) ≡ interp (siv ui v) t` for closed `ui`).
- Pars-fit (`mvp_target_args_tsat`, `mvp_container_pars_fit`,
  `mvp_copy_pars_fit`) is at `siv k.1.2 v`.
- ST: `container_field_transfer` instantiates the realization at
  `uc := ui`, `ut := []`. The new section hypothesis `keys_consistent`
  (supplied by `mvp_key_consistent` in `nested_cons_checked`) gives
  `instc` through `consistent_instance_ext_mono_ext`.

Key deduplication stays syntactic. This is sound, since equal keys get
equal copies and distinct but equivalent instances only cost an extra
copy.

Tests:
- `NestedMvpCompileTests`: `nmc_ulisttree_*` and `nmc_uopen_copy_rejected`.
- `ModelNestedEnvTests`: `node : list@{Set} Tree -> Tree` over a genuinely
  polymorphic `list@{u}` passes `mvp_nested_okb` and `mvp_env_okb`
  (`ulist_env_ok`). An open key instance is rejected. A polymorphic source
  is rejected (`ptree_rejected`, G2b).
- GuardTree is accepted and Rose rejected, as before. `nmc_types` is now a
  boolean `==` check, because `subst_instance []` rebuilds universe sets
  with different proof terms.
- G13 probe on `typing_block`: unchanged (0 keys, monomorphic).
- `Print Assumptions checked_sprop_consistency` is identical to setmodel-m5.

Remaining restrictions:
- G2b: sources must be monomorphic (`mvp_monomorphicb md`). Lifting this
  needs ST/NewInd at an abstract instance: the target instance becomes the
  source's abstract instance, keys may mention source variables
  (`list@{u} Tree@{u}`), and the closedu bridge of NewInd (`cls`/`clt`,
  `closedu_ind_agree2 ... []`) must become a `subst_instance` bridge. With
  monomorphic sources, source variance is moot.
- Key instances must be closed (`closedu_instance 0`). For a monomorphic
  source this holds for every well-formed occurrence.
- `closedu_mindb md`/`mt` are kept as decidable checks. For a monomorphic
  source they hold whenever the key instances are closed, so they are not
  an additional restriction.

### G1 + G2 merge (2026-11-08, setmodel-m5)

- G1's late-field checks (`mvp_copy_late_termb`, `mvp_copy_orderb`,
  `mvp_copy_pi_domsb`) still run on the raw container fields. Soundness
  (`copy_late_typed` in `NestedMvpCtorTyping.v`) types a late field in the
  container's own universe context `Σu := (Σ0, cmd.(ind_universes))` with
  `mvp_check_sound ... mvp_mono_inst`, then instantiates at the key instance
  with `typing_subst_instance_decl` (`copy_univ_typing`, `copy_univ_inst`).
  The mk_pi case uses the instantiated sorts and `product_subst_instance`.
- Limitation: a late field of a polymorphic container may only mention
  monomorphic constants and inductives (`mvp_mono_inst`).
  `mvp_src_oki` stays monomorphic-only, which avoids ProofIrrelevance.
- `mvp_copy_okb_of_direct` uses `closedu_instance 0 k.1.2` in place of
  `mvp_monomorphicb cmd`.
- Combined test: `UWTree@{u} (A : Type@{u}) := wnode : (nat -> UWTree A) -> UWTree A`
  used at `Set` (`nmc_uwtree_copy_ok`, `nmc_uwtree_others_ok`,
  `uwt_container_env_ok`, `uwtree_nested_ok`, `uwtree_env_ok`).

### G3: dependent fields, phase 1 (done 2026-11-08, setmodel-m5)

Smallest coherent extension: **keys stay closed, containers and copies stay
non-dependent**. Only source constructor fields may depend, and only on
earlier *fixed* fields.

- **Restriction.** `mvp_source_okb`/`mvp_source_shapeb` (kn-free) replace
  `nondep_fields 0 (rev args)` by `forallb is_assumption (rev args)`. The new
  Σ-dependent positional check is `mvp_deps_okb Σ kn target md`
  (`NestedMvpTarget.v`, section "G3: dependent fields"), built from
  `mvp_fixedb g q t := no_ind_occ kn t && ~~ isSome (mvp_occurrence g q t)`
  and `mvp_depsb g nf q T`: every field is an assumption; a fixed field avoids
  the positions `nf` of earlier non-fixed fields; a non-fixed field
  (occurrence or recursive) satisfies `noccur_between 0 q`. Spec lemmas:
  `mvp_depsb_assumptions`, `mvp_depsb_nonfixed`, `mvp_depsb_occurrence`,
  `mvp_depsb_fixed`; the old check implies the new one
  (`mvp_depsb_of_nondep`). `mvp_deps_okb` is a new conjunct of
  `ModelNestedStep.mvp_block_checksb` and
  `ModelNestedEnv.mvp_nested_block_checksb`.
- **Compiler.** Unchanged. Fixed fields before `g` are copied by renaming;
  occurrence fields have no field dependencies, so their keys stay closed.
  Late fields (`mvp_late_fieldb`) still mention no field.
- **Target check.** `NestedSupportedTarget.nested_mvp_targetb` now requires of
  the originals only `nested_mvp_orig_constructorb` (assumptions,
  `rec_args_ok target []`, no result args) and keeps `nondep` for the copies
  (`nested_mvp_body_weak`, `nested_mvp_body_copy`).
  `mvp_compile_targetb Σ kn target md : mvp_source_okb -> mvp_deps_okb ->
  mvp_fields_okb -> nested_mvp_targetb ..` (proved via
  `mvp_original_fields_rec_args`).
- **Realization interface.** `block_shape.bs_bodies` now states
  informativeness and `cstr_indices = []` for all bodies, and `nondep` only
  for selected ones (`sel b = true -> nondep ..`). The ParsFit section and
  `GR.mvp_copy_pars_fit` take a `block_shape` at any selection `psel`.
  `nested_compiled_target_block_shape sel` needs `forall b, sel b = true ->
  #|originals| <= b` (copies only), and so does the `sht` hypothesis of ST /
  NewInd and the last component of
  `nested_compiled_target_environment(_unstaged)` and
  `mvp_compiled_target_environment`. ST instantiates it at
  `mvp_target_selection` (`target_selection_copies`).
  `block_family_small_selected` lost an unused hypothesis.
- **Typing.** No new typing argument was needed. `mvp_fields_typed`
  transports the fixed prefix (before `g`) from the source `on_cargs` with the
  same renamed context, so dependencies among fixed fields come for free; the
  `nondep` uses were only for bodies-None (`assumption_fields_none`).
- **Semantics.** `ST.field_transfer` and `tset/tsat/tsmall_fields_transfer`
  now ask `noccur_between 0 q t` only for occurrence fields
  (`mvp_occurrence .. = Some _ -> noccur ..`); the fixed case was already
  telescopic (`GR.nested_step_interp_renamed` under the shared valuation γ).
  `source_field_facts` takes `mvp_deps_okb`; the Ctor/Body sections of ST and
  NewInd have a `deps` context variable. No change to `field_corr` was
  needed, because copy fields remain non-dependent.
- **Tests** (`ModelNestedEnvTests.v`): container `natbox (n : nat)` with a
  term parameter (`dep_container_env_ok`);
  `node (n : nat) (v : natbox n) (l : list Tree)` accepted
  (`dep_tree_deps_ok`, `dep_tree_nested_ok`, `dep_tree_env_ok`);
  `node (l : list Tree) (v : natbox l)` rejected (`dep_bad_deps_rejected`,
  `dep_bad_rejected`). GuardTree, UWTree, ulist still accepted, Rose still
  rejected. `Print Assumptions checked_sprop_consistency` unchanged.
- **G13 probe delta** (`typing_block`, `scratchpad/g3/probe/Probe8.v`,
  `Probe9.v`): every constructor has 4 indices (G4) and `type_Case` has a
  let-in field. With `mvp_depsb`, all fixed fields pass, including fixed
  fields after a recursive one; every failure is a **recursive field**
  (`typing Σ Γ t T`) whose indices mention earlier fixed fields. That is the
  G3b/G4 lift: recursive fields with field-dependent indices.
- **Remaining restrictions (G3b).** Occurrence arguments mentioning fixed
  fields (`node (A : Type0) (l : list (prod A T))`) would need keys with local
  variables, i.e. copies abstracting over them; recursive fields (or mk_pi
  domains) mentioning fixed fields; dependent container fields; late fields
  mentioning fixed fields (`mvp_late_fieldb` checks in the parameter context
  only). Fields mentioning occurrence/recursive fields stay forbidden
  ("cannot be lifted").

### G4: indexed source blocks (phase 1 done, setmodel-m5)

Done (each step builds and `Print Assumptions checked_sprop_consistency`
is unchanged. Steps 1-6 lift no restriction; step 7 lifts the index
restriction on sources, a strengthening):

1. `block_shape.bs_bodies` (ModelNestedBlockRealization.v) asks
   `cstr_indices = []` only for selected bodies (copies), like nondep.
2. Compiler: `mvp_index_binder`, `mvp_original_indices b :=
   rev (map mvp_index_binder b.(ind_indices))`; `mvp_original_body` sets
   `nbv_indices`. Result indices were already the renamed source indices.
   `mvp_rec_shapeb kn u ars t` now takes per-body arities
   (`mvp_arities np bodies := map (np + #ind_indices)`), so recursive fields
   are `tInd kn i u args` with `#args = np + #indices_i`
   (`decompose_prods_rec_shape` in NewInd adapted).
3. Target shape: `nested_mvp_orig_constructorb` / `nested_mvp_orig_bodyb`
   (NestedSupportedTarget.v) no longer ask empty indices for originals;
   `nested_mvp_body_weak` dropped the index facts; new
   `nested_mvp_body_copy_indices` gives them for copies.
   `nested_mvp_body_check_of` (NestedMvpBodyCheck.v) takes the `ncc_indices`
   ctx_inst as an explicit premise; `nested_mvp_empty_indices` discharges it
   for index-free bodies (all copies, and originals while `mvp_block_okb`
   still forces `ind_indices = []`, via `mvp_original_indices_nil`).
4. ST: `mvp_indices_okb kn tg md` (ModelNestedSourceTransfer.v): every
   `cstr_indices` term and every `ind_indices` decl type is `src_occb`, and
   index decls are assumptions. Specs `mvp_indices_okb_spec`,
   `mvp_indices_okb_body`; `mvp_indices_okb_of_source` (from
   `mvp_source_okb` + `mvp_block_okb`, old checks imply new). `ctor_indices`
   now says compiled = renamed source indices; `ctor_cindices_transfer`;
   `ST.tsat_renamed` (assumption telescopes read identically after
   renaming kn to tg).
5. NewInd: `mvp_closedb` also checks `tclosed P #params (rev ind_indices)`
   (`mvp_closedb_indices`; derived in `mvp_closedb_typed` from
   `ind_indices_closed`). `ni_idxcl_new clo` reads it. `ni_cidx_new` is
   proved for indexed originals: target `rm_cidx`, valuation bridges
   (`cindices_vw`), `ctor_cindices_transfer`, `body'_indices`,
   `ST.tsat_renamed`. NewInd no longer has a `mvp_block_okb` hypothesis.

`Print Assumptions checked_sprop_consistency` (inside a functor over
`Z : IZFU`): IZFU parameters and primitive Float/Int63/String axioms only,
as before. Full `make -k -j16` in setmodel passes.

6. (G3b, phase 1) `mvp_depsb` (NestedMvpTarget.v): a non-fixed field
   before the first genuine occurrence (`q < g`, so a direct recursive
   field) may mention earlier fixed fields, but no earlier non-fixed field.
   New spec `mvp_depsb_leading`; `mvp_depsb_nonfixed` now needs `g <= q+i`
   (`mvp_depsb_occurrence` supplies it via `mvp_occurrence_some`, moved
   before `mvp_depsb`). `mvp_depsb_of_nondep` still holds (old check
   implies new). `mvp_original_fields_rec_args` adapted. Commit 3ec39ec7f.
   Since the source restriction is not lifted yet, this does not change
   the final theorem on its own: those fields are typed by the swap
   transport already used for leading fields.

7. (phase 1, commit 7927fb9c2) Restriction lifted: source blocks may be
   indexed.
   - Checks (NestedMvpTarget.v). `mvp_source_okb` / `mvp_source_shapeb`
     no longer ask `cstr_indices = []`. `mvp_block_okb` lost its indices
     conjunct (`mvp_block_okb_spec` has 3 conjuncts), and the old check is
     kept as `mvp_block_nil_indicesb` / `mvp_source_nil_indicesb`. New
     `mvp_indexed_okb Σ kn target md`: indices are assumptions; constructor
     indices pass `mvp_cindices_retainedb` (closed in `params ,,, args`, no
     kn, no target; needed for result validity in
     `mvp_original_constructor_valid`); and every body with indices has
     `#|args| <= mvp_first_occ (rev args)` for all its constructors.
     Lemmas: `_spec`, `_assumptions`, and `mvp_indexed_okb_of_nil` (old
     checks imply the new one). `mvp_arg_okb` / `mvp_arg_ok`: a copy key
     argument naming a block body also needs that body to be index-free
     (for `mvp_type_ind_src`).
   - `mvp_indexed_okb` was added to `mvp_block_checksb` (ModelNestedStep)
     and to `mvp_nested_block_checksb` (ModelNestedEnv); the latter also
     gets `mvp_indices_okb kn tg md`, which replaces
     `mvp_indices_okb_of_source` in `nested_cons_checked`
     (`mvp_indices_okb_of_source` now takes the old nil checks).
     `mvp_compile_valid`, `mvp_compiled_target_environment` and
     `mvp_compiled_target_model` gained the hypothesis `mvp_indexed_okb`.
   - Typing (NestedMvpCtorTyping.v). The section hypothesis is `hidx`.
     `mvp_rename_fixes`, `mvp_indices_wf` (wf_local of `params ,,, indices`
     from `onArity` + `ind_arity_eq` + PCUICTelescopeWf), and
     `mvp_indices_fixed(_by)`: indices are typed in Σ0, so both renamings
     fix them. `mvp_original_body_indices`: the compiled indices equal the
     source indices. `mvp_rename_arities` and `mvp_body_sort_wf` use these
     (no indices-nil rewrite left).
   - Result typing. `mvp_concl_typed`: `cstr_concl` is typed at
     `tSort (ind_sort b)` in Σs, `params ,,, args`, via `on_ctype` +
     `cstr_eq` + `it_mkProd_or_LetIn_body` twice,
     `PCUICAlphaAdmissible.inversion_tInd` (it already existed, so no new
     inversion lemma), `declared_inductive_inj`, `type_Ind` and
     `mvp_sort_id`. Plus `mvp_cindices_rename` and `mvp_args_rename`
     (mvp_rename = sw on the source terms, through `mvp_field_rename` on
     the conclusion), `mvp_leading_fields` and `mvp_original_fields_swap`
     (no genuine occurrence: compiled fields = swap of `cstr_args`).
     `mvp_fields_typed`: `hres` has the extra premise
     `#|A| <= g -> Ξ = nested_map_context sw (rev A)`. The `hres` of
     `mvp_original_ncc_typed` cases on `ind_indices b`. If it is empty,
     `cstr_indices = []` follows from `ctx_inst_length on_cindices` and the
     old route applies. Otherwise the result typing is the swapped
     `mvp_concl_typed`.
   - `mvp_original_ncc_indices`: `ncc_indices` from `on_cindices` via
     `rename_ctx_inst sw` (vacuous when the indices are empty).
   - NestedMvpBodyCheck.v: `mvp_original_indices_eq` and
     `mvp_original_arity_wf` replace `mvp_original_indices_nil`; the
     original ncc_indices bullet uses `mvp_original_ncc_indices`.
   - The final theorem gets stronger: indexed sources satisfying the
     checks are now accepted, and the old verdicts are implied.
8. Tests (commit 684dde535, ModelNestedEnvTests.v). Accepted:
   `idx_block` = `T : nat -> Type0 := leaf : T 0 | node (n : nat) (u : U)
   (t : T n) : T (S n) with U := mk : list U -> U` over `nmc_ln_env`
   (`idx_nested_ok`, `idx_env_ok`). Rejected: `idx_bad_block` (node takes
   `list U`), by `mvp_indexed_okb` (`idx_bad_indexed_rejected`,
   `idx_bad_rejected`; since G7a the block is accepted and is called
   `idx_mixed_block`, see "G7a DONE"). All earlier verdicts are unchanged (full build):
   GuardTree, UWTree, ulist, natbox and dep_tree accepted; Rose, ptree,
   uopen and dep_bad rejected. NestedMvpBodyCheckTests needed one extra
   `vm_compute` argument.
9. G13 probe rerun (scratchpad g3/probe/Probe10.v, typing_block over
   typing_environment).
   - `mvp_indexed_okb` = true and `mvp_indices_okb` = true: every
     constructor has `mvp_first_occ = #args` and retained indices.
   - `mvp_block_okb`, params-assumptions, copies_valid, order, copy_sorts
     and copy all pass.
   - Still failing:
     - `mvp_source_shapeb` and `mvp_deps_okb`: only type_Case (let-in
       field; G6-style).
     - `mvp_fields_okb`, one or more fields per constructor:
       `All_local_env` (Rel, Sort, Const, Ind, Construct, Fix, CoFix,
       Prim), `ctx_inst` (Ind, Construct, Proj), `All` (Fix, CoFix),
       `case_side_conditions` / `case_branch_typing` (Case),
       `primitive_typing_hyps` (Prim), `convSpec0` (Cumul), and an
       applied head (a `tApp` field, e.g. `lift_typing typing ..`, in Prod,
       Lambda, LetIn, App).
   - So what is left on typing_block is G5 (indexed containers:
     All_local_env, ctx_inst, All over a predicate) and G6 (lambda or
     applied arguments, constant heads, the let-in field), plus G2 if
     the list keys carry universes. G4 no longer blocks it.

Open (phase 2):

- Indexed bodies whose constructors have a genuine occurrence (e.g.
  `node (n : nat) (l : list (T 0)) (t : T n) : T (S n)`). The compiled
  context differs from the swapped source context at the occurrence fields,
  and PCUIC has no strengthening lemma, so typing the indices (and late
  fields that mention fixed fields) needs a check-based route: generalize
  `mvp_late_fieldb` to lower by `q - g`, run `mvp_check` in
  `params ,,, rev prefix` (wf from `on_cargs`), then swap and weaken; the
  same for each index. `mvp_infer` must handle `tConstruct` (indices like
  `0`, `S n`), and probably annotated `tApp`.
- Copy key arguments naming indexed block bodies (`mvp_arg_okb` now asks
  `is_nil ind_indices`; `mvp_type_ind_src` needs the index route).
- Indexed containers are G5, not G4.

### G5: indexed containers (phases 1-3, 4a, 4b-Corr and 5 done, setmodel-m5; 4b target/typing and 6 open)

Findings (2026-11-09):

- Typing-block containers (probe on PCUICTyping, format
  npars/npars_rec/#params/#indices):
  - `All_local_env` 1/1/1/[1], key args [lam; rel];
  - `ctx_inst` 2/2/2/[2], [lam; rel; rel; app];
  - `All` 2/2/2/[1], [ind; app; rel/app];
  - `case_side_conditions`, `case_branch_typing` 12/12/12/[0], lam args;
  - `primitive_typing_hyps` 4/4/4/[1], lam args;
  - `convSpec0` (type_Cumul) 6/4/6/[3], lam and other args.
  Every G5 container of the typing block has uniform parameters
  (npars_rec = npars) except `convSpec0`. All of them also have lambda or
  applied key arguments (G6). So G5 alone removes no probe failure. It is
  only useful together with G6.
- **Nonuniform container parameters (decision needed).** Making them copy
  indices is not a local change. A container constructor's result mentions
  its nonuniform parameter as a bound variable (`All2i_cons : .. ->
  All2i (S n) l l' -> All2i n (x::l) (y::l')`), but a copy's context only
  binds the uniform prefix. So each copy constructor needs extra leading
  fields binding the nonuniform values, and copy values become
  `<k; enc (np ++ vals)>` instead of `<k; enc vals>`. This breaks the
  value-identity design (container-at-args = copy-at-args as sets) that
  `block_realization`, ST (`container_field_transfer`) and pars-fit rely
  on. It also bumps universes when the nonuniform parameters live in
  `Type`. Options: (a) keep `ind_npars_rec = #params` (current); (b) a
  value translation (copy value = container value with the leading
  nonuniform fields dropped), proved as a bijection in the realization, and
  ST transfer up to it, which is a redesign of the transfer; (c) a kernel-side
  argument that every nonuniform parameter is determined by the indices.
  Only `convSpec0` needs it in the typing block, and it is also G6.
  **Decided 2026-11-09 (user): option (a).** Nonuniform container
  parameters stay forbidden (`ind_npars_rec = ind_npars = #params`, checked
  by `mvp_icontainer`). **Deferred item:** lift them later, via (b) or (c).
- **Indices with uniform parameters keep value shapes identical** (copy
  constructor fields = container fields with the key substituted, copy
  result indices = substituted container result indices). But real indexed
  containers (`All_cons x l : P x -> All P l -> All P (x::l)`, `vec`) need
  dependent container fields: recursive-field indices and fixed fields
  mention earlier fields. So the old `block_shape` / `block_env` semantics
  (closed fields in the parameter env) must generalize. That is phase 1.

Phase 1 (done): `theories/ModelNestedIndexedRealization.v`, a new semantic
core, standalone; nothing uses it yet.

- `indexed_rec kn sel uv n depth t` / `classify_ifield`: recursive field
  `tInd (kn,b) uv (params-at-depth ++ idx)`, giving `ik_rec b idx`,
  `ik_pi .. X b idx` or `ik_fixed`. `iblock_shape md sel`: all parameters
  uniform assumptions, bodies non-prop, selected constructors with
  assumption-only arguments (dependent fields allowed).
  `block_shape_iblock_shape`.
- `iblock_field` / `iblock_fields`: fields evaluated in the real
  telescope environment (`scons` of earlier values onto `penv As`).
  Recursive fields give `P (b, (map interp idx, a))`.
  `iblock_operator .. As` is over `nat * (list ZFSet * ZFSet)` and adds
  `cindices .. As values = Is`.
  `iblock_original Σ kn b u v As Is := g_ind (kn,b) u v (As ++ Is)`.
- `Section IBlock`: `iblock_fixed_point As Is b x : #|As| = n ->
  pars_fit g md w As -> sel b -> (x ∈ iblock_original .. As Is <->
  nested_lfp (iblock_operator .. As) (b,(Is,x)))`, via `em_ind` and
  `em_rec`, with `tenv_prefix` and `iblock_fields_upgrade`.
- `Section ITransport`: `ifield_corr q Ec Et tc tt` (rec: copy_rel and
  equal index values; pi: equal domain, level, and index values at every
  argument; fixed: equal semantics). `ifields_corr q Tc Tt ic it Ec Et`
  quantifies over every value of the earlier field, and its nil case asks
  equal constructor indices. Then `ictors_corr`, `iblocks_corr`,
  `ifields_transport_fwd/bwd`, `iblock_transport_fwd/bwd` and
  `iblock_realization b j Is : iblocks_corr -> .. -> nth_error copies b
  = Some j -> iblock_original Σ kt j ut v Bs Is ≡ iblock_original Σ kn b
  uc v As Is`.

Phase 2 (done, commit f146e32f3):

- `theories/NestedMvpIContainer.v` (new, after `SupportedNestedSpec.v` in
  both project files). `mvp_icontainer cdecl`: uniform parameters
  (`ind_npars_rec = ind_npars = #params`, all assumptions), bodies
  non-prop, constructor arguments assumption-only (dependent fields and
  indices allowed). Spec record `icontainer_spec` and `mvp_icontainer_spec`
  (iff). `mvp_iocc Σ kn t`: `tInd ind u args`, foreign container with
  `mvp_icontainer`, `#|args| = ind_npars + #|ind_indices|`, key prefix
  (`firstn ind_npars`) all `nested_arg kn`, index suffix block-free
  (`no_ind_occ kn`, may mention earlier fields). `mvp_iocc_spec` (iff).
  Old implies new: `nested_container_icontainer : nested_container cdecl n
  -> mvp_icontainer cdecl /\ ind_npars = n`, `nested_occ_iocc :
  nested_occ Σ kn t -> mvp_iocc Σ kn t`. The shared `nested_container` /
  `nested_occ` are untouched. Nothing uses the new checks yet.
- `NestedMvpInfer.v`: `mvp_infer` has a `tConstruct` case (mirrors `tInd`,
  telescope `List.rev (cstr_telescope ind mdecl cdecl u)`, result
  `cstr_node_type`), sound via `type_Construct` in `mvp_infer_sound`. Needed
  to check copy result indices like `S n` or `x :: l` (phase 4 below).
  Full build green.

Next phases (not started). Numbered as the coordinator's phases 3-5 plus
the lift:

3. Compiler (`NestedMvpCompile.v`). `mvp_occurrence` must put only the
   uniform prefix `firstn (ind_npars cmd) args` into the key and keep the
   index suffix (renamed + lowered) for `nfv_container .. indices`; keys
   then dedup on the prefix only. `mvp_copy_body`: `nbv_indices` = the
   container body's `ind_indices` under `subst (rev k.2)` at the parameter
   depth and `@[ui]`. `mvp_copy_constructor`: result `params_at ++ map
   (subst (rev k.2) #|args| ∘ @[ui]) cstr_indices`. `mvp_classify` /
   `mk_rec` / `mk_pi` must carry the index suffix (as `indexed_rec` in
   `ModelNestedIndexedRealization.v`), and `mvp_copy_field` emits
   `nfv_container (C,b) .. params_at [] idx'` with `idx' = subst (rev k.2)
   q idx@[ui]`. For index-free containers the output must be literally the
   old one (so existing tests and `mvp_compile_valid` keep their
   computation). Expect breakage in every proof that unfolds
   `mvp_occurrence` (keys of length `#|args|`, `mvp_key_ok`'s
   `nested_container cmd #|k.2|` becomes `mvp_icontainer cmd /\ #|k.2| =
   ind_npars cmd`): NestedMvpTarget, NestedMvpCtorTyping (`copy_container`
   line ~881), ModelNestedEnv 240-248, ModelNestedNewInd 887, ST 286-293.
   Migrate those by `nested_container_icontainer` where the old fact is
   only used for the uniform-parameter and assumption facts; the places
   that use `cstr_indices = []` / `nondep_fields` need phases 4-5.
4. Typing of indexed copies. Obstacle found: copy result indices, recursive
   field indices and late items live in a copy context whose recursive
   fields are copy-typed, which differs from the container context, and
   there is no strengthening lemma in pcuic/setmodel/safechecker. So do
   not transport the container's `on_cindices`. Use the check-based route
   that G1's `copy_late_typed` already uses: require (decidably) that
   recursive-field indices, pi domains, late fields and result indices
   mention only the leading (pre-first-occurrence) fields; lower them past
   the later fields, `mvp_check` them in `Σu ; cmd.params ,,, lead`, then
   `copy_univ_inst`, `copy_lead` (which already handles a dependent
   prefix), and weaken. Result indices need a ctx_inst-producing variant
   of `mvp_check` against the copy body's index telescope (that is why
   `tConstruct` was added). `nct_result` then follows as in
   `mvp_concl_typed`. Arities: copy `nbv_indices` typing from the
   container's `onArity` under `copy_lead` (the arity context is the
   container params context, so `copy_lead` applies directly). `vec` and
   `All` satisfy the restriction (their indices mention only leading
   fields `x`, `n`/`l`).
5. Semantics. Replace `block_realization` by `iblock_realization` in GR
   (`completed_block_realization`, which needs a `completed` variant
   building `iblocks_corr` from the compiled copy: rec/pi index equality
   is `interp` commuting with `subst (rev key)` at the container env;
   fixed fields as now), in ST `container_field_transfer` (the container
   type `C keys idx` at index values `map interp idx`), and in pars-fit
   (key prefix only). `block_shape_iblock_shape` gives the old instances
   for free.
6. Lift and tests: switch the MVP gate (`mvp_field_okb`, `mvp_key_ok`,
   `mvp_container_okb`) from `nested_occ`/`nested_container` to
   `mvp_iocc`/`mvp_icontainer` plus the phase 4 leading-fields restriction.
   Tests: `vec (A : Type) : nat -> Type` used as `vec T n` accepted; an
   `All`-like container with a direct key argument accepted; rejections for
   a nonuniform container parameter and a lambda key argument (G6); earlier
   verdicts (GuardTree, UWTree, ulist, natbox, dep_tree, G4 idx_block
   accepted; Rose rejected). Then rerun the G13 probe (expected: no
   typing-block change until G6, see findings above).

Phase 3 (done, commit 78385ee34): the compiler carries container indices.
Pure refactor: the occurrence condition is still `nested_occ`, so every
existing proof keeps working by deriving "no indices" from it.
- `mvp_field_kind` is `mk_rec b idx | mk_pi na s1 s2 X b idx | mk_fixed`.
  `mvp_uniform_rec C uv n ics d t` / `mvp_classify .. ics ..` take
  `ics = mvp_icounts cmd` (index count per body) and require `#|args| = n
  + nth b ics 0`; they return the suffix `skipn n args`.
- `mvp_ind_npars ind args` (container `ind_npars`, `#|args|` if the
  lookup fails) splits an occurrence; the key is `firstn` of it,
  `mvp_occ_indices` (renamed, not lowered) the suffix, placed in
  `nfv_container .. indices` by `mvp_original_field`.
- `mvp_copy_field` emits `idx' = subst (rev k.2) q idx@[k.1.2]`;
  `mvp_copy_cindices k c q` is the copy constructor's result-index suffix;
  `mvp_copy_indices k b` (via `mvp_copy_index_binder`) is the copy
  body's `nbv_indices`.
- Index-free bridges (NestedMvpCompile.v tail): `mvp_ind_npars_occ`,
  `mvp_occ_indices_occ`, `mvp_firstn_occ`, `mvp_occurrence_indices`,
  `mvp_uniform_rec_spec/_canonical`, `mvp_index_free` (+`_of`),
  `mvp_classify_rec/_pi` and their `_free` versions,
  `mvp_copy_indices_nil`, `mvp_copy_cindices_nil`,
  `nested_container_body_indices`, `nested_container_index_free`;
  NestedMvpTarget: `mvp_keys_index_free`.
- ModelNestedMvpCorr: `mvp_key_certb` gained two conjuncts (container
  bodies index-free, constructors result-index-free), proved in
  ModelNestedEnv `mvp_occurrences_okb_typed` from `nested_container`.
  `classify_mvp`/`uniform_rec_mvp` assume `forall b, nth b ics 0 = 0`.
- Assumptions of `checked_sprop_consistency` unchanged.

Phase 4a (done, commit 0e666917e): `theories/NestedMvpILead.v`.
- `mvp_inst_check lk oki Γ ts Δ` (ctx_inst by inference; each type must
  infer to a sort) and `mvp_inst_check_sound` (gives
  `ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) Γ ts Δ`,
  the `ncc_indices` shape) plus `mvp_inst_check_length`.
- RESTRICTION `mvp_copy_lead_okb Σ C cmd`: for every container
  constructor with `A = rev cstr_args` and `g = mvp_lead C A` (number of
  leading fields not mentioning `C`), every recursive field (`mk_rec b
  idx` at depth q) has `idx` avoiding the `q - g` non-leading fields
  (`mvp_lower_okb`) with lowered `idx` accepted by `mvp_inst_check` in
  `mvp_lead_ctx c = cmd.params ,,, rev (firstn g A)` against
  `mvp_index_tele g cb = rev (lift_context g 0 cb.ind_indices)`; same for
  `mk_pi` (lowering `S (q - g)`, so the index avoids the pi binder);
  result indices (lowering `#|A| - g`) against the own body's telescope.
  Pi domains and late fixed fields keep the G1 rule. Checks are in the
  container's universe context (`mvp_mono_inst`), as `copy_late_typed`.
  `vec` (`vcons n x v`) and `All` (`All_cons x l p r`) satisfy it.
- Lemmas: `mvp_lead_le`, `mvp_lead_spec` (leading fields are C-free),
  `mvp_lead_stop`, `mvp_lead_fieldsb_spec`, `mvp_lead_fieldb_rec/_pi`,
  `mvp_copy_lead_okb_spec` (per-field and result reading),
  `mvp_copy_lead_okb_of_free` (every old index-free container passes).

Phase 5 and the 4b certificate (2026-11-09, commits a932041b0, bc32be819,
fb9b708cf):

- `ModelNestedIndexedRealization.v` ported from `env_model` to
  `realized_env_model Σ g` (`rm_ok`/`rm_ind`/`rm_rec`); it now Includes
  `ModelNestedStep` and is Included by `ModelGenericBlockRealization` (GR).
  In `_RocqProject(.in)` it moved right after `ModelNestedStep.v`.
- Indexed certificate (MNIR, Section `ICertificate`, inside the module
  because of `wfm`): `nested_spec_term args ui q t := subst (rev args) q
  (subst_instance ui t)`, `nested_idx_certb` (indices wfm at `q+npars` and
  target indices = spec of source indices), `nested_ifield_certb` over
  `classify_ifield` (rec/pi carry an index certificate; pi at `S q`),
  `nested_ifields_certb` (nil case: result-index certificate),
  `nested_ictors_certb`/`_ibody_`/`_icopies_`/`nested_icopy_certb`,
  `nested_icopies_certb_nth`.
- GR Section `ICorrespondence` (over `iblock_shape` for both blocks):
  `ienv_rel`, `ifixed_corr`, `iidx_corr`, `nested_ifield(s)_corr_of_cert`,
  `nested_ictors_corr_of_cert`, `nested_compiled_iblocks_corr`, and
  `nested_compiled_iblock_realization b j Is` (any index values `Is`).
- MvpCorr: classification bridge `classify_ifield_mvp` (needs the count
  check `mvp_countb`: an `indexed_rec` hit has exactly `nth b ics 0`
  indices, which `indexed_rec` itself does not check), target-side
  `iclassify_canonical(_pi)`, `iclassify_spine_fixed`; Section
  `IOccurrence`: `mvp_copy_ifield(s)_certb`, `mvp_icontainer_ok`,
  `mvp_compile_icopy_certb` (no index-freeness hypotheses);
  `mvp_ikey_certb`, `mvp_ioccurrences_okb`, `mvp_compile_icopies_certb`.
- New decidable gate check `mvp_counts_okb Σ kn target md`
  (`mvp_container_countb`: field index counts over `rev cstr_args` and
  wfm of `cstr_indices`), with `mvp_ioccurrences_okb_of :
  mvp_occurrences_okb -> mvp_counts_okb -> mvp_ioccurrences_okb`. It is a
  runtime check, not derived from typing: `container_fields_typed` only
  gives `no_ind_occ`/`ind_occ_ok`. It is in ST `mvp_transfer_okb`
  (`occurrences && monomorphic && counts`) and in ModelNestedEnv
  `mvp_nested_transfer_okb` (`monomorphic && counts`); every existing
  test still passes (all earlier verdicts kept).
- ST `container_field_transfer` now goes through
  `nested_compiled_iblock_realization` (with `block_shape_iblock_shape`
  and `Is = []`); the old index-free route (`mvp_compile_copies_certb`,
  `nested_compiled_block_realization`) is still present but unused there.
- 4b target (done, a489aa048): `nested_mvp_itargetb` (NestedSupportedTarget)
  checks copies orig-style (`forallb is_assumption` fields + `rec_args_ok`,
  indices allowed); `nested_mvp_targetb_itargetb` keeps the old check as a
  special case. All `nested_compiled_target_*` theorems (supported,
  environment, model, checked) take `itargetb`; the copy selection is
  `nested_compiled_target_iblock_shape` (any selection). `iblock_shape` and
  `block_shape_iblock_shape` moved to ModelNestedBlockRealization (before the
  module), with `iblock_shape_block_shape_none`; MNBR has
  `block_family_small_any`. ST `sht`, both `mvp_copy_pars_fit` /
  `mvp_container_pars_fit` (GR and ModelNestedMvpParsFit), ModelNestedEnv,
  ModelNestedNewInd and NestedMvpBodyCheck (`mvp_compiled_target_environment`
  output `forall sel, iblock_shape mt sel`) are on `iblock_shape`.
  `rec_args_ok` on copies is not implied by the index-free gate in general
  for indexed containers: once the gate admits them (phase 6) the copies'
  orig-style check must be proved from the new gate or added to it as a
  decidable runtime check on the compiled copies (an index whose type
  mentions the block would make the field recursive).
- 4b typing, done so far (1a19d5b94, ec03a0fb3):
  - NestedMvpCtxInst.v: `tele_mapped`, `ctx_inst_transport` (map a
    `ctx_inst` along any `F` commuting with single substitution),
    `tele_mapped_mapi`, `ctx_inst_join` (append for assumption telescopes),
    `ctx_inst_sub_assumptions`, `assumption_context_rev_In`.
  - NestedMvpCtorTyping: `mvp_type_iind` (indexed `type_Ind` for target
    bodies: params prefix by `ctx_inst_params`, indices by a given
    `ctx_inst` over `subst_telescope (rev params_at) 0 (rev indices@uabs)`);
    Section Copy: `copy_lead_term` (`copy_lead` for any `t : T`; `copy_lead`
    derived), `copy_lead_inst` (a `ctx_inst` checked in `Σu` over
    `cmd.params ,,, Ξ` read in the target under `ui` and the key
    substitution), `ctx_inst_weaken_ctx`.
  - NestedMvpILead: `mvp_ctx_check lk oki Γ Δ` + `mvp_ctx_check_sound`
    (gives `wf_local Σ (Γ ,,, Δ)`), `mvp_ctx_check_assumptions`.
  - NestedMvpCtorTyping (before Section Env): `mvp_params_at_nth`,
    `subst_params_at_lift`, `mvp_copy_indices_context` (general: copy index
    context = `subst_context (rev k.2) 0 bc.indices@[ui]` for assumption
    indices), `closed_ctx_subst`; Section Copy: `copy_indices_wf b0 bc :
    nth_error cmd.bodies b0 = Some bc -> mvp_ctx_check (lookup_global D)
    mvp_mono_inst [] bc.indices -> (copy index context = bc.indices@[ui]) ×
    wf_local Σ (md.params ,,, copy index context)` (item 1 of RESUME HERE,
    typing side).
  - Gate side (NestedMvpILead, after Section Lead): `mvp_copy_indices_okb
    D cmd` with `_spec` (per body) and `_of_free` (index-free containers
    pass). Not yet in `mvp_container_okb` (phase 6).
  - NestedMvpBodyCheck: `mvp_copy_arity_wf` (copy arity binder context from
    the restriction); `mvp_copy_arity_check` and `mvp_copy_body_check` use
    it, discharging the restriction from `mvp_keys_index_free` for now.
    `copy_body_sort_wf` no longer uses `copy_body_shape` (any indices).
- `Print Assumptions checked_sprop_consistency`: only the IZFU parameters
  (`Z.*`) and primitive Int63/Float/String axioms.

- Item 3 (2026-11-09, commits 2831ac1e5, e7713f503): copy constructors
  with indexed recursive fields are typed.
  - NestedMvpILead: `mvp_lead_prefix` (a no-occurrence prefix lies inside
    `mvp_lead`).
  - NestedMvpCtorTyping, before Section Env: `closedn_ctx_rev_nth`,
    `closed_tele_subst`, `ctx_inst_forallb`, `lift_TermTyp_map`.
  - Section Copy:
    - `copy_indices_facts` (closedness, `wf_universes`, `wf_local Σ
      bc.indices@[ui]`), `copy_target_tele` (the target index telescope of a
      copy is `rev bc.indices@[ui]`);
    - `copy_index_inst` (index arguments checked by `mvp_lead_instb` in the
      lead context are a `lift_typing` `ctx_inst` in the target, at
      `md.params ,,, (Ξ' ++ subst_context (rev k.2) 0 Λ@[ui])`);
      `copy_lead_inst` and `ctx_inst_weaken_ctx` now output `lift_typing`;
    - `copy_lead_wf`, `copy_params_wf`, `copy_args_wf`;
    - `copy_fields_typed`: any `idx`; `hrec` carries the `mvp_lead_instb`
      fact; the `hinv` is split into an "inside the lead" equality and a
      prefix relation `∑ Ξ', Ξc = Ξ' ++ SΛ` past the lead;
    - `copy_ncc_typed` (premises `hlead`, `hcix`, `hassum` instead of the
      index-free shape);
    - `copy_nct_wf`, `copy_fields_lead`, `copy_rev_mapi_vass`, and
      `copy_ncc_indices`: the `ncc_indices` premise of copy constructors.
  - Outside Section Copy: `mvp_copy_hyps` (all copy hypotheses from
    `mvp_order_okb` + `mvp_copy_okb`; `hassum` still from
    `copy_body_shape`), `mvp_copy_ncc_typed`, and `mvp_copy_ncc_indices`.
- Phase 6a (commit 1f1763b7d), gate side:
  - `mvp_container_okb` now takes `Σ` and adds `mvp_copy_lead_okb Σ k.1.1
    cmd && mvp_copy_indices_okb Σ cmd` (both hold for index-free
    containers, so verdicts are unchanged).
  - New runtime check `mvp_copies_recb Σ kn target md` (conjunct of
    `mvp_copy_okb`): every compiled copy satisfies `nested_mvp_orig_bodyb`
    (assumption fields, `rec_args_ok`, informative sort, no captures).
    Reason: once copies may have dependent fields, `rec_args_ok` (no later
    field mentions a recursive field, e.g. `c : forall (x : C A) (p : P x),
    C A` would violate it) does not follow from the container checks. It is
    decidable and implied for index-free non-dependent containers
    (`nested_mvp_targetb_itargetb`), so the earlier verdicts stay.
  - `mvp_copy_okb_spec` now returns a pair: the 6-tuple per key, and
    `mvp_copies_recb`. `mvp_copy_okb_of_direct` gets the new hypotheses.
  - `mvp_compile_itargetb` (originals as before, copies by
    `mvp_copies_recb`) replaces `mvp_compile_targetb` in NestedMvpBodyCheck
    and ModelNestedEnv. `mvp_compile_targetb` is now unused; it depends on
    the index-free gate, so delete it in stage 2.
  - NestedMvpBodyCheck: `nested_mvp_body_check_of` drops its unused
    `nested_mvp_targetb` premise. The copy arity and body checks take the
    index-telescope restriction from `mvp_copy_indices_okb` (via
    `mvp_copy_okb_spec`), no longer from `mvp_keys_index_free`. The copy
    `ncc_indices` bullet uses `mvp_copy_ncc_indices`, no longer
    `nested_mvp_empty_indices`.

### G6: field-by-field probe and design (2026-11-09, setmodel-m5; stopped for a decision)

Probe: `Probe11.v` / `Probe12.v` / `Probe13.v` in the session scratchpad
(`.../scratchpad/g6/`), on `PCUICNativeTypingData.typing_block` like
`g3/probe/Probe10.v`. For every field rejected by `mvp_field_okb` it prints
the container, its npars / npars_rec / #params / #indices, the
`mvp_icontainer` / assumption-params / `mvp_copy_indices_okb` verdicts, a
shape per key argument, and whether the index arguments are block-free.
Key-argument shapes: `direct` (`direct_occ`), `closed` / `open` (block-free,
closed or mentioning constructor fields), `lamN(h)` (N lambdas whose body has
head `h` and mentions the block), `app(h)` (block-mentioning application with
head `h`).

| constructor(s) | field | container (np/nprec/#par/#idx) | icontainer, params ass., indices ok | key arguments | other blockers besides G6 |
|---|---|---|---|---|---|
| Rel, Sort, Const, Ind, Construct, Fix, CoFix, Prim | `All_local_env (λ Γ0. lift_typing0 (λ _ _. typing Σ.. Γ0 _ _)) Γ` | All_local_env 1/1/1/1 | yes, yes, **no** | `lam1(const lift_typing0)` | δ: the block occurs under the constant `lift_typing0` → `lift_sorting` (a `prod` / `sigT` / `option_default` match over the judgment); Π-typed parameter; index type `context` fails `mvp_ctx_check` |
| Prod, Lambda, LetIn, App | `lift_typing typing Σ Γ (judgment ..)` | none: the field is a β-redex `((λ Σ Γ. lift_typing0 (λ _ _. typing ..)) Σ Γ) j` | - | - | β+δ+ι in the **field** itself (the recursive occurrence only appears after unfolding `lift_typing0` / `lift_sorting` / `option_default`); not a container occurrence |
| Ind, Construct, Proj | `ctx_inst (λ Γ _ _. typing Σ.. Γ _ _) Γ args (rev ..)` | ctx_inst 2/2/2/2 | yes, yes, **no** | `lam3(ind typing)` (pure lambda, direct body), `open` (`Γ`, a constructor field) | open key argument (copy would depend on a field variable); index types `context`, `list term` fail `mvp_ctx_check` |
| Fix, CoFix | `All (on_def_type (λ Γ. lift_typing0 ..) Γ) mfix`, likewise `on_def_body`, `on_obligation` | All 2/2/2/1 | yes, yes, **no** | `closed` (`def term`), `app(const on_def_*)` | closed key argument (semantic side open since G1); δ through `on_def_*` and `lift_typing0`; index type `list A` mentions a parameter |
| Case | `case_side_conditions ..`, `case_branch_typing ..` | 12/12/12/0 | yes, yes, yes | 10 × `open`, `lam2(ind All_local_env)` (nested twice), `lam4(ind typing)` | open key arguments; a lambda whose body is another container occurrence; plus the `type_Case` let-in (`mvp_deps_okb`) |
| Prim | `primitive_typing_hyps cf (λ Σ Γ _ _. typing ..) Σ Γ p` | 4/4/4/1 | yes, yes, **no** | `open`, `lam4(ind typing)`, `open`, `open` | open key arguments; index type `prim_val term` (applied constant) |
| Cumul | `cumulSpec0 ..` | 6/4/6/3 | **no** (nonuniform), yes, no | 3 × `open`, `lam4(ind typing)`, `open`, `closed` | nonuniform parameters (G5 decision (a): stays forbidden) |

Why the index checks fail (`Probe13.v`): `mvp_ctx_check` rejects
`context` (a constant; it infers a sort but the check still fails),
`list term` (`mvp_infer` = `None`: `list`'s parameter sort is
`Type@{list.u}` and `term : Set`; `mvp_infer` compares sorts syntactically,
without cumulativity), `list A` (mentions a container parameter; the check
runs in the empty context) and `prim_val term` (applied constant).

Conclusions.
1. **No typing-block field is blocked by G6 alone.** Every failing field
   also needs at least one of: open key arguments (field variables in the
   copy key), δ-unfolding of constants that wrap the recursive occurrence
   (`lift_typing0`, `lift_sorting`, `on_def_*`), closed key arguments
   (semantic side), cumulative / constant index types, the `type_Case`
   let-in, or nonuniform parameters. A G6 restricted to "lambda whose body
   is a direct occurrence" lifts 0 of the 22 failing probe fields.
2. The **pure-lambda** G6 case (key argument `λ x̄:Ā. tInd kn pars idx`)
   occurs in the probe only in `ctx_inst`, `primitive_typing_hyps`,
   `case_*` and `cumulSpec0`, always next to open key arguments.
3. The task's example `node (l : list nat) (h : All (fun n => T n) l)` needs,
   besides the lambda key argument, the closed key argument `nat` (G1 left the
   semantic side of closed key arguments open: `mvp_arg_okb` admits only
   direct key arguments) and an index type mentioning a parameter (`All`'s
   index `list A`, rejected by `mvp_copy_indices_okb`, as `eqbox` in the G5
   tests).
4. The Prod/Lambda/LetIn/App fields need positivity through
   β/δ/ι-reduction of the field type (Rocq's kernel does `whd_all` there).
   That is a separate, larger feature than higher-order key arguments.

Design of the smallest coherent pure-lambda G6 (not implemented; for the
decision below).
- Gate: `mvp_arg_okb` additionally accepts a container parameter of type
  `Π x̄:Ā. Sort b` (Ā block-free, closed after instantiating earlier
  parameters) with key argument `λ x̄:Ā. tInd target j inst pars idx`
  (binder types syntactically equal to Ā; `idx` block-free and in x̄ only).
  `mvp_rec_fields_okb` accepts container fields `P ā` (parameter applied to
  block-free arguments) next to `P`.
- Compiler: `mvp_copy_field` β-reduces the head redex `(λ x̄. B) ā` produced
  by `subst` at a lambda key argument (`mvp_view_of_term` then sees the
  direct occurrence `B[ā/x̄]`).
- Typing: the compiled field is a direct reference, so `mvp_check` /
  `mvp_infer` need no lambda case; `mvp_infer` would need tLambda / tApp
  only to type-check the source key argument, which the gate checks
  syntactically instead.
- Semantics: pars-fit needs `interp (λ x̄. tInd ..) ∈ interp (Π x̄:Ā. Sort b)`
  (a closed-lambda interpretation lemma: Π-membership from
  `block_family_small_any` pointwise); the realization (`ifield_corr`) needs
  semantic β for `interp (P ā)` at `P ↦ interp λ`.
- Tests: own container `pbox (P : nat -> Type) := pb : P 0 -> pbox P` with
  `pbox (fun n => Tree)` (rejected in the G5 tests) accepted; `All` itself
  only after items 3a/3b below.

**Decision needed** (user). Options:
- (A) Implement the pure-lambda G6 above as specified. About 3 units
  (gate + compiler β + `rec_fields` for applied parameters + pars-fit for
  Π-typed parameters + semantic β in the realization). Lifts 0 probe
  fields; accepts `pbox (fun n => Tree)`-style containers only.
- (B) First do the prerequisites shared with the requested example:
  (B1) closed key arguments, semantic side (pars-fit of a closed block-free
  key argument: needs the interpretation of a closed checked term, via
  `mvp_infer_sound` + `model_sound`); (B2) index types checked after
  instantiating the container parameters with the key arguments, and with
  cumulativity for sorts in `mvp_infer`. Then (A). Together they accept
  `All (fun n => T n) l`. Still 0 probe fields.
- (C) Target the typing block: requires open key arguments (copies
  abstracted over constructor fields, i.e. copies indexed by field
  variables: a design change comparable to G5) and δ/β/ι through
  `lift_typing0` / `lift_sorting` / `on_def_*`, plus the `type_Case` let-in.
  Many units; it is the only route that moves the probe.

Recommendation: (B) then (A), as G6 (closed + Π-typed key arguments), and
re-scope the typing block into separate milestones: G6b open key arguments,
G6c δ/ι-unfolding of field types (whnf-based occurrence view). Pure (A)
alone is not worth doing first: its tests need (B) to be meaningful.

#### G6 progress (2026-11-09, after the user chose (B) then (A))

**B1 done: closed, block-free key arguments** (commit "setmodel G6 (B1)").

- Gate (`NestedMvpTarget.v`, section CopyChecks now has the environment `D`):
  `mvp_arg_okb D target md ui a p := mvp_direct_arg_okb .. || mvp_closed_arg_okb D ui a p`.
  The old direct-occurrence check is renamed `mvp_direct_arg_okb`
  (`mvp_direct_arg_ok`, `_spec`). The new case is
  `mvp_closed_arg_okb D ui a p := closedu 0 a && mvp_univ_free a && closedn 0 a &&
  closedn 0 p.type@[ui] && mvp_check (lookup_global D) mvp_mono_inst [] a p.type@[ui]`.
  `mvp_args_okb`, `mvp_container_okb` and `mvp_copy_okb` pass `Σ` (the
  environment before the source) as `D`. The verdict can only become `true`
  more often: the old check is one disjunct.
- `NestedMvpInfer.v`: `mvp_sort_free` / `mvp_univ_free` (every universe level in the
  term is `lzero`, empty instances: decidable) with `mvp_univ_free_wf :
  mvp_univ_free t -> wf_universes Σ t` (any `Σ`, via `global_ext_levels_InSet`). This
  replaces the need to get `wf_universes` of a key argument from source typing.
  Also `mvp_infer_mono` / `mvp_check_mono` (monotone in the lookup function).
- Typing (`NestedMvpCtorTyping.v`): `subslet_closed` (closed parameter types, any
  argument typing), `copy_arg_src` now returns `closedn 0 p.type@[ui]` and
  `Σs ;;; md.params |- rn a : p.type@[ui]`. The closed case uses
  `mvp_check_sound`, then `typing_fixed` (so `rn a = a`), then env and context
  weakening. `copy_subslet_src` goes through `subslet_closed`.
- Semantics (`ModelGenericBlockRealization.v`, ParsFit section):
  `mvp_target_arg_g` (direct or closed), `mvp_closed_arg_mem` (the interpretation of a
  closed checked argument lies in the parameter type, any `γ`, via
  `realized_sound_in` at `Γ = []` + `interp_subst_instance` +
  `closedu_subst_instance` + `interp_closed`), and `mvp_target_args_tsat`,
  `mvp_container_pars_fit`, `mvp_copy_pars_fit` generalized. `mvp_copy_pars_fit` takes
  `hD : lookup_global D c = Some d -> lookup_global Σ c = Some d`. The env_model
  copy of `mvp_copy_pars_fit` in `ModelNestedMvpParsFit.v` was unused and is gone.
  `mvp_arg_ok_compiled` is renamed `mvp_direct_arg_ok_compiled`.
- Source transfer (`ModelNestedSourceTransfer.v`, `container_field_transfer`): the
  closed case of the argument-interpretation equation is `γ`-independent through the
  `wfm` part of `realized_sound_in`. This part of the section now uses
  `ftg : fresh_global tg rest`, which `ModelNestedNewInd.v` gets from `mvp_target_name_fresh`.
- Test (`ModelNestedEnvTests.v`): `pair (A B : Type0) := mkp (a : A) (b : B)` and
  `Tree := leaf | node (p : pair nat Tree)` give `pair_container_env_ok`, `pair_copy_ok`,
  `pair_nested_ok` and `pair_tree_env_ok`, all `true`. All earlier verdicts are
  unchanged.
- Probe10 rerun: output identical to the pre-G6 run (as predicted: 0 typing-block
  fields lifted).

**B2 stopped for a decision.** Findings:
1. The G5 All-like rejection case `eqbox (A : Type0) : A -> Type0` with
   `node (n : nat) (e : eqbox Tree n)` (key argument `A := Tree`) **cannot** be
   accepted by the mutual-block translation. The copy's arity would be
   `Tree -> Type0`, but on_inductive types arities in the environment without the
   block, so a copy in the same block as `Tree` cannot mention `Tree` in its
   indices. This is a limit of the translation, not of the check. `eqbox_rejected`
   is therefore kept (`false`).
2. What B2 can lift: index types that mention only parameters whose key argument
   is closed (B1), e.g. `All (A := nat) P : list nat -> Type`. Then the copy's index
   context `subst_context (rev k.2) 0 (indices@ui)` (`mvp_copy_indices_context`) is
   closed and block-free. A plan for the check is to make it per key:
   `mvp_ctx_check (lookup_global D) mvp_mono_inst [] (subst_context (rev k.2) 0 bc.indices@ui)`
   plus `mvp_univ_free` on the index types and `decl_body = None`, OR-ed with the old check.
3. The cost is not only the check. G5's copy-side proofs assume that the copy's
   index context is `bc.indices@ui`:
   - `copy_indices_wf` returns that equation;
   - `copy_target_tele` and `copy_indices_facts` use it;
   - the leading-field instance check `mvp_copy_lead_okb` (`mvp_lead_instb`) is
     key-independent and checks index instances against `mvp_index_tele g cb` in
     the container, which would have to become per key (instances checked against
     the substituted telescope, i.e. `copy_lead_inst` rewritten);
   - on the semantic side, the indexed realization's index correspondence (`iidx_corr`)
     must also be rechecked.
   This is a rework of G5 stage 2 (roughly 2 units), and it is only useful together
   with (A), since `All (fun n => T n) l` needs both.

Options:
- (B2a) Do the per-key index check above for closed key arguments (rework of the
  G5 copy-index proofs), then (A).
- (B2b) Skip B2 and do (A) alone (pure-lambda keys over index-free containers such as
  `pbox (fun n => Tree)`). `All`-style tests stay rejected.
- (B2c) Stop G6 at B1 and move to G6b/G6c (the typing-block route).

**(A) layer 1 done: lambda key occurrences and semantic β** (commit
"setmodel G6 (A) layer 1"). No verdict changes: the gate `mvp_arg_okb` still
refuses lambda key arguments, so the accepted set is unchanged.
- `lam_occ_arg kn a` (a lambda with closed, block-free domain and a direct
  occurrence body) and `mvp_key_arg := nested_arg || lam_occ_arg` replace
  `nested_arg` in `mvp_iocc` and its split lemmas.
- `mvp_beta`, `mvp_beta_or`, `mvp_beta_okb`, `mvp_wf` (NestedMvpCompile.v);
  `mvp_wf_wfm`, `beta_arg_mem`, `interp_mvp_beta`
  (ModelGenericBlockRealization.v, Section Beta).
- `nested_ifield_certb` ik_fixed case accepts the recognised β-reduct of the
  specialised field (Π-bound redex argument only); proved in
  `nested_ifield_corr_of_cert`. Final theorems unchanged.

**(A) layers 2-3 done: lambda key arguments accepted end to end** (commits
"setmodel G6 (A) layer 2" and "layer 3", plus the test commit).
- Compiler: the `mk_fixed` case of `mvp_copy_field` is
  `mvp_view_of_term target u (mvp_beta_or target (specialised field))`.
- New gate `mvp_beta_key_okb Σ target md k cmd` (NestedMvpTarget.v, Section
  BetaChecks), the 7th conjunct of `mvp_container_okb`. Per field,
  `mvp_beta_fieldb` says: if the specialised field β-reduces to `t'`, then
  `mvp_beta_okb (mvp_wf 0) (fun _ _ => false) []` holds (redex argument is
  Π-bound with domain syntactically the lambda domain) and
  `mvp_beta_redb q t' sort` holds: `t'` is `Π ȳ:B̄. tInd target j u
  (params_at (q+|ȳ|))` with each `B` closed, universe-free, `mvp_check`ed,
  relevance and `sort_of_product` annotations consistent, and the body `j`
  index-free with `ind_sort` the innermost sort. `mvp_beta_fieldsb`
  counts β-fields as "seen" for the late-field check. If some field is a
  β-field, the container must be index-free (`mvp_cmd_index_freeb`).
  All checks are decidable booleans.
- `mvp_lam_arg_okb ui a p` (Section CopyChecks): `a = tLambda na sA (super b) A
  (tSort b) (tInd target j (mvp_instance md) (params_at np 1))` and
  `p.type@ui = tProd na' sA (super b) A (tSort b)` with the same relevance,
  `A` closed, universe-free and `mvp_check`ed at `tSort sA`, body `j`
  index-free of sort `b`. One binder only. `mvp_arg_okb := direct || closed
  || lam`; inversion `mvp_lam_arg_okb_inv` (sigT).
- Typing: `copy_fields_typed` takes a lead length `g ≤ mvp_lead C A`
  (instantiated by `mvp_blead`, which stops at the first β-field); β-fields
  are typed by `mvp_beta_red_typed` (type_Prod over closed domains via
  `mvp_closed_typed_target`, then `mvp_type_ind`). `copy_fields_lead`,
  `copy_ncc_typed`, `copy_ncc_indices`, `mvp_copy_hyps` updated.
  `copy_arg_src` lambda case: type_Lambda + `mvp_type_ind_src` + type_Conv
  with `PCUICAlphaCase.alpha_cumulSpec0_closed` (binder names differ).
- Noccur: `noccur_between_lift_gen`, `noccur_between_subst1_gen`,
  `mvp_beta_noccur` (NestedMvpTarget.v) for `mvp_copy_field_nondep`.
- Cert: `mvp_copy_ifield_certb` uses `mvp_beta_fieldb_some` and
  `mvp_beta_redb_spine`; `mvp_compile_icopies_certb` takes `mvp_copy_okb`.
  The unused non-indexed cert lemmas take a "no β" hypothesis.
- Semantics: `mvp_lam_target_arg`, `mvp_lam_arg_mem` (lam_in_pi) and the
  third disjunct of `mvp_target_arg_g` / `mvp_copy_pars_fit`
  (ModelGenericBlockRealization.v); lambda case of the transfer in
  ModelNestedSourceTransfer.v (lam_ext + interp_closed).
- Tests (ModelNestedEnvTests.v): `pfbox_container_env_ok`, `pfbox_copy_ok`,
  `pfbox_nested_ok`, `pfbox_env_ok`; `pbox_*` (P applied to an earlier field)
  and `eqbox_*` stay rejected; every earlier verdict kept.
- Probe10 rerun: verdicts unchanged (the typing block's rejected fields are
  applications such as `lift_typing ...`, not lambda keys).

### G6b: open key arguments (design pass 2026-11-09; option S1 chosen; DONE 2026-11-10, see "RESUME HERE (G6b DONE" below)

Scope. An _open_ key argument is a key (parameter) argument of a container
occurrence that mentions an earlier constructor field, e.g. `Γ` in
`ctx_inst (λ Γ _ _. typing Σ Γ) Γ args (rev ..)`
(`common/theories/EnvironmentTyping.v:1036`: `ctx_inst (Γ : context) : list
term -> context -> Type`, with `ctx_inst_ass : typing Γ i t -> ctx_inst Γ inst
(subst_telescope [i] 0 Δ) -> ctx_inst Γ (i :: inst) (vass na s t :: Δ)`).
Today such a field is not an occurrence at all: `mvp_iocc` requires every key
argument to satisfy `mvp_key_arg` = `nested_arg` (`direct_occ`, or block-free
and `closedn 0`) or `lam_occ_arg`; so `mvp_field_okb` is false and the block
is rejected (that is the probe's verdict for Ind/Construct/Proj, Case, Prim,
Cumul). Independently, `mvp_occ_depsb` (NestedMvpTarget.v) requires the key
arguments of an occurrence to be `noccur_between 0 q`, and the compiler lowers
them with `mvp_lower q` (`subst (repeat (tRel 0) q)`), which is only meaningful
for field-free arguments. No code was changed in this pass.

**Probe fields that need open key arguments** (from the G6 table above,
assuming G6c, i.e. δ/ι-unfolding of `lift_typing0` / `lift_sorting` /
`on_def_*` in field types):

| constructor(s) | field | captured fields | what else is needed besides G6b (and G6c) |
|---|---|---|---|
| Ind, Construct, Proj | `ctx_inst (λ Γ _ _. typing Σ.. Γ _ _) Γ args (rev ..)` | `Γ : context` | multi-binder lambda key (`lam3`); the container field `P Γ i t` applies the lambda key to a *container parameter* (`Γ`, i.e. a capture) and to earlier *fields* (`i`, `t`): the deferred (A) extensions "redex arguments bound by earlier fields" (`pbox`) and multi-binder; index types `context`, `list term` fail `mvp_ctx_check` (constant / cumulativity, Probe13); the recursive-field index `subst_telescope [i] 0 Δ` (applied constant) must pass `mvp_lead_instb` (unverified) |
| Case | `case_side_conditions ..`, `case_branch_typing ..` (12 parameters, no indices) | 10 fields (`Σ`-like, `Γ`, `p`, `c`, `mdecl`, `idecl`, `indices`, `ps`, ...) | `lam2` whose body is another container occurrence (`All_local_env`, nested twice: an inner-container chain, G7-like), `lam4` multi-binder, and the `type_Case` let-in (`mvp_deps_okb`) |
| Prim | `primitive_typing_hyps cf (λ Σ Γ _ _. typing ..) Σ Γ p` | 3 fields | `lam4` multi-binder; index type `prim_val term` (applied constant) fails `mvp_ctx_check` |
| Cumul | `cumulSpec0 ..` | 3 fields | nonuniform container parameters: excluded by G5 decision (a) |

So open key arguments are *necessary* for 4 of the 7 probe rows (10 of the
22 failing fields) but *sufficient* for none, even with G6c: every one of
them also needs multi-binder lambda keys applied to captures/fields, and
index-type checks past `mvp_ctx_check`. G6b alone lifts 0 probe fields. The
per-occurrence-specialization alternative is not an option: a captured field
ranges over infinitely many values, so the copy must be abstracted over it.

**Syntactic design (captures as copy indices; route-independent).** This
is the PLDI §3.1 translation; the declaration side already supports it:
`NestedMutualDeclarations.v` has `nbv_captures`, `nested_body_indices view :=
nested_binders_context (captures ++ indices)`, and `nested_declaration_body`
builds the arity from both; the constructor view just needs leading
`ncv_argument`s for the captures (as `nested_parameters_prepend` does for
parameters) and results `params_at ++ capture rels ++ cindices`. `mvp_copy_body`
sets `nbv_captures := []` today. The MVP compiler would change as follows.
1. Key abstraction. `mvp_key` gets a capture telescope `list nested_binder`
   (outermost first). `mvp_occurrence g q t` collects the free field
   variables of the key prefix (`tRel i`, `i < q`) in order of first use,
   replaces them by `tRel 0..m-1` (after lowering the rest), and records the
   (renamed, lowered) field types as the telescope. Two occurrences differing
   only in which fields they capture share a copy (dedup on the abstracted
   key). Lambda key arguments may capture in their body too (`All (λ x.
   typing Σ Γ x T) l`).
2. Copies. Each copy constructor starts with `m` leading fixed fields (the
   captures, instantiated `subst_instance`-free since their types are
   source-side), then the container fields under `subst (rev k.2) q` as
   today, where the key arguments' `tRel 0..m-1` now point at the leading
   capture fields (the substitution is performed in a context whose first `m`
   entries are the captures). Recursive container fields `C P Γ ..` (uniform
   parameters pass through unchanged) become `copy params (captures) idx'`
   with the same capture variables. Copy result: `params_at ++ map tRel
   captures ++ mvp_copy_cindices`. Copy body: `nbv_captures := telescope`.
3. Originals. An open occurrence at field `q` compiles to `nfv_container copy
   params_at ([captured fields as tRel] ++ mvp_occ_indices t)`: the captures
   are extra index arguments. `mvp_orig_lead_okb` already types index
   arguments in the leading fixed prefix by `mvp_inst_check`, so a captured
   fixed field passes as soon as its type matches the capture binder.
4. Decidable restrictions (new gate conjuncts): a captured variable is an
   earlier *fixed* field (not a recursive field or an occurrence: `mvp_occ_depsb`
   keeps forbidding those) whose type is block-free, universe-free
   (`mvp_univ_free`) and closed up to the parameters and the earlier captures
   of the same key (telescopic); the capture telescope passes `mvp_ctx_check`
   in `md.params` (as `mvp_copy_indices_okb` does for index types); the copy's
   `mvp_copy_lead_okb` lead naturally includes the captures (they are C-free
   leading fields). Typing: the captures are leading fixed fields with closed
   types (G3 phase 1 shape), `copy_arg_src` types the key arguments in
   `md.params ,,, captures` (`type_Rel` for a bare capture), and the copy result
   indices `tRel` captures pass `mvp_lead_instb` trivially.
Estimated 2-3 units for compiler + checks + typing (steps 1-4), gated off
until the semantics exists, as (A) layer 1 was.

**Semantic obstruction (the decision).** The whole of route (B) rests on
_value identity_: `nested_step g kn tg mt` interprets the source `mkInd kn i`
as the compiled `mkInd tg i` (the same set), and ST's
`container_field_transfer` proves `interp gs w γ t ≡ interp gt w γ (compiled
field)`: the container at the key arguments and the copy at the parameters
are *equal sets*. This works because a copy constructor has exactly the
container constructor's fields, and values are `⟨tag k; enc values⟩` over all
`cstr_args` (`iblock_operator`, ModelNestedIndexedRealization.v:194-205).
With a capture, the copy constructor has one more field per capture (Rocq
requires every variable of the result type to be bound by a field or a block
parameter, and a mutual block's parameters are shared, so a per-copy
parameter is impossible). Hence
`copy(c, Is) = { ⟨k; enc (c :: vals)⟩ }` while `container(As c, Is) = { ⟨k; enc
vals⟩ }`: never equal, whatever the checks. This is exactly the obstruction
recorded for nonuniform container parameters (G5 decision (b)), now
unavoidable: no decidable restriction on the source makes it go away, and no
compiled shape avoids the extra field. Options:
- (S1) **Value translation.** Keep the compiled block and its plain model; the
  source `mkInd kn i` becomes the image of the compiled family under a
  recursive map `τ` that strips capture fields inside copy values (defined by
  lfp-stage recursion). ST transfer and every `rm_*` field of
  `realized_env_model` for the source (`rm_ind`, `rm_rec`/`rm_recarg`/
  `rm_branch`, `rm_cidx`, smallness) go through `τ`. This is G5 (b). Estimate
  5-8 units; it also unlocks nonuniform container parameters (`cumulSpec0`).
- (S2) **Virtual captured copies.** Interpret the source block directly as a
  mutual lfp over the source bodies plus _virtual_ copies whose capture values
  are lfp indices but not fields; `NestedCapturedParameters.v`
  (`captured_operator`, `captured_lfp_slice`, `captured_lfp_reindex`,
  `captured_source_mutual`, `captured_container_mutual`) and
  `ModelNestedCapture.v` (the same under `interp`/`subst`) already give the
  slicing lemmas, and `iblock_fixed_point` characterizes the container's own
  sets. Value identity then holds (a virtual copy's values are the container's).
  But the model of the source then no longer comes from the compiled
  environment's plain model: all `rm_*` fields must be built by hand for a
  non-syntactic block (`ModelGenericBlocks`/`ModelRelBlock` are syntax-driven
  over an `md`), i.e. a second block model. Unlike the closed M6 direct route it
  needs no monotonicity of the container in its parameter (copies are unfolded
  as operators), but it is the larger construction: 8+ units.
- (S3) **Do not do G6b.** Then the typing block is unreachable through route
  (B) (4 of 7 probe rows need captures), and G6c/G7 alone cannot move the
  probe. Remaining honest targets would be the G6 (A) extensions, B2 and G8.

Recommendation: (S1), as the G5 (b) item the typing block needs anyway (for
`cumulSpec0` too), done before the syntactic steps 1-4 so that the gate can
be switched on in one go; or (S3) if 5-8 units are not available. Note the
syntactic design above is identical under (S1) and (S2).

**Decision (2026-11-09): (S1) value translation.** Detailed design, fixed
before coding (session 2 of G6b):

*S1.0 Two-mode semantics.* `mvp_has_capturesb md` (some key of `mvp_keys`
has a non-empty capture telescope) selects the mode. Capture-free blocks keep
`nested_step` exactly as today (source `mkInd kn i` *is* the compiled
`mkInd tg i`), so every existing theorem, verdict and proof is untouched: the
capture-free case is literally the current proofs, not a corollary of the new
ones. Capturing blocks go through `nested_tau_step` below. The first version
of the capturing mode may carry extra decidable restrictions (listed in S1.5)
that reject nothing accepted today, since nothing with captures is accepted
today; they are to be lifted afterwards.

*S1.1 The translation `R` (τ as a relation).* Let `gt := block_step g0 tg mt`
be the compiled block's plain model and `caps j` the number of leading
capture fields of compiled body `j` (`0` for originals and capture-free
copies, `#|telescope|` for a capturing copy; computed from `mvp_keys`). `τ`
is not a meta-level function (a value's shape does not say which body it
belongs to) but an impredicative least relation in the style of
`block_lfp`:

    tau_rel j args x y := forall Q, tau_closed Q -> Q j args x y
    tau_closed Q := forall j idecl k cdecl args vals vals',
      nth_error mt.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
      #|vals| = context_assumptions cdecl.(cstr_args) ->
      tau_fields Q (penv gt w mt (firstn npars args)) (ctel cdecl) vals vals' ->
      Q j args ⟨tag k; enc vals⟩ ⟨tag k; enc (skipn (caps j) vals')⟩

`tau_fields Q E Γ vals vals'` is defined by recursion on the ctor telescope
(`ctel` order, environment extended by `scons` with the *compiled* field
value, as `tenv`), classifying each field with `classify_ifield`
(ModelNestedIndexedRealization.v), i.e. exactly as `iblock_field` does:
`ik_fixed`: `vals'_q ≡ vals_q`; `ik_rec` to compiled body `j'` at index
terms `idx`: `Q j' (As ++ interp gt w E idx) vals_q vals'_q`; `ik_pi X b idx`:
`vals_q ∈ setPi (interp X) (fun d => bbnd j')`, `vals'_q` a graph on
`interp gt w E X` and `∀ d ∈ interp X, Q j' (As ++ interp (scons d E) idx)
(setAppArr .. vals_q d) (setAppArr .. vals'_q d)`. Capture fields of a copy
are `ik_fixed` (block-free types), so `vals'` carries them unchanged and
`skipn (caps j)` drops them from the result only. Inversion (`tau_rel x y ->`
one unfolding) holds because the step is positive in `Q` (same argument as
`block_lfp`). Definition domain: pairs with `x ∈ g_ind gt (tg,j) [] v args`.

*S1.2 Source sets.* `tau_img j args := ZFreplacement (g_ind gt (tg,j) [] v
args) (tau_rel j args)` (SetTheory.v:66; `ZFinreplacement` needs the relation
functional on the domain, which is theorem T1 below; replacement is what
makes `tau_img` land in the same universe as the compiled fibre). Then

    nested_tau_step g0 kn tg mt nb : g_ind (kn,j) := tau_img j (j < nb), else ∅;
      g_ctor / g_branch as nested_step (compiled original constructors have
      the source constructor's field count; `ctor_sem` depends only on
      npars/sort and `branch_sem` only on the assumption-only telescope, as
      `ni_ctor_new`/`ni_branch_new` already use).

The statement "source `mkInd kn i` denotes the image of the compiled family
under τ" is `g_ind gs (kn,i) u v a ≡ tau_img i a` by definition; the content
is in the `rm_*` fields. Copies have a `tau_img` too (needed for the
container identity) but are not exported by `gs`.

*S1.3 Theorems of the semantic layer* (all by `rm_rec gt` on the compiled
block, with `P' j a x := TrueS` where irrelevant, or by one unfolding):
- T1 `tau_total_functional`: `∀ x ∈ fibre_gt j a, ∃ y, tau_rel x y` and
  `tau_rel x y -> tau_rel x y' -> y ≡ y'`. (Π fields: the image graph is
  `ZFreplacement dom (fun d y => tau_rel .. (app x d) y)`, which needs
  functionality at each `d` — the induction hypothesis.)
- T2 `tau_injective`: `x, x' ∈ fibre_gt j a -> tau_rel x y -> tau_rel x' y ->
  x ≡ x'`. The fibre fixes the capture values (the copy result passes `tRel c`
  as an index, so `ctor_fits` gives `vals_c ≡ I_c` on both sides); fixed
  fields are equal through `y`; recursive and Π fields by the IH (pointwise,
  then graph extensionality); earlier-field environments agree by an inner
  induction on the field position.
- T3 `tau_img_univ`: `fibre_gt j a ∈ 𝕍 n -> tau_img j a ∈ 𝕍 n` (replacement
  closure of `𝕍`, as `repl_in_univ`, plus `tau_rel x y -> x ∈ 𝕍 n -> y ∈ 𝕍 n`
  by `tau_rel` induction: pairs, `enc`, graphs over domains in `𝕍 n`).
- T4 `tau_forward` (one `rm_rec gt` induction, `P' j a x := ∀ y, tau_rel j a x
  y -> S j a y`): for an original `j`, `S := y ∈ ind_sem gs md idecl_j u v a`
  (its fields fit the *source* telescope in `gs`); for a copy `j = nb + base +
  b` of key `k` at `a = A ++ cs ++ I`, `S := y ∈ g_ind g0 (C,b) ui (τkey(A,cs)
  ++ I)` where `τkey` interprets the key arguments in `gs` at parameters `A`
  and captures `cs` (direct `Tree` ↦ `tau_img`, `λ` ↦ `lam` over `tau_img`,
  closed/block-free ↦ unchanged). The field correspondence is today's
  `nested_icopy_certb` certificate read relationally: a compiled `ik_rec`/
  `ik_pi` copy field whose container counterpart is `P ..` (a key-parameter
  mention, β-reduced to a block reference by `mvp_beta`) lands in `setAppArr
  (lam ..) .. ≡ tau_img ..` precisely because `y_q` is `tau_rel`-related to
  `x_q`; capture fields are dropped and reappear as the key values. Parameter
  fit of `τkey` is `GR.mvp_copy_pars_fit` with `tau_img_univ` in place of the
  fibre's smallness.
- T5 `tau_backward`: `ind_sem gs md idecl_j u v a ⊆ tau_img j a` for
  originals (by unfolding: recursive fields have preimages by definition of
  `tau_img`, container fields by T5c, Π fields by T2 + replacement) and T5c:
  `g_ind g0 (C,b) ui (τkey(A,cs) ++ I) ⊆ tau_img (copy) (A ++ cs ++ I)` by
  `rm_rec g0` at the container `C` (its `P`-mentioning fields have values in
  `tau_img`, hence preimages; its recursive fields by the IH).
- T6 `tau_id`: if `caps j = 0` for every `j` then `tau_rel j a x y ↔ x ≡ y` on
  the fibre, so `tau_img = fibre` (documentation of the mode split; not used
  by the proofs since the capture-free mode keeps `nested_step`).
Then the `rm_*` fields of `gs` for `kn`: `rm_ind` = T4+T5 (+`pars_fit` and
`projs_ok` as in `ni_ind_new`, `no_projsb`); `rm_sub` = T4; `rm_rec`: from
`y ∈ tau_img` take `x`, induct on `x` with `P' j a x := ∀ y, tau_rel x y ->
Box (P j a y)`; the step applies the source `rec_step` with `ctor_fits gs`
from T4 and `rec_ih gs` from the compiled `rec_ih` through `tau_rel` on the
recursive fields (index arguments agree since no field type, key or index
mentions an earlier non-fixed field, see S1.5); `rm_small`: the source field
types interpreted in `gs` are `tau_img` sets (container fields: T4/T5
identity) in the compiled fibre's universe (T3) — today's
`tsmall_fields_transfer` with `≡` replaced by "same universe"; `rm_branch`,
`rm_ctor`, `rm_cidx`, `rm_idxcl`, `rm_recarg`, `rm_closed`, `rm_udecl`,
`rm_single_*`, `rm_irr`, `rm_proj_rec`, `rm_field_prop`, `rm_uniq`,
`rm_prim_free`, `rm_empty`, `rm_noctors` as in ModelNestedNewInd.v (they do
not look at the sets, or only through `ind_sem`).

*S1.4 Where the syntax changes (restating the handoff steps 1-4).*
- `mvp_key` keeps its type `kername * Instance.t * list term`; the key
  arguments are *abstracted* (`mvp_abstract`: the `j`-th captured field
  variable becomes `tRel (npars + j)`, parameters are lowered as today), so
  the abstracted key lives in `captures ,,, params` with the captures
  *outermost* — a captured key can never collide with a closed one under
  `mvp_dedup` (with captures innermost, capture `0` and parameter `0` would
  both be `tRel 0`). At the copy's use sites (`mvp_copy_field_m`,
  `mvp_copy_cindices`, `mvp_copy_index_binder`) the key is renamed to the
  copy's context `params ,,, captures` by `mvp_key_at m` (identity when
  `m = 0`, so capture-free copies are syntactically today's after rewriting
  `mvp_key_caps k = []`). The capture telescope is a function of the key:
  `mvp_key_caps md k` := the renamed, lowered types of the captured fields of
  the *first* occurrence of `k` (`mvp_first_occ`), with a new decidable check
  `mvp_caps_consistentb` that every occurrence of `k` yields the same
  telescope (syntactic equality). Dedup (`mvp_dedup`) is unchanged, on the
  abstracted key. This keeps the ~300 `k.1.1/k.1.2/k.2` uses intact.
- v1 (this milestone): a capture is a *bare* key argument `tRel i` (`i <
  q`) — `rel_occ_arg` added to `mvp_key_arg` (NestedMvpIContainer.v); open
  arguments inside lambdas or applications are a later extension (needs a
  free-variable collector). `mvp_occ_captures q t` lists the captured fields
  in order of first use; `mvp_original_field` passes them (outermost first,
  `map tRel (rev cs)`) as leading index arguments of the copy; and
  `mvp_occ_depsb` (NestedMvpTarget.v:650) lets key arguments mention earlier
  *fixed* fields (`nf` still forbids non-fixed ones).
- Copies: `mvp_copy_constructor` prepends the telescope as `ncv_argument`
  fixed fields, substitutes the key under `m` extra binders, result
  `params_at ++ map tRel (captures) ++ mvp_copy_cindices`; `mvp_copy_body`
  sets `nbv_captures := telescope` (NestedMutualDeclarations.v:121 already
  makes `nested_body_indices = captures ++ indices`).

*S1.5 Decidable restrictions* (new conjuncts of `mvp_container_okb`/the
gate; all documented in README when landed):
- a captured variable is an earlier fixed field (not a recursive field or an
  occurrence); its type is block-free (`no_ind_occ kn`), `mvp_univ_free`, and
  closed up to the parameters and the earlier captures of the same key
  (telescopic); the telescope passes `mvp_ctx_check` in `md.params`
  (as `mvp_copy_indices_okb`); `mvp_caps_consistentb` holds;
- the τ dependency discipline: no field type, key argument or index of an
  original mentions an earlier non-fixed field — this is already
  `mvp_depsb`/`mvp_occ_depsb` (fixed fields may only mention fixed fields;
  non-fixed fields mention no non-fixed field); for the copies the same
  discipline is checked on the compiled block (`mvp_tau_depfreeb mt`: no
  field type or `cstr_index` mentions an earlier `ik_rec`/`ik_pi` field) if
  `mvp_icontainer` does not already imply it;
- first-version fallbacks, only if T2/T5 resist: forbid `ik_pi` fields in
  capturing blocks (removes the graph construction), forbid let-ins (already
  `is_assumption`).
`τ` is well defined (T1) and injective on fibres (T2) without further
restrictions; the handoff's STOP condition (a restriction rejecting something
accepted today) does not arise because of the mode split S1.0.

**G6b progress.** Session 2 (2026-11-09): rebased onto
origin/fully-annotated-syntax ce26e6343, rebuilt, S1 design above. Layers:

(a) syntax/compiler — DONE (v1: bare-variable captures only).
`NestedMvpIContainer.v`: `mvp_key_arg kn a := nested_arg || lam_occ_arg ||
rel_occ_arg` (`rel_occ_arg` = `tRel _`). `NestedMvpCompile.v` (G6b capture
section before `mvp_occurrence`): `mvp_rel_var q a`, `mvp_dedup_nat`,
`mvp_occ_captures Σ q t` (bare field vars `tRel i`, `i<q`, of the key prefix,
order of first use), `mvp_cap_index cs i`, `mvp_abstract cs q t := subst (map
(fun i => if In i cs then tRel (cap_index cs i) else tRel 0) (seq 0 q)) 0 (lift
#|cs| q t)` (captures innermost, parameters lifted over them, so the
abstracted key already lives in the copy context `params ,,, captures` and
every `subst (List.rev k.2)` use site is unchanged), `mvp_cap_args m d`,
`mvp_cap_binders kn target Tc q cs` (telescope: renamed lowered field types,
`lift0 p`), `mvp_occurrence` keys = `map (rn ∘ mvp_abstract caps q)` of the
key prefix; `mvp_fields_caps`/`mvp_ctor_caps`/`mvp_first_some`/`mvp_key_caps Σ
kn target md k` (telescope of the first occurrence of `k`, default `[]`);
`mvp_original_field` passes `map tRel (List.rev caps) ++ mvp_occ_indices t`;
`mvp_copy_field_m C cmd k m q tc` (refs at `params_at (m+d)`, `mvp_cap_args m
d ++ idx'`), `mvp_copy_field := mvp_copy_field_m .. #|mvp_key_caps k|`;
`mvp_copy_constructor := nested_parameters_prepend (mvp_key_caps k) (mvp_fields
.. (fun q => params_at (m+q) ++ mvp_cap_args m q ++ copy_cindices))`;
`mvp_copy_body.(nbv_captures) := mvp_key_caps k`. Bridging lemmas:
`mvp_abstract_nil`, `mvp_abstract_rel`, `mvp_abstract_closed`,
`mvp_occ_captures_nil` (key args `noccur_between 0 q` ⇒ no captures),
`mvp_occ_captures_rel/_in/_mem/_complete`, `mvp_occurrence_rel_free` (key has
no `tRel` ⇒ no captures), `mvp_occurrence_capfree` (no captures ⇒ the key is
the old lowered key), `mvp_key_caps_nil`, `mvp_cap_args_noccur`,
`mvp_cap_binders_length`.

(b) checks — DONE. `mvp_caps_okb Σ kn target md` (every occurrence's capture
telescope equals `mvp_key_caps` of its key; spec `mvp_caps_okb_spec`), folded
into `mvp_copies_validb` (so no new hypothesis is threaded);
`mvp_original_field_valid` takes the telescope-length fact. `mvp_occ_depsb`
key-arg clause relaxed to `noccur_between 0 q a || mvp_cap_depb nf q a`
(`tRel i`, `i<q`, `i ∉ nf`: captured fields are fixed); spec
`mvp_depsb_occurrence` now yields `mvp_key_dep_okb`, with
`mvp_depsb_occurrence_capfree` recovering the old statement when there are no
captures. Gate (v1): `mvp_arg_okb` is unchanged, so an abstracted capture
(`tRel j`) is rejected — `mvp_arg_okb_rel`, `mvp_args_okb_rel_free`,
`mvp_copy_okb_key_caps_nil`, `mvp_copy_okb_capfree` (NestedMvpTarget.v);
downstream proofs (CtorTyping `copy_caps_nil`/`copy_field_m0`/
`copy_occ_capfree`, BodyCheck, Corr sections with `hcaps`, ST
`source_field_facts`) reduce to the capture-free case through them.
`mvp_cap_arg_okb` (typing a `tRel j` key arg against the telescope) is left
for layer (c), where it lifts the gate.

(c) typing — STARTED. Checks (NestedMvpTarget.v, Section CopyChecks, not
yet in the gate): `mvp_cap_binder_okb nb` (nb_type closedu/univ-free/closed,
`mvp_check [] nb_type (tSort nb_sort)`), `mvp_cap_telescope_okb caps`,
`mvp_cap_arg_okb caps ui a p` (a = `tRel j`, `nth_error (List.rev caps) j =
Some nb` — `tRel j` is the j-th innermost capture since `mvp_cap_binders`
lists the telescope outermost first over `List.rev cs` — `nb_type ==
p.decl_type@[ui]` and that type closed), with `mvp_cap_arg_okb_inv`,
`mvp_cap_telescope_okb_nth`. v1 restriction (documented, rejects nothing
accepted today): a captured field's type must be closed (`n : nat`), so
capture types mentioning parameters or earlier captures wait for a later
version.
Plan for the typing proof (NestedMvpCtorTyping.v, Section Copy, ~1000
lines): let `Γc := nested_binders_context (mvp_key_caps D kn target md k)`;
`wf_local Σs (md.params ,,, Γc)` from `mvp_cap_telescope_okb` (closed types,
`mvp_check_sound` + weakening as in the closed-argument case of
`copy_arg_src`); generalize `copy_arg_src` to `Σs ;;; md.params ,,, Γc |- rn a
: p.decl_type@[ui]` (direct/closed/lam cases weakened by `weakening_typing`,
capture case by `type_Rel` with `lift0 (S j) nb_type = nb_type` since
closed), `copy_subslet_src` to `subslet Σs (md.params ,,, Γc) (map rn (rev
k.2)) cmd.params@[ui]` (note `rn (tRel j) = tRel j`), `copy_lead_term` to
conclude in `md.params ,,, Γc ,,, subst_context (rev k.2) 0 Ξ` — exactly the
copy context after its leading capture fields; `copy_fields_typed` /
`copy_ncc_typed` / `copy_ncc_indices` then run on
`nested_parameters_prepend caps (mvp_fields ..)` with lead `m + q` (the
prepended `nfv_constant nb_type` fields are typed as closed fixed fields,
G3 phase-1 shape), results `params_at (m+q) ++ mvp_cap_args m q ++
cindices` instantiating `mvp_lead_instb`. Replace `copy_caps_nil` /
`copy_field_m0` by the general statements once `mvp_arg_okb` gets the
capture disjunct; `mvp_args_okb k cmd` then becomes `forallb2 (fun a p =>
mvp_arg_okb ui a p || mvp_cap_arg_okb caps ui a p) k.2 (rev params) &&
mvp_cap_telescope_okb caps` with `caps := mvp_key_caps k` (users of the
3-way `mvp_arg_okb` destruct: Target spec lemmas, CtorTyping `copy_arg_src`,
GR `mvp_copy_pars_fit`, ST `container_field_transfer`). Opening the gate
also needs layer (d) (GR/ST/NewInd go through the capture-free case via
`mvp_copy_okb_key_caps_nil`), so (c) and (d) land together.

(d) semantics (`ModelNestedTau.v`: `tau_rel`, `tau_img`, T1-T6,
`nested_tau_step`; `ModelNestedTauNewInd.v`: `rm_*`) — pending; (e) tests;
(f) probe.

**(d) refined proof plan (session 2 research, nothing coded yet).** The
template is `ModelNestedIndexedRealization.v` Section ITransport
(`ifield_corr`/`ifields_corr`/`ictors_corr`/`iblocks_corr`,
`ifields_transport_fwd/bwd`, `iblock_transport_fwd/bwd`,
`iblock_realization`), which relates container body `b` at `(As, Is)` and
copy body `j` at `(Bs, Is)` with the SAME value `x`, by `nested_lfp`
induction on `iblock_operator` in both directions (`iblock_fixed_point`,
`iblock_least` from `rm_rec`). The τ version is the same skeleton with a
value relation.
1. `tau_rel` over the whole compiled block `(tg, mt)` with `sel := all
   bodies` (the target is a plain block) and `caps j := #|captures of body
   j|` (0 for originals): least relation `Q j Is y x` closed under
   `y ≡ ⟨tag k; enc vals⟩`, `x ≡ ⟨tag k; enc (skipn (caps j) vals')⟩`,
   fields by `classify_ifield`: `ik_fixed` → `vals'_q ≡ vals_q`; `ik_rec b
   idx` → `Q b (idx values) vals_q vals'_q`; `ik_pi X b idx` → `vals'_q ∈ D ⇒
   𝕍 m` (same `D`, `m` as `vals_q`) and `∀ d ∈ D, Q b (idx d) (app vals_q d)
   (app vals'_q d)`. Environments of later fields use the compiled values
   `vals` (not `vals'`).
2. Order of the basic theorems: (i) inversion of the impredicative lfp
   (monotone operator, as `nested_lfp_closed`); (ii) functionality
   (induction on `tau_rel` + inversion, `pair_inj`, `tag_inj`, `enc_inj`
   (ModelSets.v 72/434/473), extensionality in `D ⇒ 𝕍 m` for Π fields);
   (iii) injectivity on each fibre (same shape, other direction);
   (iv) totality together with "τ does not raise rank"
   (`P y := ∃ x, tau_rel y x ∧ ∀ n, y ∈ 𝕍 n → x ∈ 𝕍 n`), by `iblock_least`
   on the compiled block; Π fields use (ii) and `ZFdescr`
   (SetTheory.v:84, `ι`) to build `lam D (fun d => ι (tau_rel (app a d)))`,
   rank by `repl_in_univ`/`enc_in_univ`/`tag_in_univ`.
3. `S_i Bs Is := τ-image of g_ind gt (tg,i) (Bs ++ Is)` (ZFreplacement, or
   `repl` with `ι`), the source family of original `i`.
4. τ-realization of a copy (replaces `nested_compiled_iblock_realization`
   in ST `container_field_transfer`): for copy body `j` of key `k`,
   container body `b`, capture values `cs`:
   fwd `y ∈ copy_j (Bs, cs ++ Is) → tau_rel y x → x ∈ g_ind g0 (C,b)
   (As(cs) ++ Is)`; bwd `x ∈ container → ∃ y ∈ copy, tau_rel y x`, where
   `As(cs)` interprets the key arguments in the SOURCE genv (direct
   arguments are `S_i`, lambda arguments `λ d. S_i`, captures `cs`).
   Induction as in `iblock_transport_fwd/bwd` with `sel` = the copies of
   `k`; the field correspondence is the relational reading of
   `nested_icopy_certb`: copy-ref ↔ container-rec (IH, captures passed
   unchanged as leading indices `mvp_cap_args`), Π likewise, block-free
   fixed fields equal, and a container field whose type is a direct key
   argument (parameter variable or β-reduct) ↔ a target field of type
   `tInd tg i params` with `x_f = τ y_f` (definition of `S_i`). bwd Π
   fields choose `y_d` by `ι` thanks to injectivity. The first `caps j`
   copy fields are fixed and equal to the leading index values (from the
   copy constructor result `mvp_cap_args m q ++ ...`).
5. Required dependency discipline (new decidable check for CAPTURING blocks
   only, hence rejecting nothing accepted today): in a copy constructor, no
   later field type / index argument may mention an earlier non-fixed field
   (an `ik_rec`/`ik_pi` field of the compiled block), because the copy
   environment holds `y_f` where the container environment holds `τ y_f`.
   Originals already have this by `mvp_depsb`/`mvp_occ_depsb`.
6. `ModelNestedTauNewInd.v`: `gs := nested_tau_step` (g_ind kn i := `S_i`;
   `g_ctor`/`g_branch` unchanged since `ctor_sem`/`branch_sem` only use
   `md`), then every `rm_*` of the new inductive: `rm_ind` (= fixed point
   equation `S_i ≡ ind_sem gs md` from 4 fieldwise), `rm_sub`, `rm_rec`
   (target `rm_rec` with `P' j a y := ∀ x, tau_rel y x → P j a x`),
   `rm_small` (rank preservation 2.iv), `rm_cidx`, `rm_branch`, `rm_ctor`,
   `rm_recarg`; the capture-free blocks keep `nested_step` and the current
   `ModelNestedNewInd.v` untouched (two modes selected by a decidable
   `mvp_has_capturesb`).
No obstruction to τ being well defined or injective was found in this
analysis; the stop condition of the task (τ ill-defined / a restriction
rejecting accepted inputs) has not been triggered. Estimated size: Tau core
(1-2) ~600 lines, τ-realization (4) ~600 lines, NewInd analogue (6) ~1000
lines.

**(d) steps 1-2 DONE: `theories/ModelNestedTau.v`** (402 lines, functor
`ModelNestedTau` including `ModelNestedNewInd`, submodule `Tau`; in both
project files; not yet included by `ModelNestedEnv`, so it is outside the
active chain: compile it with `rcchain.sh ModelNestedTau` or pass
`theories/ModelNestedTau.vo` as an extra root to `fastchain.sh`). Generic
over a block `md` at `kn` with selection `sel` and `caps : nat -> nat`
(number of leading capture fields of each body), at parameters `As`:
- `tau_point := nat * (list ZFSet * (ZFSet * ZFSet))` (body, index values,
  compiled value, translated value); `tau_field` by `classify_ifield`
  (`ik_fixed`: `a ∈ interp E t ∧ a' ≡ a`; `ik_rec b idx`: `P (b, (idx
  values, (a, a')))`; `ik_pi`: both in `D ⇒ 𝕍 m` and pointwise related);
  `tau_fields` (later fields read in the environment of the COMPILED
  values); `tau_operator` (`x ≡ ⟨tag k; enc values⟩`, `y ≡ ⟨tag k; enc
  (skipn (caps b) values')⟩`, `cindices values ≡ I`); `tau_rel :=
  nested_lfp tau_operator`; `tau_img b Is := ZFreplacement (iblock_original
  g kn b u v As Is) (fun x y => tau_rel (b,(Is,(x,y))))`.
- `tau_domain : tau_rel p -> nested_lfp (iblock_operator ..) (b,(I,x))`.
- `tau_functional` (T1, unconditional, Π included via `setArr_funext`).
- `tau_injective` (T2) under `tau_capdet` (SProp hypothesis: equal
  `cindices` of two value lists of a constructor give equal `firstn (caps
  b)`; to be discharged from the copy result `mvp_cap_args m q ++ ..`, and
  trivially for bodies with `caps b = 0`). Π included. No dependency
  discipline is needed here: the compiled values are shown equal field by
  field, so the environments agree.
- `tau_total` (T1) under the decidable `tau_nopib kn md sel` (no `ik_pi`
  field in the block). **New v1 restriction, for capturing blocks only
  (rejects nothing accepted today): no function field into the block.**
  Lifting it needs the choice of `τ (a d)` by `ι` plus rank preservation
  (`y ∈ 𝕍 n` from `x ∈ 𝕍 n`, which needs the inverse of
  `setMkPair_sorting`/`enc_in_univ`); the relation, T1-functional and T2
  already cover Π fields.
- `tau_refl`, `tau_identity`, `tau_img_identity` (T6): with `caps ≡ 0` τ is
  the identity and `tau_img b Is ≡ iblock_original g kn b u v As Is`.
- `tau_img_spec` (membership in the image, from `ZFinreplacement` +
  totality + functionality; needs `realized_env_model`, `iblock_shape`,
  `tau_nopib`).
The stop condition (τ ill-defined or not injective) is settled negatively:
τ is a well-defined, fibre-injective function on the compiled family.
Still to do in the core when needed by `rm_small`/`rm_sub`: rank
preservation (T3).

(c) typing layer DONE for constructors (2026-11-09, second session; commits
7a5c46c01 "stage A" and the following "stage B" commit). Gate still closed.
What exists now:
- `NestedMvpTarget.v`: capture-aware argument checks `mvp_direct_arg_mb m`,
  `mvp_lam_arg_mb m` (the parameters of the block are at depth `m` / `S m`
  under a telescope of `m` captures; `_0` lemmas: at `m = 0` they are the
  old checks), `mvp_arg_capb caps` (direct | closed | lambda | captured
  `tRel`), `mvp_args_capb caps k cmd` (arguments + `mvp_cap_telescope_okb`),
  `mvp_args_okb_capb` (old check implies the new one at `caps = []`).
  `mvp_cap_binder_okb` also checks the binder relevance. The β checks take
  the capture count as FIRST argument (`mvp_beta_fieldb m`,
  `mvp_beta_fieldsb m`, `mvp_beta_key_okb m`: the β-reduct of field `q`
  lives at depth `m + q`); the gate instantiates `m = 0`.
  Capture-aware gate, NOT wired into the accepted fragment:
  `mvp_container_capb`, `mvp_caps_closedb` (the v1 restriction "captured
  field types are closed", stated on the source field: for every genuine
  occurrence, every captured field has a `closedn 0` type; vacuous without
  captures), `mvp_copy_capb` (+`_spec`), and `mvp_copy_okb_capb :
  mvp_copy_okb -> mvp_copy_capb` (so nothing accepted today is lost).
  `mvp_depsb_capture`: a captured index of an occurrence is an earlier
  _fixed_ field (from `mvp_deps_okb`).
- `NestedMvpCtorTyping.v` Section Copy is generalised in place to a key with
  capture telescope `caps := mvp_key_caps k`, `Γc := nested_binders_context
  caps` (hypothesis `hargs : mvp_args_capb .. caps k cmd`). Convention: the
  base context stays `md.params` and `Γc` sits at the BOTTOM of the field
  context (`md.params ,,, (Ξc ++ Γc)`), so `#|Ξc| = #|Ξ1|` is kept.
  `copy_arg_src` (4 cases), `copy_subslet_src`, `copy_lead*`,
  `copy_target_tele` (telescope `map nested_binder_decl caps ++ rev I@[ui]`),
  `copy_caps_all`, `copy_cap_index_inst(_lift)`, `copy_late_typed`,
  `copy_fields_typed`, `copy_prepend_typed` (peels
  `nested_parameters_prepend caps`), `copy_ncc_typed`, `copy_ncc_indices`.
  Originals: `mvp_fix_inv` (a non-occurrence field keeps its renamed source
  type in the target field context), threaded through `mvp_fields_typed`;
  `orig_occ_typed` now types a genuine occurrence WITH captures (arguments
  `params ++ map tRel (rev cs) ++ indices`, captured variables by
  `type_Rel` against the telescope, using `mvp_caps_okb_spec`,
  `mvp_depsb_capture`, `mvp_caps_closedb_spec`). Wrappers
  `mvp_original_ncc_typed` (hyps `mvp_copy_capb`, `mvp_caps_okb`,
  `mvp_deps_okb`), `mvp_copy_hyps`, `mvp_copy_ncc_typed`,
  `mvp_copy_ncc_indices` take `mvp_copy_capb`.
- `NestedMvpBodyCheck.v` (session 3): Section Env takes `hcopy :
  mvp_copy_capb`. `mvp_copy_arity_wf` with captures is
  `mvp_copy_arity_wf_caps` (CtorTyping, after `End Copy`; in-section
  `copy_arity_wf`: `wf_local Σ ((md.params ,,, Γc) ,,, I@[ui])` from
  `copy_caps_wf_gen`, `copy_indices_facts` and `weakening_wf_local`). The
  constructor universes of a copy are `map (subst_instance ui) cu ++ rev
  (map nb_sort caps)` (`nested_parameters_prepend_universes`), checked by
  `mvp_check_ind_sorts_inst_caps` (the `_inst` lemma with a common suffix of
  sorts satisfying `constructor_arg_smaller`). `mvp_compile_itargetb`,
  `mvp_compiled_target_environment` and `mvp_compiled_target_model` take
  `mvp_copy_capb`; the three callers that still hold `mvp_copy_okb`
  (`ModelNestedStep.nested_target_step`, `ModelNestedEnv`,
  `NestedMvpBodyCheckTests`) convert with `mvp_copy_okb_capb`.
  `ModelNestedMvpCorr.v` is unchanged (certificates for capture-free keys
  only; the capturing case is the τ-reading of step 2).

**Capture sort: DECIDED (2026-11-09, option (ii), as permissive as provable).**
Under S1 a capture becomes a field of every constructor of every copy of
its key, so `check_ind_sorts` of the compiled block must hold with the copy's
constructor universes extended by the capture sorts. What `check_ind_sorts`
demands (`common/theories/EnvironmentTyping.v`, `check_ind_sorts`,
`constructor_arg_smaller`): for a body sort in the `Type` family,
`check_constructors_smaller`, i.e. for every field sort `Sort.is_propositional
argsort \/ leq_sort φ argsort ind_sort`; for a `Prop` body no universe bound
but `ind_eliminations_subset kelim (elim_sort_prop_ind fin cdecls)`; for an
`SProp` body `check_sprop_elimination`. The propositional branches are moot
here: a container body is informative (`copy_body_ishape` gives
`Sort.is_propositional bc.ind_sort = false` for every key container, and
`mvp_check_ind_sorts_inst` already requires it), so only the `Type` branch
applies. The decidable check added to `mvp_container_capb` is

    mvp_cap_sort_okb s nb := Sort.is_propositional nb.(nb_sort) || (nb.(nb_sort) == Sort.type0) || (nb.(nb_sort) == s)
    mvp_cap_sorts_okb caps ui cmd := forallb (fun bc => forallb (mvp_cap_sort_okb bc.(ind_sort)@[ui]) caps) cmd.(ind_bodies)

(`NestedMvpTarget.v`), with `mvp_cap_sort_okb_smaller : is_propositional s =
false -> mvp_cap_sort_okb s nb -> constructor_arg_smaller φ nb.(nb_sort) s`
(propositional: left disjunct; `Set`: `0 <= val v l`, no cumulativity
involved since `leq_sort` on `sType` is `leq_universe`; equal: reflexivity)
and `mvp_copy_capb_sorts`. So a capture sort may be `SProp`, `Prop`, `Set`,
or the instantiated sort of every body of the container. This is strictly
more permissive than option (ii) as first written (propositional capture
sorts are also accepted, since `constructor_arg_smaller` accepts them
outright). It rejects nothing accepted today (`mvp_copy_okb_capb` still
holds: no captures, the check is vacuous). NOTE for the τ layers: a
propositional capture field is still a fixed field of the copy; if the
semantic layers need informative captures, narrow the check there (nothing
with captures is accepted until the gate opens). Option (iii), a
graph-based `check_leqb_sort nb_sort bc.ind_sort@[ui]` (complete, needs the
universe graph of the environment), stays a recorded possible widening; not
implemented.

### G7 design pass: what the `typing` block needs (2026-11-10, base 74c0c6d30)

Status: DESIGN ONLY. No `.v` file changed. Probes: scratchpad `g3/probe/Probe10.v`, `g6/Probe12.v`,
`g7/Probe14.v`, `g7/Probe15.v`, `g7/Probe16.v` (outputs `g7/p10.out`, `g7/p12.out`, `g7/p14.out`, `g7/p15.out`,
`g7/p16.out`).

#### The block

`typing {cf} {gc} : global_env_ext -> context -> term -> term -> Type`: 2 parameters (`cf`, `gc`), 4 INDICES
(`Σ Γ t T`), 18 constructors (`type_Up`, `type_Raise`, `type_Lower` are new on this base). Every nested
occurrence of the block inside a key is `typing cf gc Σ' Γ' t' T'`, i.e. the block AT INDICES, the indices being
lambda-bound variables and earlier fields.

Caveat on the data: `PCUICNativeTypingData.typing_block` is built with WITNESS annotations
(`witness_app f a := tApp witness_name witness_sort witness_sort witness_type witness_type f a`), so it is a shape
oracle only. Anything that runs `mvp_infer`/`mvp_check` on applied terms cannot be measured on it.

#### Blockers

From the G6b analysis: B1 lambda keys whose bodies mention captures, multi-binder lambda keys; B2 captured field
types that depend on earlier fields; B3 δ/ι (in fact full βδι normalisation: of the key, of the specialised copy
field, or of the source field itself); B4 index types beyond `mvp_ctx_check`; B5 let-in fields; B6 inner-container
chains (the G7 row of the plan); B7 nonuniform container parameters (was FORBIDDEN by user decision; UPDATED
2026-11-10: nonuniform DATA parameters are ALLOWED, read as an index of the copy, milestone G7g after G7f;
nonuniform predicate/type parameters stay forbidden; see "User decision on B7 (2026-11-10)" below).

Found by this pass (not in the G6b list):

- **B8 = G4 phase 2a.** An indexed source body may not have a genuine occurrence: the third conjunct of
  `mvp_indexed_okb` is `is_nil ind_indices || forall c, #|cstr_args| <= mvp_first_occ ..`. It holds on the typing
  block today only because no field is recognised as an occurrence. The first recognised occurrence falsifies it
  for every constructor that has one. B8 also covers what such constructors contain after their first
  occurrence `g`: fixed fields and direct recursive premises that mention the leading fields (`mvp_depsb` asks
  `noccur_between 0 q` of a non-fixed, non-occurrence field at `q >= g`), and result indices typed in the
  compiled context.
- **B9 = G4 phase 2b.** A key argument may name the block only at an INDEX-FREE body and at the bare parameters:
  `mvp_direct_arg_okb`, `mvp_lam_arg_okb`, `mvp_direct_arg_mb`, `mvp_lam_arg_mb` all ask
  `pars == mvp_params_at np d` and `is_nil bd.(ind_indices)`.
- **B10.** β-fields whose redex arguments are not Π-bound in the field itself (an earlier field of the container
  constructor, or a container parameter): `P Γ (j_vass_s na t s)`, `typing Γ i t`, `P x`. Deferred from G6 (A),
  together with lambda keys of INDEXED containers (`mvp_cmd_index_freeb`).
- **B11.** A key argument that is a bare block parameter (`primitive_typing_hyps typing Σ Γ p` passes `cf`).
- **B12.** A container that is itself a nested inductive (`convSpec0`).
- **B4'.** Checking index ARGUMENTS and late fields that are applied terms: `mvp_infer` covers `tRel`, `tSort`,
  `tProd`, `tConst`, `tInd`, `tConstruct`, no `tApp`.

Probe facts behind B4, B7 and B12 (`g7/Probe15.v`): `list` is universe polymorphic in the typing environment, so
`mvp_infer` at `mvp_mono_inst` refuses `list term` (indices of `ctx_inst`, `conv_ctx_inst`); `All` and `All2i` have
index types `list A`, `list B` that mention container parameters (`mvp_ctx_check` runs in the empty context);
`primitive_typing_hyps` has the index type `prim_val term` (an applied constant); `context` infers to a sort that
differs from the recorded `decl_sort` (witness data, not measurable). `All2i` has `ind_npars = 4`,
`ind_npars_rec = 3` (the counter `n : nat` is NONUNIFORM) and `convSpec0` has 5 and 4: both are refused by
`mvp_icontainer`, i.e. they are B7.

#### Per-field table

Probe10 on this base: output identical to the G6b run up to the upstream renaming `cumulSpec0` -> `convSpec0`
(`source_shapeb` false, `fields_okb` false, `deps_okb` false; `copies_validb`, `order_okb`, `copy_sorts_okb`,
`copy_okb`, `copy_capb`, `indexed_okb` true, vacuously, because no field is recognised as an occurrence).
15 of the 18 constructors have a failing field, 24 failing fields in total (`type_Up`, `type_Raise`, `type_Lower`
pass field-wise). The fields fall into 10 classes. `Σ`, `Γ`, `mfix`.. below are earlier FIELDS of the typing
constructor (captures), `cf`, `gc` its parameters.

| Class | # | Constructors | Field | Container (npars, #indices) | Blockers |
|-------|---|--------------|-------|-----------------------------|----------|
| W  | 8 | Rel Sort Const Ind Construct Fix CoFix Prim | `All_local_env (λ Γ0. lift_typing0 (λ t T. typing cf gc Σ Γ0 t T)) Γ` | All_local_env (1, 1) | B1 B3 B4 B6 B8 B9 B10 |
| L  | 4 | Prod Lambda LetIn App | `(λ Σ Γ. lift_typing0 (λ t T. typing cf gc Σ Γ t T)) Σ Γ j` (β-redex head, `j` a `Judge ..` constructor) | prod, sigT, Box after βδι (2,0) (2,0) (1,0) | B1 B3 B6 B8 B9 |
| CI | 3 | Ind Construct Proj | `ctx_inst (λ Γ t T. typing cf gc Σ Γ t T) Γ args (rev (.. telescope ..))` | ctx_inst (2, 2) | B1 B4 B4' B8 B9 B10 |
| A1 | 2 | Fix CoFix | `All (def term) (on_def_type (λ Γ. lift_typing0 (..)) Γ) mfix` | All (2, 1) | B1 B3 B4 B6 B8 B9 B10 |
| A2 | 2 | Fix CoFix | `All (def term) (on_def_body (λ Γ. lift_typing0 (..)) (fix_context mfix) Γ) mfix` | All (2, 1) | B1 B3 B4 B4' B6 B8 B9 B10 |
| A3 | 1 | Fix | `All fix_obligation (on_obligation (λ Γ t T. typing ..) Γ) (guard_obligations ..)` | All (2, 1), prod | B1 B3 B4 B4' B6 B8 B9 B10 |
| PH | 1 | Prim | `primitive_typing_hyps cf (λ Σ Γ t T. typing ..) Σ Γ p` | primitive_typing_hyps (4, 1), inner All | B1 B4 B4' B6 B8 B9 B10 B11 |
| CS | 1 | Case | `case_side_conditions cf (λ Σ Γ. All_local_env (..) Γ) (λ Σ Γ t T. typing ..) Σ ci p ..` | case_side_conditions (12, 0), inner All_local_env, ctx_inst | B1 B3 B4 B4' B5 B6 B8 B9 B10 B11 |
| CB | 1 | Case | `case_branch_typing cf (..) (..) Σ Γ ci p ..` | case_branch_typing (12, 0), inner All2i | all of CS + **B7** (All2i) |
| CV | 1 | Conv | `convSpec0 cf gc (λ Σ Γ t T. typing ..) Σ Γ A B (tSort s)` | convSpec0 (5, 3), 41 constructors | **B7** B12 + all of CS |

Constructor-level blockers, on top of their fields: `type_Case` has two let-in fields (`predctx`, `ptm`: B5, this
is the `source_shapeb` and `deps_okb` failure). Every constructor with a failing field also has, AFTER its first
occurrence, fixed fields or direct premises that mention the leading fields (Probe14 "late" table: e.g.
`nth_error Γ n = Some decl` in `type_Rel`, `typing Σ (Γ ,, vass na A) B (tSort s2)` in `type_Prod`), and all of
those are applied terms: B8 and B4' at the constructor level, for all 15.

Reading of the table:

- **B8 and B9 are needed by all 24 fields.** No single blocker of the G6b list unlocks a field.
- **B1 alone (the milestone expected first) unlocks nothing, and cannot even be exercised on a typing-like
  shape**: on an index-free block the body of a lambda key is `tInd target j u params`, which has no room for a
  capture; a capture can only sit in the lambda DOMAIN. `fun k => T n k` needs B9.
- The cheapest class is CI (no δ, no chain). It needs B8 B9 B1 B10 B4 B4'.
- CB and CV need B7. Under the rule standing at the time of this pass (nonuniform container parameters
  forbidden) `type_Case` and `type_Conv` are never accepted: the ceiling is 22 of 24 fields, 16 of 18
  constructors. CB's nonuniform parameter is a DATA parameter (`n : nat` of `All2i`), a milder case than
  `convSpec0`'s; it is still B7. UPDATED 2026-11-10 (user decision): nonuniform DATA parameters are allowed
  (milestone G7g), which lifts B7 for `type_Case` (via `All2i`) and is one of the two things `type_Conv` needs;
  the other is B12 (a container that is itself a nested inductive: `convSpec0`, 41 constructors), milestone G7h,
  no design yet.
- A faithfully annotated `typing_block` (real `tApp` annotations instead of `witness_*`) is a prerequisite for
  the typing layer of every one of the 15 constructors. This is safechecker-side data, not a setmodel blocker;
  listed as P0 below.

#### Ordering

Cumulative count of accepted typing FIELDS (of 24) and fully accepted constructors (of 18; 3 today):

| Milestone | Lifts | Smallest example | Fields | Ctors |
|-----------|-------|------------------|--------|-------|
| G7a | B8: indexed source body with a genuine occurrence (G4 phase 2a) | `node (n : nat) (u : list U) (t : T n) : T (S n)` (`idx_bad_block`, rejected today) | 0 | 3 |
| G7b | B9 for direct keys: the block at closed or captured indices (G4 phase 2b) | `node (n : nat) (l : list (T n)) : T (S n)` | 0 | 3 |
| G7c | B1 + B10: multi-binder lambda keys with the block at indices built from lambda variables and captures; β-fields with field-bound or parameter redex arguments; lambda keys of indexed containers | `cbox (P : nat -> Type) := mk (i : nat) : P i -> cbox P`, `node (n : nat) (h : cbox (fun k => T n k)) : T (S n) 0` | 0 | 3 |
| G7d | B4 + B4': index telescopes with polymorphic instances, applied types and container parameters; `tApp` in `mvp_infer` | `ctx_inst`-like container over `list term` | 3 (CI) | 4 (+Proj) |
| G7e | B3 + B6: βδι normalisation of keys and specialised fields; inner-container chains | `lift_typing0` unfolded to prod ∘ sigT ∘ prod ∘ Box | 20 (+L 4, W 8, A 5) | 15 (+Prod Lambda LetIn App Rel Sort Const Ind Construct Fix CoFix) |
| G7f | B5 + B11: let-in fields; bare block parameters as key arguments | `primitive_typing_hyps cf ..` | 22 (+PH, CS) | 16 (+Prim) |
| G7g | B7 for DATA parameters only (user decision 2026-11-10): a nonuniform container parameter that is data (`All2i`'s counter `n : nat`, `convSpec0`'s context `Γ`) is read as an index of the copy; nonuniform predicate/type parameters stay forbidden. Starts with a design pass (the compiler turns a container parameter into a copy index, so the invariance requirement on already accepted blocks applies) | `All2i` | 23 (+CB) | 17 (+Case) |
| G7h | B12: a container that is itself a nested inductive (`convSpec0`, 41 constructors); needs G7g as well; no design yet | `convSpec0` | 24 | 18 |

#### User decision on B7 (2026-11-10, relayed by the coordinator during G7c-3)

Nonuniform container DATA parameters are now ALLOWED. Scope: a nonuniform container parameter that is data
(e.g. `All2i`'s counter `n : nat`, `convSpec0`'s context `Γ`), read as an index of the copy. Nonuniform
predicate/type parameters stay forbidden. This lifts B7 for `type_Case` (via `All2i`) and is one of the two
things `type_Conv` needs; the other is B12 (a container that is itself a nested inductive: `convSpec0`, 41
constructors), a separate item with no design yet. Schedule: after G7f, as milestones G7g (B7 data parameters)
then G7h (B12), G7g starting with a design pass: the compiler turns a container parameter into a copy index, so
the invariance requirement on already accepted blocks applies (collected keys, compiled target and both gate
verdicts unchanged on every block accepted at that time, proved as lemmas). Nothing of B7/B12 is implemented
yet; G7c-3 .. G7f do not touch them.

P0 (faithful annotations on `typing_block`) is needed before the Fields/Ctors columns can be OBSERVED on the real
block from G7d on. B2 is not needed by any typing field (the captured `Σ`, `Γ`, `mfix`, `args` have closed
types).

Why this order: G7a and G7b are needed by every field and are the only items with no other prerequisite (G7c's
test shape needs G7b, which needs G7a for any indexed block with an occurrence). G7c-G7d give the first real
fields. G7e is the largest single step (16 fields) but its fields also need everything before it.

Alternatives (the stop-rule decision, see RESUME HERE):

- (A) the order above, G7a first. Recommended.
- (B) B1 first, as expected before this pass, on index-free blocks only: captures in the DOMAIN of a lambda key
  (`fun _ : vec nat n => Tree`). About the size of G6b's check and typing layers; reach toward typing: none, and
  the τ layer of the lambda value has to be redone in G7c when the body gets indices.
- (C) B3 (normalisation) first: independent of the index work, testable on index-free blocks
  (`pbox (lift (fun _ => Tree))` with a δ-step), reaches the largest class last-mile but unlocks nothing alone.

#### G7a design: indexed source bodies with genuine occurrences

Target: `idx_bad_block` of `ModelNestedEnvTests.v`,

```
U := mk : list U -> U                      (index-free body, index 1)
T : nat -> Type0 := leaf : T 0 | node (n : nat) (u : list U) (t : T n) : T (S n)     (body 0)
```

rejected today by exactly three checks (scratchpad `g7/Probe16.v`): `mvp_late_okb` (the late premise `t : T n`
mentions `n`), `mvp_deps_okb` (same field, late clause) and the third conjunct of `mvp_indexed_okb`
(`idx_bad_indexed_rejected`); `mvp_fields_okb`, `mvp_copies_validb`, `mvp_containers_orderb`,
`mvp_orig_lead_okb`, `mvp_copy_sorts_okb`, `mvp_copy_okb` hold. The same probe evaluates the new disjuncts of
checks 1 and 2 below on it: both hold. The key is `list U`, closed mode, no capture. Phase 1 (done) types an indexed constructor by transporting the SOURCE
derivation along the name swap `sw`, which needs the compiled field context to be literally the swapped source
context; that fails at the first occurrence field (its compiled type is a copy). PCUIC has no strengthening, so
everything after the first occurrence `g` is re-checked by `mvp_check` in the leading prefix
`params ,,, rev (firstn g T)`, exactly as G5 already does for the index arguments of an occurrence
(`mvp_orig_instb`, `orig_index_inst`).

**Compiler.** No change. `mvp_original_constructor` already keeps `cstr_indices` (result
`mvp_params_at np q ++ renamed indices`), originals keep their field positions, and
`mvp_cindices_retainedb` (second conjunct of `mvp_indexed_okb`) already asks the indices to be closed in
`np + #|args|` and free of `kn` and `target`.

**Decidable checks** (all in `NestedMvpTarget.v`; `T := rev cstr_args`, `g := mvp_first_occ Σ kn T`,
`Γg := md.(ind_params) ,,, rev (firstn g T)`, `lk := mvp_ext_lookup Σ kn md`, `oki := mvp_src_oki md`):

1. Late fields. `mvp_late_fieldb` gains a disjunct:
   `old || (let T' := mvp_lower (q - g) ty in (lift0 (q - g) T' == ty) && mvp_check lk oki Γg T' (tSort decl_sort))`.
   So a fixed field or a direct recursive field at `q >= g` may mention the leading fields and nothing else.
   `mvp_late_fieldsb`/`mvp_late_okb` pass `g` and `T` down; spec lemmas restated with the disjunction.
2. Result indices. New `mvp_res_instb Σ kn md b c :=
   forallb (mvp_lower_okb (#|T| - g)) c.(cstr_indices) &&
   mvp_inst_check lk oki Γg (map (mvp_lower (#|T| - g)) c.(cstr_indices)) (rev (lift_context g 0 b.(ind_indices)))`.
   The third conjunct of `mvp_indexed_okb` becomes
   `is_nil ind_indices || forallb (fun c => (#|cstr_args| <=? g) || mvp_res_instb ..) ind_ctors`, with
   `mvp_indexed_okb_spec` returning the disjunction per constructor. (`mvp_indexed_okb` takes `Σ` already.)
3. Dependencies. In `mvp_depsb` the clause for a non-fixed, non-occurrence field at `q >= g` becomes
   `noccur_between 0 q ty || forallb (fun i => noccur_between i 1 ty) nf` (the form already used below `g`): it
   may mention earlier FIXED fields, not earlier recursive or occurrence fields. `mvp_depsb_nonfixed` (unused) is
   deleted; `mvp_original_fields_rec_args` (the only consumer, for `mvp_compile_itargetb`) takes the `nf` form
   directly instead of going through `mvp_original_field_nondep`.
4. Unchanged: `mvp_orig_lead_okb` (index arguments of occurrences), `mvp_cindices_retainedb`,
   `mvp_fields_okb`, `mvp_copy_okb`/`mvp_copy_capb`, `mvp_copies_validb`.

**Typing layer** (`NestedMvpCtorTyping.v`; the survey found exactly four consumers of the lifted restrictions).

- `mvp_fields_typed`, late branch: second case of `hlate`. `mvp_check_sound` in `Σs` at `Γg` (wf from `on_cargs`
  by `wf_local_app_l`, as in `orig_occ_typed`), `mvp_typing_swap`, weakening by `Ξr` using the invariant the lemma
  already carries (`Ξc = Ξr ++ nested_map_context sw (rev (firstn g A))`, `#|Ξr| = q - g`), rewrite by the `lift0`
  equation.
- `mvp_fields_typed`, `hres`: the premise additionally receives the prefix invariant at `#|A|`
  (`∑ Ξr, Ξ = Ξr ++ nested_map_context sw (rev (firstn g A))`); the induction has it in hand at `T = []`.
- New `orig_res_inst`, the analogue of `orig_index_inst` for a telescope that lives in the parameters instead of
  being closed: `mvp_inst_check_sound` in `Σs` at `Γg` against `rev (lift_context g 0 ind_indices)`,
  `rename_ctx_inst sw` (the telescope is transported as in phase 1, `mvp_original_body_indices`),
  `ctx_inst_weaken_ctx` by `Ξr`, relift of the arguments by `mvp_lower_okb`, and `lift_context` composition
  (`g` then `#|Ξr|` gives `#|A|`) instead of `lift_closed`.
- `mvp_original_ncc_indices`: case split on the disjunction; new case is `orig_res_inst`.
- `mvp_original_ncc_typed`: new case types the conclusion `tInd target i (params ++ rn indices)` with
  `mvp_type_iind` (the indexed target-body lemma `orig_occ_typed` uses for copies) from `orig_res_inst`.
- `NestedMvpBodyCheck.v`, `ModelNestedStep.v`, `ModelNestedEnv.v`: pass-through of `hidx`/`hord`/`hdeps`, no
  proof change expected.

**Semantic layer.** No change expected. No semantic file uses the third conjunct of `mvp_indexed_okb` or the late
clause of `mvp_depsb`: indexed originals are read by `iblock_operator` at their own interpreted index terms
(`ik_rec b idx` asks `P (b, (map (interp E) idx, a))`), result indices by `ctor_cindices_transfer` under
`mvp_indices_okb` (indices may mention any field), `ni_cidx_new`/`cindices_vw` carry no occurrence restriction.
In capture mode `tau_block_okb` is a runtime check on the compiled block (`tau_noR`: indices and fields avoid
recursive fields), which prefix-only mentions satisfy. If the acceptance test shows a computed certificate
(`nested_icopy_certb`, `mvp_compile_itargetb`) failing on the mixed block, that is a finding to report, not to
patch around.

**Invariant keeping existing modes untouched.** Every changed check has the form `old || new`, so each of
`mvp_late_okb`, `mvp_indexed_okb`, `mvp_deps_okb` is implied by its old version (`_of_old` lemmas in the style of
`mvp_order_okb_of_old`), no other conjunct of `mvp_nested_okb`/`mvp_nested_cap_okb` changes, and the compiler is
untouched: a block accepted today is accepted with the same compiled target and the same interpretation. The
three final theorems keep their statements (they quantify over `mvp_env_okb`, which only grows).

**Acceptance test and flips.** `idx_bad_block`: `mvp_indexed_okb .. = true`, `mvp_nested_okb .. = true`,
`mvp_env_okb ((nm_source, InductiveDecl idx_bad_block) :: nmc_ln_env) = true`. The three examples
`idx_bad_indexed_rejected`, `idx_bad_rejected` (and `idx_bad_rejected_cap` if capture mode accepts it too) flip;
these are the only flips. New rejections to pin: a late field mentioning a LATE fixed field
(`node (u : list U) (n : nat) (t : T n) : T (S n)`), a result index mentioning a late field, a late premise
mentioning an earlier recursive field.

**Restrictions of the first version** (all decidable, all on blocks rejected today):

- late fields and result indices see the leading prefix only (fields before the first occurrence), not fixed
  fields declared after it. Widening needs typing in the sub-telescope of all earlier fixed fields.
- they must be in the `mvp_infer` fragment (`tRel`, `tSort`, `tProd`, `tConst`, `tInd`, `tConstruct`, no `tApp`,
  monomorphic instances): `T (S n)` yes, `T (n + m)` no. Lifted by B4' (G7d).
- keys still name index-free bodies at bare parameters (B9, G7b): G7a alone only reaches mutual blocks that mix
  an indexed body with an index-free one.

#### G7b sketch (B9, direct keys)

`node (n : nat) (l : list (T n)) : T (S n)`. Compiler: `mvp_key_arg` accepts `tInd kn j u (params ++ idx)` with
`idx` closed or bare earlier fields (captured as in G6b, the key is abstracted over them). Checks:
`mvp_direct_arg_mb` drops `is_nil ind_indices`, asks `pars = mvp_params_at np m ++ idx` and types `idx` by
`mvp_inst_check` against the body's index telescope; the parameter type is still `tSort ind_sort`. Typing:
`mvp_type_ind_src` at indices (`ctx_inst` over params ++ indices). Semantics: the value of the argument is the
fiber `iblock_original g kt j ut v Bs (map interp idx)` (`iblock_rec_interp`, `tau_rec_interp` and
`tau_img_small` already hold at arbitrary index lists; `tau_direct_small` instantiates them at `[]`), and the
copy's recursive field is `ik_rec j idx`, which `tfield_corr` (`ik_fixed` vs `ik_rec j it`) and `tau_field_okb`
already allow.

#### G7a DONE (2026-11-10, commit 2f74c06e4)

Implemented as designed above; the differences from the design text are listed here.

**Checks** (`NestedMvpTarget.v`), each `old || new`, with the pre-G7a definition kept and a widening lemma:

| check | pre-G7a definition kept as | widening lemma | new disjunct |
|---|---|---|---|
| `mvp_late_fieldb Σ kn md Γg g q d` (now takes the prefix context and `g`) | `mvp_late_field0b`, `mvp_late_fields0b`, `mvp_late_old_okb` | `mvp_late_fieldsb_of_old`, `mvp_late_okb_of_old` | `mvp_late_field1b`: lower by `q - g`, `mvp_check` in `params ,,, rev (firstn g T)` |
| `mvp_indexed_okb`, third conjunct | `mvp_indexed_old_okb` | `mvp_indexed_okb_of_old` | `mvp_res_instb Σ kn md b c` per constructor |
| `mvp_depsb`, last clause | `mvp_deps_oldb`, `mvp_deps_old_okb` | `mvp_depsb_of_old`, `mvp_deps_okb_of_old` | `forallb (fun i => noccur_between i 1 ty) nf` |

Spec lemmas: `mvp_late_fieldsb_spec`, `mvp_late_okb_spec` (conclude the disjunction `mvp_late_fieldb` at the
prefix context), `mvp_indexed_okb_spec` (third conjunct: `ind_indices = [] \/ forall c, In c ctors ->
#|cstr_args| <= first_occ \/ mvp_res_instb ..`), `mvp_depsb_direct` (a direct recursive field mentions no earlier
non-fixed field, wherever it is). `mvp_depsb_nonfixed` (unused) is deleted; `mvp_original_fields_rec_args` uses
the `nf` form in its last branch. `mvp_src_oki` moved up (before `mvp_res_instb`).

**Typing** (`NestedMvpCtorTyping.v`; `NestedMvpBodyCheck.v` only at the call site of
`mvp_original_ncc_indices`):

- `mvp_fields_typed`: `hlate` concludes the new `mvp_late_fieldb`; second late case (prefix `mvp_check_sound`,
  swap, weakening by `Ξr`); `hres` gets the prefix invariant `∑ Ξr, Ξ = Ξr ++ swapped prefix` as a last premise.
- `orig_res_inst` (after `End Copy`): `mvp_inst_check_sound` at `params ,,, Γ0`, `rename_ctx_inst`,
  `ctx_inst_weaken_ctx` by `Ξr`, relift by `mvp_lower_okb`, telescope `rev (lift_context (n + g) 0 indices)`.
- `mvp_original_ncc_typed`: new case of the `hres` bullet through `mvp_type_iind`, `params_tele_lift`,
  `mvp_indices_inst`, `orig_res_inst`.
- `mvp_original_ncc_indices` now comes AFTER `mvp_original_ncc_typed` and takes `wfΣt hord hsorts hcopy hcaps
  hdeps` (the new case needs `wf_local` of the whole compiled field context, obtained from
  `mvp_original_ncc_typed` + `copy_nct_wf`; all six are available at its only call site).
- New helpers: `closedn_ctx_rev_nth_k`, `params_tele_lift`, `mvp_indices_inst`, `mvp_indices_closed`,
  `mvp_leading_fields_app`, `mvp_fields_fields_length`, `mvp_original_fields_length`,
  `mvp_original_fields_prefix`, `mvp_lead_wf_src`. `ctx_inst_weaken_ctx` and `copy_nct_wf` moved before
  `Section Copy` (inside the section they were generalised over the key and the container).

**Compiler, semantic layer: no change.** Source transfer, realization, the new-inductive model, the closed mode
and the τ capture mode all compile unchanged, and the computed gates accept the mixed block in both modes
(`idx_mixed_nested_ok`, `idx_mixed_nested_cap_ok`, `idx_mixed_env_ok`).

**Tests** (`ModelNestedEnvTests.v`). `idx_bad_block` is renamed `idx_mixed_block`. Flips (the only ones):

| before | after |
|---|---|
| `idx_bad_indexed_rejected` (`mvp_indexed_okb .. = false`) | `idx_mixed_indexed_ok` (`= true`) |
| `idx_bad_rejected` (`mvp_nested_okb .. = false`) | `idx_mixed_nested_ok` (`= true`) |
| `idx_bad_rejected_cap` (`mvp_nested_cap_okb .. = false`) | `idx_mixed_nested_cap_ok` (`= true`) |

New accepted: `idx_mixed_env_ok` (`mvp_env_okb`), `idx_res_lead_nested_ok`, `idx_res_lead_nested_cap_ok`
(`node (n : nat) (u : list U) (m : nat) (t : T n) : T (S n)`). New rejected (first-version restrictions, each
pinned on the failing check and on both gates):

| block | shape of `node` | refused by |
|---|---|---|
| `idx_late_dep_block` | `(u : list U) (n : nat) (t : T n) : T (S n)` | `mvp_late_okb`, `mvp_deps_okb`, `mvp_indexed_okb` (`idx_late_dep_late_rejected`, `idx_late_dep_rejected`, `_cap`) |
| `idx_late_app_block` | `(n : nat) (u : list U) (t : T ((fun x => x) n)) : T (S n)` | `mvp_late_okb` only (`idx_late_app_late_rejected`, `idx_late_app_rejected`, `_cap`) |
| `idx_res_block 1` | `(n : nat) (u : list U) (m : nat) (t : T n) : T (S m)` | `mvp_indexed_okb` only (`idx_res_late_indexed_rejected`, `idx_res_late_rejected`, `_cap`) |
| `idx_res_app_block` | `(n : nat) (u : list U) (t : T n) : T ((fun x => x) n)` | `mvp_indexed_okb` only (`idx_res_app_indexed_rejected`, `idx_res_app_rejected`, `_cap`) |

Observation made while pinning (not a change): a field `n : nat` placed AFTER the first genuine occurrence is
itself a container occurrence for `mvp_occurrence` (key `nat`, copied), hence non-fixed; this is why
`idx_late_dep_block` is refused by `mvp_deps_okb` too, and why "a late fixed field" only arises for
non-inductive types. The third rejection planned in the design (a late premise mentioning an earlier recursive
field) is not pinned: it needs a family indexed by the block, which no test environment has; it is refused by
the unchanged fixed/occurrence clauses of `mvp_depsb`.

**First-version restrictions** (decidable, documented in "G7a design", none rejects a block accepted before:
the three widening lemmas above): later fields and result indices see the leading prefix only; they must be in
the `mvp_infer` fragment; keys still name index-free bodies at bare parameters (B9).

**Probe10** (`g3/probe/Probe10.v`, output `g7a/p10.out`): identical to the design-pass output, no typing field
unlocked, as predicted (every refused field of the typing block also needs B9).
`Print Assumptions checked_sprop_consistency` (`g7a/pa.out`): identical to before, 27 IZFU `Z.*` parameters and
the primitive Int63/Float/String axioms.

#### G7b design (B9, direct keys at indices; written 2026-11-10 after G7a)

Probe first (scratchpad `g7b/Probe17.v`, `g7b/ProbeT.v`; blocks `T : nat -> Type0` with `leaf : T 0`):

| block | today |
|---|---|
| `kb0`: `node (l : list (T 0)) : T (S 0)` (closed index argument) | every conjunct of both gates is already `true` (`mvp_copies_validb`, `mvp_order_okb`, `mvp_deps_okb`, `mvp_indexed_okb`, `mvp_indices_okb`, `mvp_counts_okb`, `mvp_occurrences_okb`, `mvp_caps_okb`, `tau_block_okb`) except the key-argument check: `mvp_copy_okb` and `mvp_copy_capb` are `false`. The key is `(list, [], [tInd target 0 [] [0]])` and the compiled target is already the expected one (`node (_ : target#1) : T 1`, copy `cons (x : target#0 0) (xs : target#1)`). |
| `kb1`: `node (n : nat) (l : list (T n)) : T (S n)` (index argument is an earlier field) | additionally `mvp_copies_validb`, `mvp_deps_okb`, `tau_block_okb` are `false`: the key is `[tInd target 0 [] [tRel 0]]`, the field variable inside the direct key argument is NOT captured (`mvp_occ_captures` only collects key arguments that are bare variables) and is lowered to a garbage `tRel 0`. |

So G7b is staged (choice made under the stop rule: it only concerns blocks rejected today and is cheap to widen):

- **G7b-1, closed index arguments** (`kb0`): no compiler change; only the key-argument check, its typing and its
  two semantic readings.
- **G7b-2, captured index arguments** (`kb1`, the sketch's target): additionally a compiler change
  (`mvp_occ_captures` must also collect the field variables that occur as bare index arguments of a direct key
  argument, and `mvp_abstract` then abstracts them like the G6b captures), and the checks that read captures
  (`mvp_copies_validb` through `nested_constructor_validb`, `mvp_occ_depsb`/`mvp_cap_depb`, `mvp_caps_okb`,
  `tau_block_okb`). Its design is written after G7b-1 is green, from a probe of what the widened compiler yields.

##### G7b-1 design

Layer 1, checks (`NestedMvpTarget.v`, Section CopyChecks). The existing disjuncts are untouched; a new disjunct is
appended, so both changed checks are literally `old || new`:

```
Definition mvp_idirect_arg_mb (m : nat) (ui : Instance.t) (a : term) (p : context_decl) : bool :=
  match a with
  | tInd ind u pars =>
    (ind.(inductive_mind) == target) && (u == mvp_instance md) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b =>
      let np := #|md.(ind_params)| in let idx := skipn np pars in
      (pars == mvp_params_at np m ++ idx) &&
      (subst_instance ui p.(decl_type) == tSort b.(ind_sort)) &&
      closedn_ctx 0 b.(ind_indices) &&
      forallb (fun t => closedu 0 t && mvp_univ_free t && closedn 0 t) idx &&
      mvp_inst_check (lookup_global D) mvp_mono_inst [] idx (List.rev b.(ind_indices))
    | None => false
    end
  | _ => false
  end.
mvp_arg_okb  ui a p      := mvp_direct_arg_okb ui a p || mvp_closed_arg_okb ui a p || mvp_lam_arg_okb ui a p
                            || mvp_idirect_arg_mb 0 ui a p
mvp_arg_capb caps ui a p := (the four G6b disjuncts) || mvp_idirect_arg_mb #|caps| ui a p
```

with `mvp_idirect_arg_mb_inv` (the shape `a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at np m ++
idx)`, the body, the sort equation, and the four facts on `idx`), `mvp_arg_ok` (the `Prop` reading used by
`mvp_args_okb_spec`) gaining the fourth disjunct, and `mvp_arg_okb_capb`/`mvp_args_okb_capb` extended. The
index arguments are checked in the EMPTY context of the earlier declarations `D`, exactly like a closed key
argument (`mvp_closed_arg_okb`), so that the existing soundness chain (`mvp_inst_check_sound` in `Σ`, then
`realized_sound_in` for `wfm`/`tau_free`) applies without new infrastructure.

First-version restrictions of G7b-1 (all decidable, all on blocks rejected today):

- the index arguments of a direct key argument are closed, universe-free terms of the `mvp_infer` fragment
  (no parameter of the block, no field: fields are G7b-2);
- the index telescope of the named body is closed (`closedn_ctx 0 ind_indices`: it does not mention the block
  parameters), e.g. `T : nat -> Type`;
- the container parameter's type is still exactly `tSort ind_sort` (the argument is a fully applied fiber);
- lambda key arguments still name index-free bodies only (`mvp_lam_arg_okb`, `mvp_lam_arg_mb` unchanged).

Layer 2, typing (`NestedMvpCtorTyping.v`): `mvp_type_iind_src Ξ j b idx` (the source analogue of
`mvp_type_iind`: `tInd (mkInd kn j) uabs (mvp_params_at np #|Ξ| ++ idx) : tSort ind_sort` from a `ctx_inst` of
`idx` against `rev (lift_context #|Ξ| 0 ind_indices)`, by `mvp_indices_inst` and `params_tele_lift` of G7a); in
`copy_arg_src` a new branch: `mvp_inst_check_sound` in `Σ` at `[]`, `weakening_env` to `Σs`, weakening of the
`ctx_inst` from `[]` to `params ,,, Γc` (`ctx_inst_weaken_ctx`, generalized over the environment; closed terms
and a closed telescope are fixed by the lifts), then `mvp_type_iind_src`; `rn (rn a) = a` by
`typing_fixed`-fixedness of the index arguments under the swap.

Layer 3, semantics, closed mode: `GR.mvp_target_arg_g` gains the disjunct "`a = tInd (mkInd kt j) uabs
(container_args npars 0 ++ idx)`, body `j` found, the parameter type is `tSort ind_sort`, no body, `idx` closed
and checked"; `mvp_itarget_arg_small` (the fiber `g_ind (kt, j) (Bs ++ map interp idx)` is small at the body
level: empty without constructors by `rm_noctors`, else `realized_completed_family_small` at `Bs ++ Is`, which
needs `pars_fit` on the parameters only; this is the argument already used in `tau_img_small`);
`mvp_target_args_tsat`, `mvp_copy_pars_fit` and the key-argument case analysis of
`ModelNestedSourceTransfer.v` (`eA`: the argument reads only the parameters, by `interp_closed` at `wfm`
obtained from the check through `realized_sound_in`) each get the new branch.

Layer 4, semantics, capture mode: `tau_direct_arg` is stated at `container_args npars m ++ idx` with
`forallb (tau_free tg 0) idx` (from the check, as `tau_free_of_check`); `tau_direct_small E q j body idx` uses
`tau_rec_interp q E j idx` and `tau_img_small .. Bs (map interp idx)` instead of their `[]` instances;
`tau_arg_mem`, `tau_args_of_capb` and the other case analyses on `tau_arg_g` follow.

Tests (`ModelNestedEnvTests.v`): `kb0` accepted by `mvp_nested_okb`, `mvp_nested_cap_okb` and `mvp_env_okb`
(no existing test flips: no existing test block has a direct key argument at indices). New rejected tests:
`kb1` (index argument is an earlier field, G7b-2), an index argument outside the `mvp_infer` fragment
(`list (T ((fun x => x) 0))`), an ill-typed index argument, and a lambda key over an indexed body
(`fun _ : nat => T 0`).

#### G7b-1 DONE (2026-11-10, commit afd26b3e0)

Implemented as designed above; `kb0`/`kb1` of the probe are the test blocks `kidx_closed_block` /
`kidx_cap_block`. All four layers and the tests are one commit: the new disjunct of `mvp_arg_okb` /
`mvp_arg_capb` breaks the case analyses of every layer at once.

| Layer | File | What |
|---|---|---|
| 1 checks | `NestedMvpTarget.v` (Section CopyChecks) | `mvp_idx_arg_okb t := closedu 0 t && mvp_univ_free t && closedn 0 t`; `mvp_idirect_arg_mb m ui a p` (for `a = tInd ind u pars`: block name, `u == mvp_instance md`, body `b` found, `pars == mvp_params_at np m ++ skipn np pars`, parameter type `== tSort ind_sort`, `closedn_ctx 0 ind_indices`, `forallb mvp_idx_arg_okb idx`, `mvp_inst_check (lookup_global D) mvp_mono_inst [] idx (rev ind_indices)`); inversion `mvp_idirect_arg_mb_inv`; `mvp_arg_okb := (direct \|\| closed \|\| lam) \|\| mvp_idirect_arg_mb 0`, `mvp_arg_capb caps := (direct \|\| closed \|\| lam \|\| cap) \|\| mvp_idirect_arg_mb #\|caps\|`; the pre-G7b definitions are kept as `mvp_arg_old_okb` / `mvp_arg_old_capb` with `mvp_arg_okb_of_old` / `mvp_arg_capb_of_old`; the Prop `mvp_arg_ok` has a fourth disjunct |
| 2 typing | `NestedMvpCtorTyping.v` | `mvp_type_iind_src Ξ j b idx` (source analogue of `mvp_type_iind`); `ctx_inst_weaken_typing` (plain-typing weakening of a `ctx_inst` over an assumption telescope, in any environment; a new lemma rather than a generalization of `ctx_inst_weaken_ctx`); `rev_lift_context_mapi`; `wf_local_decl_universes` moved before Section Copy; new first branch of `copy_arg_src` |
| 3 closed mode | `NestedMvpILead.v`, `ModelNestedMvpParsFit.v`, `ModelGenericBlockRealization.v`, `ModelNestedSourceTransfer.v` | `mvp_inst_check_forall` (every term of a checked instance is checked against some type); `mvp_idirect_arg_compiled`; `GR.mvp_itarget_arg` (fourth disjunct of `mvp_target_arg_g`) and `GR.mvp_itarget_arg_small` (the fiber at `Bs ++ map interp idx` is small by `block_family_small_selected`, which needs `pars_fit` only, built by `pars_fit_intro`; no typing of the index values is used); new branches in `mvp_target_args_tsat`, `mvp_copy_pars_fit` and the `eA` case analysis of the source transfer (`interp_closed` at `wfm xpredT 0`, from the check through `mvp_check_sound` and `realized_sound_in`) |
| 4 capture mode | `ModelNestedTauSource.v` | `tau_idirect_arg` as a separate FIFTH disjunct of `tau_arg_g` (`tau_direct_arg` is unchanged); `tau_idirect_small E q j body idx` by `tau_rec_interp q E j idx` and `tau_img_small .. Bs (map interp idx)`; no `tau_free` condition on the index arguments turned out to be needed; new cases in `tau_arg_mem` and `tau_args_of_capb` |

Compiler: no change. `tau_block_okb`, `mvp_copies_validb`, `mvp_deps_okb`, `mvp_occurrences_okb`,
`mvp_indices_okb`, `mvp_counts_okb`: no change (already true on `kidx_closed_block`).

Restrictions of this first stage (decidable, all on blocks rejected before G7b-1): the index arguments of a
direct key argument are closed, universe-free and in the `mvp_infer` fragment (so no block parameter and no
field); the index telescope of the named body is closed (`closedn_ctx 0 ind_indices`); the container parameter
type is exactly `tSort ind_sort`; lambda key arguments still name index-free bodies only (`mvp_lam_arg_okb` /
`mvp_lam_arg_mb` unchanged).

Tests (`ModelNestedEnvTests.v`; no existing verdict changes, no flip):

| Block | Shape | Verdicts |
|---|---|---|
| `kidx_closed_block` | `node (l : list (T 0)) : T 1` | accepted: `kidx_closed_copy_ok`, `kidx_closed_copy_cap_ok`, `kidx_closed_nested_ok`, `kidx_closed_nested_cap_ok`, `kidx_closed_env_ok` |
| `kidx_mixed_block` | `node (n : nat) (l : list (T 1)) (t : T n) : T (S n)` (G7a + G7b-1) | accepted: `kidx_mixed_nested_ok`, `kidx_mixed_nested_cap_ok`, `kidx_mixed_env_ok` |
| `kidx_cap_block` | `node (n : nat) (l : list (T n)) : T (S n)` (the G7b-2 target) | rejected: `kidx_cap_copy_rejected`, `kidx_cap_copy_cap_rejected`, `kidx_cap_rejected`, `kidx_cap_rejected_cap` |
| `kidx_app_block` | `node (l : list (T ((fun x => x) 0))) : T 1` | rejected (same four test names with `app`) |
| `kidx_illtyped_block` | `node (l : list (T nat)) : T 1` | rejected (same four, `illtyped`) |
| `kidx_lam_block` | `node (b : pfbox (fun _ : nat => T 0)) : T 1` in `pfbox_env` | rejected (same four, `lam`) |

Probe10 after G7b-1: identical to the output before G7a (no field of the typing block unlocked, as planned in
the ordering table). `Print Assumptions checked_sprop_consistency`: identical (27 IZFU `Z.*` parameters and the
primitive Int63/Float/String axioms).

#### G7b-2 design (VALIDATED by the build, 2026-11-10; decision: capture collection (c'))

Target: `kidx_cap_block` = `node (n : nat) (l : list (T n)) : T (S n)`, capture mode only (captures do not
exist in the closed mode: `mvp_copy_okb` runs the argument checks at `m = 0`). Compiled target (evaluated):
`T : nat -> Type := leaf : T 0 | node (n : nat) (l : list_T n) : T (S n)` with the copy
`list_T : nat -> Type := nil (n : nat) : list_T n | cons (n : nat) (x : T n) (xs : list_T n) : list_T n`;
key `(list, [], [tInd target 0 [] [tRel 0]])` with `tRel 0` the capture binder, `mvp_key_caps = [nat]`.

DECISION (user, 2026-11-10): capture collection (c'). Keep the old captures first, in first-use order, then add
every earlier field that occurs free in some key argument. Reasons: its membership lemma is exactly the premise
`hno` of `interp_abstract`, and G7c (lambda keys whose bodies mention captures) needs no further compiler
change. Option (a) (bare variables among the arguments of a `tInd`-headed key argument) is dropped.

Layer 0, compiler (`NestedMvpCompile.v`). Only the capture COLLECTION changes:

- `mvp_occ_captures_old q t` is the pre-G7b-2 collection (`mvp_dedup_nat` of the bare `tRel i`, `i < q`, among
  the key arguments); `mvp_key_freeb keyargs i := negb (forallb (noccur_between i 1) keyargs)`;
  `mvp_occ_captures q (tInd ind u args) := old ++ filter (fun i => negb (existsb (Nat.eqb i) old) &&
  mvp_key_freeb keyargs i) (seq 0 q)`.
- Membership: `mvp_occ_captures_spec : In i (mvp_occ_captures q (tInd ind u args)) <-> i < q /\ exists a,
  In a keyargs /\ noccur_between i 1 a = false`. `mvp_occ_captures_nil`, `_complete`, `_in` keep their
  statements. `mvp_occ_captures_rel` / `_mem` exist only for the old collection (`mvp_occ_captures_old_rel` /
  `_old_mem`): they are false for (c').
- Simplicity: `mvp_key_dep_okb q a := noccur_between 0 q a || (a is a bare tRel j with j < q)` (moved here from
  `NestedMvpTarget.v`), `mvp_occ_simpleb q t` (every key argument of `t` is `mvp_key_dep_okb q`),
  `mvp_fields_simpleb`, `mvp_keys_simpleb` (every occurrence of every constructor is simple), with
  `mvp_fields_simpleb_nth` and `mvp_keys_simpleb_spec`.
- INVARIANCE: `mvp_occ_captures_simple` / `mvp_occ_captures_simpleb : mvp_occ_simpleb q t ->
  mvp_occ_captures q t = mvp_occ_captures_old q t`, and in `NestedMvpTarget.v`
  `mvp_deps_okb_simple : mvp_deps_okb -> mvp_keys_simpleb` and
  `mvp_deps_okb_captures_old : mvp_deps_okb .. -> In b bodies -> In c ctors -> nth_error (rev cstr_args) i =
  Some d -> mvp_occurrence .. (mvp_first_occ ..) i d.(decl_type) = Some ik -> mvp_occ_captures i d.(decl_type) =
  mvp_occ_captures_old i d.(decl_type)`. Both gates contained the strict `mvp_deps_okb` before G7b-2, so on
  every block accepted before G7b-2 every capture list is the old one. `mvp_compile` uses the collection only
  at occurrences (`mvp_occurrence` for the key, `mvp_fields_caps`, `mvp_original_field`), and
  `mvp_occurrence`'s `Some`/`None` and `mvp_fixedb` do not depend on it, so the compiled target of those blocks
  is unchanged. The compiler was NOT parametrized by the collection (no `mvp_compile_old`), so the statement
  "same `mvp_compile`" is this per-occurrence lemma plus `NestedMvpCompileTests.v`, which stays green without
  an edit.

FINDING (not in the notes): under (c') the bridging lemmas are FALSE as they were stated. Their premise was
"the abstracted key `k.2` contains no bare `tRel`", but `list (T n)` has the key `[tInd target 0 [] [tRel 0]]`
(no bare variable) and the capture `[n]`. Worse, the abstracted key cannot tell a capture from a parameter:
`Tree (A : Type) := node (B : Type) (l : list (Tree B))` gets the capture `[B]` and the key
`[tInd target 0 u [tRel 0]]`, the same key as the uniform `list (Tree A)`, and that key passes the closed-mode
`mvp_copy_okb` (direct argument, `pars == mvp_params_at np 0`). Before G7b-2 such blocks were rejected only by
the key clause of the dependency check. Consequences:

- `mvp_occurrence_rel_free` takes the extra premise `mvp_occ_simpleb q t`; `mvp_fields_caps_nil` and
  `mvp_key_caps_nil` take `mvp_fields_simpleb` / `mvp_keys_simpleb`. `mvp_occurrence_capfree` is unchanged.
- The dependency check has TWO strengths, one definition with a boolean flag (`NestedMvpTarget.v`):
  `mvp_occ_depsgb w`, `mvp_depsgb w`, `mvp_deps_gokb w`; key clause
  `noccur_between 0 q a || mvp_cap_depb nf q a || (w && forallb (fun i => noccur_between i 1 a) nf)`, i.e.
  `old || (w && new)`. Notations: `mvp_occ_depsb` / `mvp_depsb` / `mvp_deps_okb` := the STRICT check
  (`w = false`, convertible to the pre-G7b-2 check), `mvp_deps_capb` := the WEAK check (`w = true`: a key
  argument may mention any earlier FIXED field anywhere). `mvp_depsgb_of_strict`, `mvp_deps_capb_of_okb`:
  strict implies weak.
- The CLOSED gate (`mvp_nested_block_checksb`, `ModelNestedStep.mvp_block_checksb`) keeps the strict check; the
  CAPTURE gate (`mvp_nested_cap_checksb`) uses the weak one. A single weak check in both gates is unsound for
  the closed semantic layer (the `Tree` counterexample above).
- `mvp_copy_okb_key_caps_nil`, `mvp_copy_okb_capfree` (also `mvp_occ_simpleb`) and `mvp_copy_okb_capb` take the
  strict `mvp_deps_okb` as an extra premise; so do `mvp_compile_copies_certb` / `mvp_compile_icopies_certb`
  (`ModelNestedMvpCorr.v`) and Section Container of `ModelNestedSourceTransfer.v` (`deps` moved there from
  Sections Ctor and Body; the `ST.*` call sites in `ModelNestedNewInd.v` pass `copy deps`).
- `genv_checked` (`ModelNestedEnv.v`) chooses the closed step by `mvp_copy_okb .. && mvp_deps_okb ..` instead
  of `mvp_copy_okb ..`. Same branch on every block accepted before: a closed-accepted block satisfies both; a
  block accepted only by the capture gate had `mvp_copy_okb = false`. `mvp_nested_okb_of_cap` takes both
  hypotheses; `mvp_nested_okb_deps` projects the strict check out of the closed gate.
- Generic over the strength (implicit `{w}`): `mvp_depsb_assumptions`, `_direct`, `_leading`, `_capture`,
  `_fixed`, `mvp_original_fields_rec_args`, `mvp_compile_itargetb`, and the whole shared typing layer
  (`NestedMvpBodyCheck.v` `{wd}`, `mvp_original_ncc_typed` / `_indices`, `mvp_compiled_target_environment`,
  `mvp_compiled_target_model`). Strict only: `mvp_depsb_occurrence`, `_occurrence_capfree`, `_occurrence_free`,
  `mvp_depsb_of_old`, `mvp_depsb_of_nondep`, `mvp_depsb_simple`. `mvp_depsb_capture` (a captured field is an
  earlier fixed field) is reproved for both strengths from `mvp_occ_captures_spec` (`mvp_occ_depsgb_capture`).
- The τ layers take the weak check (`deps : mvp_deps_capb` in `ModelNestedTauSource.v`,
  `ModelNestedTauNewInd.v`, `nested_target_step_cap`).

Layer 1, checks (`NestedMvpTarget.v`, Section CopyChecks): `mvp_cidx_arg_okb t := closedu 0 t &&
mvp_univ_free t`; `mvp_cdirect_arg_mb caps ui a p`: as `mvp_idirect_arg_mb #|caps|` (block name,
`u == mvp_instance md`, `pars == mvp_params_at np #|caps| ++ idx`, parameter type `== tSort ind_sort`) with
`forallb mvp_cidx_arg_okb idx` and `mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,,
nested_binders_context caps) idx (rev (lift_context #|caps| 0 ind_indices))`; no closedness of the index
arguments or of the index telescope. `mvp_arg_capb caps := (direct || closed || lam || cap || idirect) ||
mvp_cdirect_arg_mb caps`; the previous check is kept as `mvp_arg_g7b1_capb` with `mvp_arg_capb_of_g7b1`.
`mvp_arg_okb` (closed mode) is unchanged. `mvp_copies_validb`, `mvp_caps_okb`, `tau_block_okb`: no change
(evaluated: all true on `kidx_cap_block` once the key is no longer garbage).
Layer 2, typing (`NestedMvpCtorTyping.v`, Section Copy): `copy_params_caps_wf0 : wf_local Σ (params ,,, Γc)`;
new first branch of `copy_arg_src`: `mvp_inst_check_sound` in `Σ` at `params ,,, Γc` (universes of the lifted
telescope from `weakening_wf_local` and `wf_local_decl_universes`), `typing_fixed` for `rn idx = idx`,
`weakening_env_typing` to `Σs`, then `mvp_type_iind_src Γc j b idx` (`params_tele_lift`); no context weakening.
Layer 3, closed mode: no new semantics (only the threading of the strict check listed above).
Layer 4, capture mode (`ModelNestedTauSource.v`): `tau_args_of_capb` maps the new disjunct to the existing
`tau_idirect_arg` (no condition on `idx`, so `tau_arg_mem` is unchanged); `tau_container_field_transfer` loses
its premise on `mvp_key_dep_okb` and derives the premise `hno` of `interp_abstract` from
`mvp_occ_captures_spec` (the proof no longer unfolds the collection).

#### G7b-2 DONE (2026-11-10)

Implemented as in the validated design above, in ONE commit (the capture lemmas, the new disjunct of
`mvp_arg_capb` and the strength of the dependency check cut across every layer). The task asked for a first
commit "layer 0 + design"; the layer-0 state (collection (c'), strict/weak dependency check, gate) was built
green on its own (all four roots, every test verdict unchanged, no test edit) before layer 1 was added, but it
was not committed separately.

| Layer | File | What |
|---|---|---|
| 0 compiler | `NestedMvpCompile.v` | `mvp_occ_captures_old`, `mvp_key_freeb`, the (c') `mvp_occ_captures`, `mvp_occ_captures_spec`, `mvp_key_dep_okb` (moved from the target file), `mvp_occ_simpleb` / `mvp_fields_simpleb` / `mvp_keys_simpleb`, invariance `mvp_occ_captures_simple(b)`; bridging lemmas with the simplicity premise |
| 1 checks | `NestedMvpTarget.v` | strength flag: `mvp_occ_depsgb` / `mvp_depsgb` / `mvp_deps_gokb`, notations `mvp_deps_okb` (strict) and `mvp_deps_capb` (weak); `mvp_depsb_simple`, `mvp_deps_okb_simple`, `mvp_deps_okb_captures_old` (invariance); `mvp_occ_depsgb_capture`; `mvp_cidx_arg_okb`, `mvp_cdirect_arg_mb` (+ `_inv`, `_rel`), new last disjunct of `mvp_arg_capb`, `mvp_arg_g7b1_capb` / `mvp_arg_capb_of_g7b1`; strict premise on `mvp_copy_okb_key_caps_nil` / `_capfree` / `_capb` |
| 2 typing | `NestedMvpCtorTyping.v`, `NestedMvpBodyCheck.v` | `copy_params_caps_wf0`, new first branch of `copy_arg_src`; the layer is generic in the strength (`{wd}`) |
| 3 closed mode | `ModelNestedMvpCorr.v`, `ModelNestedSourceTransfer.v`, `ModelNestedNewInd.v`, `ModelNestedStep.v` | threading of the strict check only |
| 4 capture mode | `ModelNestedTauSource.v`, `ModelNestedTauNewInd.v` | `tau_args_of_capb` case; `tau_container_field_transfer` on `mvp_occ_captures_spec`; `deps : mvp_deps_capb` |
| gate | `ModelNestedEnv.v` | capture gate on `mvp_deps_capb`; `mvp_nested_okb_deps`; `mvp_nested_okb_of_cap` with both hypotheses; `genv_checked` discriminator `mvp_copy_okb && mvp_deps_okb` |

Changed checks, all `old || new`: the key clause of the dependency check in the capture gate
(`old || forallb (fun i => noccur_between i 1 a) nf`, lemma `mvp_deps_capb_of_okb`); `mvp_arg_capb`
(`mvp_arg_capb_of_g7b1`). The closed gate is unchanged. Nothing accepted before is rejected: every existing
verdict in `ModelNestedEnvTests.v`, `NestedMvpCompileTests.v`, `NestedMvpBodyCheckTests.v` is unchanged except
the two planned flips.

Restrictions of G7b-2 (decidable, all on blocks rejected before G7b-2):

1. Capture mode only. The closed gate keeps the strict dependency check, so a key argument mentioning a field
   other than as a bare variable is rejected there (`kidx_cap_rejected`, `kidx_cap_copy_rejected`).
2. A field mentioned by a key argument must be an earlier FIXED field (weak dependency check), as for bare
   captures (`kidx_cap_nonfixed_block`).
3. A key argument that mentions captures other than as a bare variable must be a DIRECT argument
   `T params idx` (`mvp_cdirect_arg_mb`): block name at the uniform parameters, container parameter type exactly
   `tSort ind_sort`, monomorphic block instance. Lambda key arguments over captures are G7c
   (`kidx_cap_lam_block`); closed key arguments stay closed.
4. The index arguments `idx` are universe-free (`mvp_cidx_arg_okb`) and checked by `mvp_inst_check`, so they lie
   in the `mvp_infer` fragment (`kidx_cap_app_block`) and are well typed (`kidx_cap_illtyped_block`) in
   `params ,,, captures`. Constructor applications are in the fragment (`list (T (S n))`, `kidx_cap_succ_block`);
   block parameters are allowed in index arguments here (not tested).
5. Unchanged from G6b: captured field types are closed (`mvp_caps_closedb`), capture sorts (`mvp_cap_sorts_okb`),
   `mvp_caps_okb` (every occurrence of a key has the capture telescope of its first occurrence).

Tests (`ModelNestedEnvTests.v`). FLIPS (the only verdict changes):

- `kidx_cap_copy_cap_rejected` (`mvp_copy_capb .. kidx_cap_block = false`) -> `kidx_cap_copy_cap_ok` (`= true`);
- `kidx_cap_rejected_cap` (`mvp_nested_cap_okb .. kidx_cap_block = false`) -> `kidx_cap_nested_cap_ok` (`= true`).

Unchanged: `kidx_cap_copy_rejected`, `kidx_cap_rejected` (closed mode, still rejected).

| Block | Shape | Verdicts |
|---|---|---|
| `kidx_cap_block` | `node (n : nat) (l : list (T n)) : T (S n)` | new: `kidx_cap_deps_strict_rejected`, `kidx_cap_deps_cap_ok`, `kidx_cap_env_ok` |
| `kidx_cap_succ_block` | `node (n : nat) (l : list (T (S n))) : T (S (S n))` | closed `kidx_cap_succ_rejected`; accepted `kidx_cap_succ_nested_cap_ok`, `kidx_cap_succ_env_ok` |
| `kidx_cap_two_block` | `node (n m : nat) (l : list (T n)) (l' : list (T m)) (t : T n) : T (S m)` (one copy, two occurrences, with G7a) | closed `kidx_cap_two_rejected`; accepted `kidx_cap_two_nested_cap_ok`, `kidx_cap_two_env_ok` |
| `kidx_cap_nonfixed_block` | `node (l0 : list (T 0)) (l : list (T l0)) : T 1` | rejected: `kidx_cap_nonfixed_deps_cap_rejected`, `kidx_cap_nonfixed_rejected`, `kidx_cap_nonfixed_rejected_cap` |
| `kidx_cap_app_block` | `node (n : nat) (l : list (T ((fun x => x) n))) : T (S n)` | `kidx_cap_app_deps_cap_ok`; rejected: `kidx_cap_app_copy_cap_rejected`, `kidx_cap_app_rejected`, `kidx_cap_app_rejected_cap`, `kidx_cap_app_env_rejected` |
| `kidx_cap_illtyped_block` | `node (m : list nat) (l : list (T m)) : T 1` | same five names with `illtyped` |
| `kidx_cap_lam_block` | `node (n : nat) (b : pfbox (fun _ : nat => T n)) : T (S n)` in `pfbox_env` (G7c) | same five names with `lam` |

Evaluated on `kidx_cap_block` (and the same on `succ`, `two`): `mvp_copy_okb` false, `mvp_copy_capb` true,
`mvp_deps_okb` false, `mvp_deps_capb` true, `mvp_copies_validb` (hence `mvp_caps_okb`) true,
`TauCorr.tau_block_okb` true, closed gate false, capture gate true, `mvp_env_okb` true. On `kidx_cap_lam_block`
`tau_block_okb` is false as well (garbage lowered key), so G7c starts from the copy check.

Probe10 after G7b-2: identical to the output after G7b-1 (no field of the typing block unlocked, as planned).
`Print Assumptions checked_sprop_consistency`: identical (27 IZFU `Z.*` parameters and the primitive
Int63/Float/String axioms). The three final theorems of `NestedEnvConsistency.v` are untouched; their statement
mentions `genv_checked`, whose discriminator changed without changing its value on blocks accepted before.

#### G7c design (2026-11-10; probe facts VALIDATED, implementation plan from reading the code, NOT built)

G7c is split in three stages. Only the first two are needed for the milestone target
`cbox (P : nat -> Type) := mk (i : nat) : P i -> cbox P`, `node (n : nat) (h : cbox (fun k => T n k)) : T (S n) 0`
(a single-binder lambda); the third is needed by the typing block (`fun Γ t T => typing Σ Γ t T`).

Facts established by a verdict probe (temporary `Eval` block in `ModelNestedEnvTests.v`, removed) on
`T : nat -> Type` (`kidx_block`) in `ctxbox_env`, `ctxbox (P : nat -> Type) (n : nat) := mk : P n -> ctxbox P n`:

| Block | `node` | copy_okb | copy_capb | deps strict | deps weak | copies_valid | tau_block | closed gate | cap gate |
|---|---|---|---|---|---|---|---|---|---|
| L0 | `(n : nat) (h : ctxbox (fun k => T 0) n) : T (S n)` | false | false | true | true | true | true | false | false |
| L1 | `(n : nat) (h : ctxbox (fun k => T k) n) : T (S n)` | false | false | true | true | true | true | false | false |
| L2 | `(n : nat) (h : ctxbox (fun _ => T n) n) : T (S n)` | false | false | false | true | true | true | false | false |

- The COMPILER is already right: key of L1 `(ctxbox, [], [fun k : nat => target.0 [tRel 0]; tRel 0])`, of L2
  `[fun _ : nat => target.0 [tRel 1]; tRel 0]` (inside the lambda the capture is `tRel 1`), and both compile to
  `node (n : nat) (h : ctxbox_T n) : T (S n)` with the copy `ctxbox_T : nat -> Type := mk (n : nat) (x : T n) :
  ctxbox_T n` (the β-reduct). No compiler change for G7c-1 (the (c') collection and `mvp_beta` suffice).
- `tau_block_okb` and `mvp_copies_validb` hold on the compiled targets; the weak dependency check holds. The ONLY
  failing check is `mvp_copy_capb`: `mvp_lam_arg_mb` asks `pars == mvp_params_at np (S m)` and an index-free
  body, and `mvp_beta_redb` asks the same of the reduct.
- `tau_nopib` (capture mode, v1 restriction of `tau_total`) refuses every function field into the block in the
  compiled target. Hence in the capture mode a lambda key is usable only when the β-redex argument of the
  container field is NOT Π-bound: a container parameter instantiated by a capture (`ctxbox`, accepted since
  G6b) or an earlier container field (B10, `pbox` / `cbox`). `pfbox (fun _ => T n)` (`kidx_cap_lam_block`,
  copy field `forall k, T n`) stays rejected by `tau_block_okb` even after G7c: lifting `tau_nopib` is a
  separate item (see "Possible follow-ups" of G6b).

G7c-1 (B1, single binder, capture mode only). Targets L0, L1, L2 above (to be added as tests with their
closed-mode rejections).

- Layer 0: none.
- Layer 1 (`NestedMvpTarget.v`). (a) `mvp_clam_arg_mb caps ui a p`: `a = tLambda na sA sS A (tSort b)
  (tInd ind u pars)` against `tProd na' sA sS A (tSort b)` with the conditions of `mvp_lam_arg_mb` on `A`
  (closed, universe-free, `mvp_check .. [] A (tSort sA)`, relevance, `sS == Sort.super b`), block name,
  `u == mvp_instance md`, `pars == mvp_params_at np (S #|caps|) ++ idx`, `bd.(ind_sort) == b`,
  `forallb mvp_cidx_arg_okb idx` and `mvp_inst_check (lookup_global D) mvp_mono_inst (md.(ind_params) ,,,
  nested_binders_context caps ,, vass na sA A) idx (rev (lift_context (S #|caps|) 0 bd.(ind_indices)))`.
  New LAST disjunct of `mvp_arg_capb` (`old || new`, keep the G7b-2 check as `mvp_arg_g7b2_capb`).
  (b) `mvp_beta_redb`, `tInd` case: `old || new` where `new` only fixes the shape (block name, instance,
  `firstn np pars == mvp_params_at np d`, body found, `ind_sort == s`); the index arguments of the reduct are
  NOT rechecked (see layer 2). `mvp_beta_redb_spine` is unaffected.
- Layer 2 (`NestedMvpCtorTyping.v`). (a) `copy_arg_src`: new branch, `type_Lambda` over the G7b-2 branch at the
  context `params ,,, Γc ,, vass na A` (`mvp_inst_check_sound`, `mvp_type_iind_src (vass na A :: Γc)`).
  (b) `mvp_beta_red_typed` (used once, at the β-field of a copy constructor, L2179) currently types the reduct
  from the boolean alone. Design R2 (recommended): type the indexed reduct by SUBSTITUTION, not by a second
  check: the lambda key argument is typed in `Σt ;;; params ,,, Γc`, so by inversion its body is typed under
  the binder; weaken to the copy context; the redex argument `x` has type `A` there (`mvp_beta_okb`: `x` is a
  variable whose entry in `mvp_beta_doms` is syntactically the closed `A`: a capture, or a Π-bound variable of
  the spine); conclude with the PCUIC substitution lemma. The lemma then needs the provenance of `t'`
  (`mvp_beta target X = Some t'`, `mvp_beta_okb .. X`, the key typing) instead of `mvp_beta_redb` alone.
  Fallback R1: run `mvp_inst_check` on the reduct's index arguments; it needs a context for the earlier copy
  fields, whose types mention the target and are not checkable against `lookup_global D`; rejected unless R2
  resists. FIRST THING TO VALIDATE in G7c-1: that the key arguments are available typed in `Σt` at the point
  of L2179 (the fixed, non-β copy fields are typed by substituting them), and the exact PCUIC lemma
  (`substitution` / `subst_typing` on the annotated syntax). No `subject_reduction` is used anywhere in
  setmodel and none should be needed.
- Layer 3 (closed mode): none; `mvp_lam_arg_okb` is unchanged, the closed gate rejects L0-L2 (`mvp_copy_okb`).
- Layer 4 (`ModelNestedTauSource.v`): `tau_lam_arg` gets `container_args npars (S m) ++ idx` (no condition on
  `idx`); in `tau_arg_mem` the lam case uses `tau_idirect_small (scons x Ecap) (S m) j body idx` instead of
  `tau_direct_small`; one new case in `tau_args_of_capb`. The β correspondence of the copy fields
  (`tau_ifield_certb`: `Some tt == mvp_beta tg (tau_spec q tc)`, `ModelNestedTauCert.v`, and the semantic
  β-lemma `ModelNestedTauCorr.v` L341) is stated for an arbitrary lambda body and uses `mvp_beta_okb` only, so
  it should not change (to be confirmed by the build).
- Restrictions of G7c-1 (all on blocks rejected today): capture mode only; one binder; `A` closed; the body is
  the block at the uniform parameters and at index arguments in the `mvp_infer` fragment over
  `params ,,, captures ,, k`; the redex argument is a capture or Π-bound (the latter then dies on `tau_nopib`).

G7c-2 (B10). The redex argument is an earlier FIELD of the container constructor (`pbox`, `cbox`:
`mk (i : nat) : P i -> cbox P`), and lambda keys of indexed containers (`mvp_cmd_index_freeb`). Today
`mvp_beta_doms cd q := repeat (tRel 0) q ++ cd` gives the `q` earlier container fields a dummy domain, so such
a redex is refused. Plan: replace the dummies by the key-specialised types of the earlier FIXED container
fields (as far as they are closed after specialisation), keep the dummy for the others (`old || new` per
entry); typing by R2 unchanged (the copy context has the field at that type); the semantic β-lemma
(`mvp_beta_doms_nth` discriminates the dummy case) must be fed the field values. Expected flip:
`pbox_lam_rejected_cap` (to check: the closed-mode `pbox_lam` tests share `mvp_beta_doms` with `cd = []`,
where the function returns `[]`; decide whether the closed mode follows). The milestone target `cbox` block
needs G7c-1 + G7c-2.

G7c-3 (multi-binder lambda keys). `mvp_beta` (compiler) recognises ONE application of ONE lambda over a `tInd`.
A key `fun k1 .. kn => T ..` needs the full application spine, i.e. a COMPILER change in `mvp_beta` /
`mvp_beta_okb`, with an invariance lemma (the new function agrees with the old one where the old one returns
`Some`; where it newly returns `Some`, the unreduced field made the block rejected before). Which check
rejects such blocks today has not been determined: if none does, the stop rule applies.

#### G7c-1 DONE (2026-11-10)

Single-binder lambda key arguments whose body is the block at INDEX arguments over the captures and the lambda
binder, in the capture mode. No compiler change. Targets `ctxbox (fun k => T k) n`, `ctxbox (fun k => T 0) n`,
`ctxbox (fun _ => T n) n`, `ctxbox (fun k => T (S k)) n` are accepted (`ctxbox_env`).

DEVIATION from the design above, layers 1 (b) / 2 (b) (made under the stop-rule exemption: it only affects
blocks rejected before, and is cheap to widen). The risky point of layer 2 was validated first and the pure
form of R2 does NOT go through: a β-field of a copy constructor is always a LATE field (`hgb`: no β before the
lead), and at a late field `copy_fields_typed` has no typing of the unreduced field `X` in the copy context
(the context is `Ξ' ++ subst_context .. (firstn g A)`, not the substituted field context, so `copy_lead` does
not apply, and transferring from the uncompiled context would need strengthening). So "invert the typing of
`X`" is not available, and the provenance of the lambda inside `X` cannot be read off `mvp_beta_redb` on the
reduct. Instead of widening `mvp_beta_redb` (design (b)), the provenance is established by a decidable CHECK on
the unreduced field, and the reduct is then typed by substitution exactly as R2 intended:

- `mvp_beta_clamb caps ui cands d X s` (new, `NestedMvpTarget.v`, section `BetaChecks`) walks the Π-spine of
  `X` with the same conditions on the domains as `mvp_beta_redb` and, at the leaf `tApp .. lam x`, asks that
  `lam` is SYNTACTICALLY `lift0 (d - #|caps|) a` for a key argument `a` of the occurrence (`cands` = the key
  arguments paired with the container parameters) which passes `mvp_clam_arg_mb` and whose codomain sort is
  the field sort (`mvp_lam_sortb`). `mvp_beta_alt caps k cmd q X s` instantiates it at
  `combine k.2 (rev cmd.(ind_params))` and depth `#|caps| + q`.
- The field check is `mvp_beta_okb .. X && (mvp_beta_redb (m + q) t' s || alt q X s)`: `old || new`.
  `mvp_beta_fieldb`, `mvp_beta_fieldsb`, `mvp_beta_key_okb` take the alternative as a new FIRST parameter
  `alt : nat -> term -> sort -> bool`; the closed gate passes `mvp_beta_noalt` (constantly false, so the closed
  check is literally the old one), the capture gate passes `mvp_beta_alt`. Widening lemmas
  `mvp_beta_fieldb_of_old`, `mvp_beta_fieldsb_of_old`, `mvp_beta_key_okb_of_old`; `mvp_beta_fieldb_some_old`
  recovers the old conjunction for `mvp_beta_noalt`.
- `mvp_beta_redb` and `mvp_beta_red_typed` are UNTOUCHED. The index arguments of the reduct are not rechecked.
- Typing (`copy_beta_clam_typed`): the body of the key lambda is typed in `Σt ;;; params ,,, Γc ,, k : A`
  (from `mvp_clam_arg_mb`), weakened by the copy fields `Ξ` under the binder, and the redex argument, a
  variable by `mvp_beta_okb` whose `mvp_beta_doms` entry is the closed `A`, is substituted with the PCUIC lemma
  `substitution0`. No `subject_reduction`, no inversion of an application.

Why the syntactic lift is the right provenance: in the copy constructor the container parameters are replaced
by the key arguments lifted over the copy fields, so the head of the redex of a specialised field IS
`lift0 q a` (with `d - #|caps| = q`). A lambda that is not literally a key argument (for instance one written
in the container's own field type) is not covered by the alternative and falls back to the old check.

| Layer | File | What |
|---|---|---|
| 0 compiler | none | |
| 1 checks | `NestedMvpTarget.v` | `mvp_clam_arg_mb` (+ `_inv`, `_rel`), new LAST disjunct of `mvp_arg_capb`; `mvp_arg_g7b2_capb`, `mvp_arg_capb_of_g7b2`; `mvp_lam_sortb`, `mvp_beta_clamb`, `mvp_beta_alt`, `mvp_beta_noalt`; `alt` parameter of `mvp_beta_fieldb` / `mvp_beta_fieldsb` / `mvp_beta_key_okb` with the `_of_old` lemmas; `mvp_beta_fieldb_some` (now `okb /\ (redb \|\| alt)`), `mvp_beta_fieldb_some_old`; gates: closed `mvp_beta_noalt`, capture `mvp_beta_alt` |
| 2 typing | `NestedMvpCtorTyping.v` | `copy_closed_0`, `copy_iind_src` (the index-instance typing of the G7b-2 branch, factored over an arbitrary context extension), `copy_clam_src`, `copy_clam_tgt`, new first branch of `copy_arg_src` (`type_Lambda` + `type_Conv` as the old lam branch); `copy_existsb_sig`, `copy_beta_doms_inv`, `copy_beta_clam_typed`; hypothesis `hbeta` of `copy_fields_typed` now gives `mvp_beta_okb /\ (redb \|\| alt)`; `copy_ncc_typed`, `copy_ncc_indices`, `mvp_copy_hyps` on `mvp_beta_alt` |
| 3 closed mode | `ModelNestedMvpCorr.v` | threading only (`mvp_beta_noalt`, `mvp_beta_fieldb_some_old`) |
| 4 capture mode | `ModelNestedTauSource.v`, `ModelNestedTauCert.v` | `tau_lam_arg` with `container_args npars (S m) ++ idx` (no condition on `idx`); lam case of `tau_arg_mem` by `tau_idirect_small (scons x Ecap) (S m)`; new case of `tau_args_of_capb` (the old lam case gives `idx = []`); `ModelNestedTauCert.v` threads `alt` and still uses only the `mvp_beta_okb` half; `tau_ifield_certb` and the semantic β-lemma of `ModelNestedTauCorr.v` unchanged, as expected |
| gate | `ModelNestedEnv.v` | no edit (the gate calls `mvp_copy_capb`) |

`mvp_clam_arg_mb caps ui a p`: `a = tLambda na sA (Sort.super b) A (tSort b) (tInd ind u pars)` against the
container parameter type `tProd na' sA (Sort.super b) A (tSort b)` (after `ui`), with the conditions of
`mvp_lam_arg_mb` on `A` (closed, universe-free, `mvp_check .. [] A (tSort sA)`, relevance), the block name,
`u == mvp_instance md`, `ind_sort == b`, and, with `idx := skipn np pars`,
`pars == mvp_params_at np (S #|caps|) ++ idx`, `forallb mvp_cidx_arg_okb idx`,
`mvp_inst_check (lookup_global D) mvp_mono_inst (params ,,, nested_binders_context caps ,, vass na sA A) idx
(rev (lift_context (S #|caps|) 0 bd.(ind_indices)))`. For an index-free body it accepts what `mvp_lam_arg_mb`
accepts (`idx = []`); the old disjunct is kept anyway.

Changed checks, all `old || new`: `mvp_arg_capb` (`mvp_arg_capb_of_g7b2`); the β-field check of the capture
gate (`mvp_beta_key_okb_of_old`). The closed gate is unchanged (`mvp_arg_okb` untouched, `mvp_beta_noalt`), so
`genv_checked` is unchanged on every block accepted before, and so is every compiled target (no compiler
edit). The three final theorems of `NestedEnvConsistency.v` are untouched.

Restrictions of G7c-1 (decidable, all on blocks rejected before G7c-1):

1. Capture mode only (`kidx_clam_*_copy_rejected`, `kidx_clam_*_rejected`: the closed gate rejects all four
   accepted targets).
2. ONE binder, of a closed, universe-free, block-free type `A` in the `mvp_check` fragment; the container
   parameter has exactly the type `A -> Type_b` and `b` is the sort of the block body (multi-binder: G7c-3).
3. The body is the block itself at the uniform parameters, monomorphic instance, and at index arguments that
   are universe-free and pass `mvp_inst_check` over `params ,,, captures ,, k`: they lie in the `mvp_infer`
   fragment (`kidx_clam_app_block`) and are well typed (`kidx_clam_illtyped_block`). Constructor applications
   are in the fragment (`kidx_clam_succ_block`).
4. The β-redex of the specialised container field must have the key lambda itself as its head (syntactic
   test, see above) and a VARIABLE as argument whose domain entry is the closed `A` (`mvp_beta_okb`, unchanged):
   a capture, or a Π-bound variable of the field's spine. A Π-bound redex argument passes the copy check and
   is then refused by `tau_nopib` (function field into the block): `kidx_lam_block`, `kidx_cap_lam_block`
   (`pfbox`). A redex argument bound by an earlier container field is G7c-2 (B10).
5. Unchanged: captured field types closed, capture sorts, `mvp_caps_okb`, weak dependency check
   (`kidx_clam_cap_deps_rejected` shows the strict one fails on `fun _ => T n`).

Tests (`ModelNestedEnvTests.v`). GATE FLIPS on existing tests: NONE. Two existing tests of the INTERMEDIATE
copy check flip, exactly the new feature (a lambda key over the block at indices now passes `mvp_copy_capb`);
their blocks stay rejected at both gates and at `mvp_env_okb`, now pinned on `tau_block_okb`:

- `kidx_cap_lam_copy_cap_rejected` (`mvp_copy_capb pfbox_env .. kidx_cap_lam_block = false`)
  -> `kidx_cap_lam_copy_cap_ok` (`= true`); unchanged `kidx_cap_lam_deps_cap_ok`, `kidx_cap_lam_rejected`,
  `kidx_cap_lam_rejected_cap`, `kidx_cap_lam_env_rejected`; new `kidx_cap_lam_tau_rejected`.
- `kidx_lam_copy_cap_rejected` (`mvp_copy_capb pfbox_env .. kidx_lam_block = false`) -> `kidx_lam_copy_cap_ok`
  (`= true`); unchanged `kidx_lam_copy_rejected`, `kidx_lam_rejected`, `kidx_lam_rejected_cap`; new
  `kidx_lam_tau_rejected`.

New blocks, all in `ctxbox_env` over `kidx_block` (`T : nat -> Type`), built with `kidx_clam`, `kidx_ctxbox`,
`kidx_clam_node`:

| Block | Shape | Verdicts |
|---|---|---|
| `kidx_clam_var_block` | `node (n : nat) (h : ctxbox (fun k => T k) n) : T (S n)` | accepted: `kidx_clam_var_copy_cap_ok`, `kidx_clam_var_nested_cap_ok`, `kidx_clam_var_env_ok`, `kidx_clam_var_key_caps` (one capture); closed mode `kidx_clam_var_copy_rejected`, `kidx_clam_var_rejected` |
| `kidx_clam_const_block` | `.. ctxbox (fun k => T 0) n ..` | same five names with `const` |
| `kidx_clam_cap_block` | `.. ctxbox (fun _ => T n) n ..` | same five names with `cap`, and `kidx_clam_cap_deps_rejected` (strict dependency check) |
| `kidx_clam_succ_block` | `node (n : nat) (h : ctxbox (fun k => T (S k)) n) (t : T n) : T (S (S n))` | same five names with `succ` |
| `kidx_clam_app_block` | index argument `(fun x => x) k` | rejected: `kidx_clam_app_copy_cap_rejected`, `kidx_clam_app_rejected_cap`, `kidx_clam_app_env_rejected` |
| `kidx_clam_illtyped_block` | body `T nat` | same three names with `illtyped` |
| `kidx_clam_pi_block` | `node (f : forall m : nat, ctxbox (fun k => T k) m) : T 1` | rejected: `kidx_clam_pi_tau_rejected`, `kidx_clam_pi_rejected`, `kidx_clam_pi_rejected_cap`, `kidx_clam_pi_env_rejected` |
| `kidx_clam_redex_block` | `node (n : nat) (h : ctxbox (fun k => T k) (S n)) : T (S n)` | same four names with `redex` |

Evaluated (`mvp_copy_okb`, `mvp_copy_capb`, `mvp_deps_okb`, `mvp_deps_capb`, `tau_block_okb`, closed gate,
capture gate, `mvp_env_okb`): var, const, succ `(F,T,T,T,T,F,T,T)`; cap `(F,T,F,T,T,F,T,T)`; app, illtyped
`(F,F,T,T,T,F,F,F)`; pi, redex `(T,T,T,T,F,F,F,F)`; `kidx_cap_lam_block` `(F,T,F,T,F,F,F,F)`; `kidx_lam_block`
`(F,T,T,T,F,F,F,F)`; `ptree_lam_block` (`pbox_env`, B10) `(F,F,T,T,T,F,F,F)`, unchanged; `ctxtree_block`
unchanged. On the `pi` and `redex` blocks the occurrence is not collected as a key at all (`mvp_keys = []`: it sits under
a Π, respectively its parameter argument `S n` is not a bare variable), so the copy checks hold vacuously and the
uncompiled field is refused by `tau_block_okb` and by the closed gate; this was already so before G7c-1. Note
that in the accepted targets the redex argument is the container PARAMETER `n` of `ctxbox`, instantiated by the
key argument `tRel 0` (a capture): that half of B10 needs nothing more.

Probe10 after G7c-1: identical to the output after G7b-2 (no field of the typing block unlocked; the typing
block needs G7c-2/3 first). `Print Assumptions checked_sprop_consistency`: identical (27 IZFU `Z.*` parameters
and the primitive Int63/Float/String axioms).

#### G7c-2 design (2026-11-10, after G7c-1; from reading the code, NOT built, no probe run)

Split in two sub-stages. G7c-2a: the β-redex argument is an earlier FIELD of the container constructor
(`pbox (P : nat -> Type) := mk (i : nat) : P i -> pbox P`; with G7c-1 this gives the milestone target
`node (n : nat) (h : cbox (fun k => T n k)) : T (S n) 0`). G7c-2b: lambda keys of INDEXED containers, blocked
today by the conjunct `mvp_cmd_index_freeb cmd || no β-field` of `mvp_beta_key_okb`; the reason for that
conjunct has not been investigated yet (do it before designing 2b; `All_local_env`-like containers of the
typing block need it). The other half of B10, a redex argument that is a container PARAMETER instantiated by a
bare capture, already works (G7c-1 targets on `ctxbox`).

G7c-2a, facts. `mvp_beta_okb aok xok doms X` tests at its leaf `aok A && (nth_error doms i == Some A || xok x A)`
with `aok = mvp_wf 0`, and `mvp_wf 0 (tRel 0) = false`: the dummy entries `tRel 0` that
`mvp_beta_doms cd q := repeat (tRel 0) q ++ cd` gives to the `q` earlier container fields never match, and
`mvp_beta_okb` is MONOTONE in `doms` (replacing dummies by closed types only adds acceptances). Also
`mvp_beta_doms [] q = []`: without captures there are no domains at all, in the capture mode too (`pbox_lam`).

Plan, per layer:

- Layer 1 (`NestedMvpTarget.v`). Entry of an earlier container field `dc` at depth `q`, purely syntactic:
  `mvp_beta_fdom k q dc := let X := mvp_beta_spec k q dc.(decl_type) in
   if no_ind_occ k.1.1 dc.(decl_type) && negb (β-field) && closedn 0 X then X else tRel 0`.
  Thread an accumulator `fd : option (list term)` through `mvp_beta_fieldb` / `mvp_beta_fieldsb` /
  `mvp_beta_key_okb`: `None` = the old domains `mvp_beta_doms cd q` (closed gate, literally unchanged),
  `Some l` = domains `l ++ cd`, next `Some (mvp_beta_fdom k q dc :: l)`; the capture gate starts at `Some []`.
  Lemmas: monotonicity of `mvp_beta_okb` in `doms` (induction on `X`), hence `old -> new` for the capture gate
  (`mvp_beta_key_okb_of_old`-style); `mvp_beta_fieldsb_spec` must expose the accumulated list at a field
  (closed form `mvp_beta_fdoms k Ξ1`).
- Layer 2 (`NestedMvpCtorTyping.v`). `copy_fields_typed` is an induction with the invariants `hinv1`, `hinv2`
  on the copy context `Ξc`; each step pushes `vass d.(decl_name) d.(decl_sort)@[ui] t` where for a fixed field
  `t = mvp_beta_or target X`, i.e. `X` itself when the field is not a β-field. Add a third invariant: for every
  earlier field `d0` at position `i` of `rev Ξ1` with `no_ind_occ C d0.(decl_type)` and no β, the `i`-th entry
  of `Ξc` has type `subst (rev k.2) (#|Ξ1| - S i) d0.(decl_type)@[ui]`. `copy_beta_doms_inv` then covers
  `i < q` (the entry is closed, so `lift0 (S i) A = A` for `type_Rel`); `hbeta` is stated with the new domains.
  `copy_beta_clam_typed` and `mvp_beta_red_typed` are already generic in `doms` / do not use them.
- Layer 3 (closed mode): none (`None` accumulator; `ModelGenericBlockRealization.v` L1121 keeps `doms = []`).
- Layer 4 (capture mode), the crux. `tfields_corr` (`ModelNestedTauCopy.v` L131) quantifies over ARBITRARY
  field values (`forall a a', tfield_link .. a a' -> ..`), while the β-lemma `tau_spec_beta`
  (`ModelNestedTauCorr.v` L339, via `GR.interp_mvp_beta`) needs the value of the earlier field to be a member of
  the lambda's domain. Both consumers of `tfields_corr` have that membership at hand when the container field is
  `ik_fixed` (forward: it is the field's own `iblock_field` goal, to be proved before the link is asserted;
  backward: it is the hypothesis `ff`). So: (i) `tfield_link` takes `Ec` and gains, when the container side is
  `ik_fixed`, the conjunct `a' ∈ interp g wc Ec tc`; (ii) `tau_ienv_rel` (L302) takes the accumulated list `fd`
  and gains `forall i B, nth_error fd i = Some B -> mvp_wf 0 B = true -> Ec i ∈ interp g' wt (tau_mix q Ec Et) B`
  (moved across environments by `interp_closed0_mem` + `GR.mvp_wf_wfm`); (iii) `tau_ienv_rel_scons` establishes
  the new entry from the link, `no_ind_occ_fixed` (`ModelNestedTauSource.v` L303) and `tau_ifixed_corr` (its
  hypothesis `tau_free tg (q + npars) tc` is the fixed case of `tau_ifield_certb`); (iv) `tau_ifield_certb` /
  `tau_ifields_certb` take the accumulator and use the domains `fd ++ rev capTs`; the `i < q` case of
  `tau_spec_beta` uses (ii) instead of discriminating the dummy; (v) `ModelNestedTauCert.v` derives the
  certificate from `mvp_beta_fieldsb` with the same syntactic entries (`tau_spec q tc = mvp_beta_spec k q tc`).
- Tests: expected flips `pbox_lam_rejected_cap` (`ptree_lam_block` in `pbox_env`: today only `mvp_copy_capb`
  fails, `tau_block_okb` is true) and whatever intermediate test pins its copy check; new accepted
  `pbox (fun k => T k)`, `pbox (fun _ => T n)` over `kidx_block`; rejected: closed mode (`pbox_lam_rejected`
  stays), a redex argument bound by a non-fixed or non-closed-typed earlier field, a domain mismatch.
- Restrictions of G7c-2a (all on blocks rejected today): capture mode only; the earlier field is a fixed,
  non-β field whose key-specialised type is closed and syntactically the lambda's domain.
- Risk: layer 4 (i) changes a definition used by both transport directions; if the forward direction cannot
  produce the membership before the link (order of the proof in `tfields_transport_fwd`, L180), fall back to
  carrying the membership only in the backward direction and proving the forward β-equation from the target
  side (`tau_field` of a fixed target field gives `a ∈ interp .. tt`).

G7c-3 determination (by reading, to be confirmed by a verdict probe before any compiler edit). A multi-binder
lambda key over the block is rejected today by the COPY CHECK in both modes: no disjunct of `mvp_arg_okb` /
`mvp_arg_capb` accepts it (`mvp_lam_arg_mb` / `mvp_clam_arg_mb` want the body to be literally `tInd`;
`mvp_closed_arg_okb` runs `mvp_check` against `lookup_global D`, where the block is not declared; the direct
disjuncts want `tInd`, the capture one `tRel`). If the occurrence is not collected as a key at all, the
uncompiled field is refused by `tau_block_okb` and by the closed gate (as `kidx_clam_pi_block`). And `mvp_beta`
only fires on a lambda whose body is `tInd` of the TARGET, which can only come from a key argument (containers
live in `D`, which does not mention the target). So a widened `mvp_beta` agrees with the old one on every
accepted block, and the stop rule is NOT expected to apply; G7c-3 still needs the invariance lemma
(new `mvp_beta` = old `mvp_beta` under the copy check of blocks accepted before).

#### G7c-2a DONE (2026-11-10)

B10, first half: a β-redex argument that is an earlier FIELD of the container constructor, capture mode only.
`pbox (P : nat -> Type) := pb (n : nat) (p : P n)` used as `node (b : pbox (fun _ => Tree))` is accepted by
the capture gate (approved flip `pbox_lam_rejected_cap`); with G7c-1 also `pbox (fun k => T k)` and
`pbox (fun _ => T n)` over an indexed block. The design of "G7c-2 design" was validated by the build, with the
simplifications listed under "Deviations". The closed gate is literally unchanged (accumulator `None`).

Per layer:

- Layer 1 (`NestedMvpTarget.v`, section `BetaChecks`). `mvp_fdom kc t X := if no_ind_occ kc t && (mvp_beta
  target X is None) then X else tRel 0` and `mvp_beta_fdom k q dc := mvp_fdom k.1.1 dc.type (mvp_beta_spec k q
  dc.type)`: the domain entry of an earlier container field, its key-specialised type when the field is fixed
  and not a β-field, the dummy `tRel 0` otherwise. `mvp_beta_fdoms fd cd q := match fd with None =>
  mvp_beta_doms cd q | Some l => l ++ cd end`. `mvp_beta_fieldb`, `mvp_beta_fieldsb`, `mvp_beta_key_okb` take
  the accumulator `fd : option (list term)` right after `alt`; the recursion continues with
  `option_map (cons (mvp_beta_fdom k q dc)) fd`. The three closed call sites pass `None` (the old domains,
  definitionally the old check), the two capture call sites pass `Some []`. New lemmas: `mvp_beta_okb_mono`
  (monotone in `doms` on entries passing `aok`), `mvp_beta_doms_nth` (moved here from `ModelNestedTauCorr.v`),
  `mvp_beta_fdoms_of_none`, `mvp_beta_fieldb_of_none`, `mvp_beta_fieldsb_of_none`, `mvp_beta_key_okb_of_none`
  (`None -> Some []`: nothing accepted before is lost, used by `mvp_copy_okb_capb`), the closed form
  `mvp_beta_fdl k q Ξ l` of the accumulator with `mvp_beta_fdl_snoc`, `mvp_beta_fdl_length`;
  `mvp_beta_fieldsb_spec` now exposes `option_map (mvp_beta_fdl k q Ξ1) fd` at a field.
- Layer 2 (`NestedMvpCtorTyping.v`). `copy_beta_doms_inv` is replaced by `copy_beta_fdoms_inv Ξ l` (domains
  `l ++ mvp_cap_doms caps` against the context `Ξ ++ Γc`). `copy_fields_typed` has a third invariant on the
  copy context: every closed entry of `mvp_beta_fdl target k 0 Ξ1 []` is the type of the declaration of `Ξc` at
  the same position (`hinv3'` re-establishes it: a fixed non-β field is pushed with exactly its specialised
  type, every other field has the non-closed dummy); `hbeta` is stated with the new domains. Callers
  (`copy_ncc_typed`, `copy_ncc_indices`, `mvp_copy_hyps`) pass `Some []`.
- Layer 3 (closed mode, `ModelNestedMvpCorr.v`): only `None` threaded.
- Layer 4 (capture mode). `ModelNestedTauCopy.v`: `tfield_link q Ec tc tt a a'` takes the container
  environment and, when the container field is `ik_fixed`, is the conjunction of `a' ∈ interp g wc Ec tc` and
  the old link; `tfields_transport_fwd` proves the field goal before the link, `tfields_transport_bwd` gets the
  membership from its hypothesis. The feared risk did not materialise. `ModelNestedTauCorr.v`:
  `no_ind_occ_fixed` moved here from `ModelNestedTauSource.v`; `tau_fdom q tc := mvp_fdom tg kc tc (tau_spec q
  tc)`; `tau_ifield_certb` / `tau_ifields_certb` take the accumulator `fd : list term` (domains
  `fd ++ rev capTs`, start `[]`); `tau_fd_inv fd Ec` (every `mvp_wf 0` entry of `fd` is inhabited by the
  corresponding container field value) is threaded beside `tau_ienv_rel` with `#|fd| = q`; `tau_fd_inv_scons`
  (from the link membership, `no_ind_occ_fixed`, `tau_ifixed_corr`, `interp_closed`); `tau_spec_beta` uses it for
  `i < q`. `ModelNestedTauCert.v`: `tau_copy_ifield_certb` / `tau_copy_ifields_certb` thread `fd` in parallel to
  `mvp_beta_fieldsb .. (Some fd) ..` (`mvp_beta_fdom` and `tau_fdom` are the same term).

Deviations from the design (all on the side of fewer checks, none affects a block accepted before): (1) no
`closedn 0` test in the entry: the leaf of `mvp_beta_okb` already asks `aok A = mvp_wf 0 A` for the matched
domain, which is all the proofs use; (2) the semantic invariant is a separate predicate `tau_fd_inv` instead of
a field of `tau_ienv_rel`, stated in the junk environment (closed entries are environment independent).

Restrictions of G7c-2a (decidable, all on blocks rejected before): capture mode only; the redex argument is
`tRel i` naming an earlier field of the container constructor that is fixed (no occurrence of the container),
not itself a β-field, and whose key-specialised type is syntactically the (closed, `mvp_wf 0`) domain of the
lambda. A redex argument that is not a variable, or is bound by a product of the field, stays rejected
(`kidx_clam_redex_block`, `kidx_clam_pi_block`).

Tests (`ModelNestedEnvTests.v`). Flip, exactly the feature: `pbox_lam_rejected_cap` (false) is now
`pbox_lam_nested_cap_ok` (true); `pbox_copy_rejected` and `pbox_lam_rejected` (closed mode) are unchanged. No
other existing verdict changed. New accepted (capture gate; closed mode pinned rejected), for `nm` in
`kidx_pbox_var` (`pbox (fun k => T k)`), `kidx_pbox_cap` (`pbox (fun _ => T n)`), `pbox2_lam` (two β-fields,
redex argument at de Bruijn index 1 with a dummy entry in between): `nm_copy_cap_ok`, `nm_copy_rejected`,
`nm_rejected`, `nm_nested_cap_ok`, `nm_env_ok`; plus `pbox_lam_copy_cap_ok`, `pbox_lam_env_ok`,
`pbox2_container_env_ok`, `kidx_pbox_cap_deps_rejected` (strict dependency check fails, the weak one passes).
New rejected, pinning the restrictions, for `nm` in `pboxd_lam` (earlier field of another type, `list nat`),
`pboxr_lam` (earlier field recursive in the container), `pboxb_lam` (earlier field is a β-field):
`nm_copy_cap_rejected`, `nm_rejected`, `nm_rejected_cap`, `nm_env_rejected`; plus `pboxd_container_env_ok`,
`pboxb_container_env_ok` (the `pboxr` container environment itself is not accepted by `mvp_env_okb`).
Verdict tuples (copy_okb, copy_capb, deps_okb, deps_capb, tau_block_okb, closed gate, capture gate, env_okb):
`ptree_lam_block` (F,T,T,T,T,F,T,T) [before (F,F,T,T,T,F,F,F)]; `kidx_pbox_var` (F,T,T,T,T,F,T,T);
`kidx_pbox_cap` (F,T,F,T,T,F,T,T); `pbox2_lam` (F,T,T,T,T,F,T,T); `pboxd`/`pboxr`/`pboxb` (F,F,T,T,T,F,F,F).

Probe10 (typing block): identical to G7c-1, no field of the `typing` block unlocks (its β-containers are
indexed: G7c-2b). `Print Assumptions checked_sprop_consistency`: identical (27 IZFU `Z.*` parameters, primitive
Int63/Float/String axioms).

Finding for G7c-2b (why `mvp_beta_key_okb` asks `mvp_cmd_index_freeb cmd || no β-field`). The only consumers
of that conjunct are `copy_ncc_typed` and `copy_ncc_indices` (`NestedMvpCtorTyping.v`). The copy typing uses
the lead length `g = mvp_blead k 0 A` (fields before the first non-fixed OR β field: a β-field changes type in
the copy, so later declarations are re-typed rather than transported), while the lead checks of indexed
containers (`mvp_copy_lead_okb`, `NestedMvpILead.v`: indices of recursive fields and of the result mention
only parameters and leading fields and are re-checked by `mvp_inst_check` in `params ,,, leading fields`) are
computed for `mvp_lead C A` (fields before the first non-fixed field). Without β-fields the two leads agree
(`mvp_blead_no_beta`); for index-free containers the lead checks are trivial. Nothing else (no semantic layer)
uses the conjunct.

#### G7c-2b DONE (2026-11-10): lambda keys of indexed containers (capture mode)

Why `mvp_beta_key_okb` asked `mvp_cmd_index_freeb cmd || no β-field`: only for the TYPING of the copy
(`copy_ncc_typed`, `copy_ncc_indices` in `NestedMvpCtorTyping.v`); no semantic layer uses the conjunct. Those
proofs cut the leading fields at the β-lead `mvp_blead` (fields before the first non-fixed or β-field), while
the lead checks of `mvp_copy_lead_okb` (`NestedMvpILead.v`: indices of recursive fields and of the result avoid
the non-leading fields and instantiate the index telescope over `params ,,, leading fields`) are stated at
`mvp_lead` (fields before the first field mentioning the container). Without β-field the two agree
(`mvp_blead_no_beta`); with a β-field the proof only went through when there is no index at all.

Design (implemented as designed, no deviation):
- `NestedMvpILead.v`: `mvp_lead_ctorb_at g bc c`, the body of `mvp_copy_lead_ctorb` at an arbitrary lead length
  `g` (`mvp_lead_ctorb_at_lead`: at `g = mvp_lead` it is `mvp_copy_lead_ctorb` by `reflexivity`), with
  `mvp_lead_ctorb_at_spec`.
- `NestedMvpTarget.v`: `mvp_blead_okb k cmd` (that check at `g = mvp_blead k 0 (rev args)` for every constructor);
  `mvp_beta_idx_okb fd k cmd := mvp_cmd_index_freeb cmd || mvp_ctors_allb cmd (mvp_no_betab k 0) ||
  match fd with Some _ => mvp_blead_okb k cmd | None => false end` replaces the second conjunct of
  `mvp_beta_key_okb`. The closed gate passes `fd = None`: `mvp_beta_idx_okb_none` shows it is the old conjunct
  (`orb_false_r`); the capture gate is `old || new` (`mvp_beta_idx_okb_of_none`, used by
  `mvp_beta_key_okb_of_none`).
- `NestedMvpCtorTyping.v`: in both proofs the branch `mvp_cmd_index_freeb cmd = false` splits by `orP`: the old
  no-β case, or the new check, which gives the two lead facts at `g = mvp_blead` directly.
- No other file changed: the semantic layers (`ModelNestedMvpCorr.v`, `ModelNestedTauCert.v`,
  `ModelNestedTauCorr.v`) only use the first conjunct; the index certificates of the copies are generic.

New restriction (decidable, only on blocks rejected before): for a lambda key of an indexed container, the
indices of recursive fields and of the result may mention only the fields BEFORE the first β-field
(`mvp_blead_okb`). Cheap to widen later only if the copy typing is reorganised around a longer lead.

Tests (`ModelNestedEnvTests.v`), no existing verdict changed (no flip in this stage). Container
`pall (P : nat -> Type0) : nat -> Type0 := pall0 : pall P 0 | pallS (n : nat) (p : P n) (r : pall P n) : pall P (S n)`.
- accepted in capture mode, rejected in closed mode: `pall_lam_*` (`Tree := leaf | node (n : nat)
  (b : pall (fun _ => Tree) n)`), `kidx_pall_*` (`node (n : nat) (b : pall (fun k => T k) n) : T (S n)`):
  `_copy_cap_ok`, `_copy_rejected`, `_rejected`, `_nested_cap_ok`, `_env_ok`; `pall_container_env_ok`.
- rejected pins: `pallbad_lam_*` (index of a recursive field is a field after the β-field), `pallres_lam_*`
  (index of the result is a field after the β-field): `_copy_cap_rejected`, `_rejected`, `_rejected_cap`,
  `_env_rejected`; `pallbad_container_env_ok`, `pallres_container_env_ok`.
Probe verdicts (copy_okb, copy_capb, closed gate, capture gate, env with block, env of container):
`pall` (F,T,F,T,T,T); `kidx_pall` (F,T,F,T,T,T); `pallbad` (F,F,F,F,F,T); `pallres` (F,F,F,F,F,T).
Probe10 and `Print Assumptions checked_sprop_consistency` identical to G7c-2a: no typing-block field unlocks.

#### G7c-3 probe (2026-11-10): determination NOT confirmed as stated, STOPPED for a decision

Verdict probe on `p2box (P : nat -> nat -> Type0) := pb2x (n m : nat) (p : P n m)` and
`pf2box (P : nat -> nat -> Type0) := pf2x (f : forall n m, P n m)`, each used as
`Tree := leaf | node (b : c (fun _ _ : nat => Tree))`:
(copy_okb, copy_capb, closed gate, capture gate, env with block, env of container) = (T,T,F,F,F,T) for both.
Per conjunct of the gates (`ModelNestedEnv.v`): everything is true EXCEPT `mvp_fields_okb`.
So multi-binder lambda keys ARE rejected today in both modes, but NOT by the copy check: the lambda is not
recognised as a key argument at all (the recognisers of `NestedMvpTarget.v`, matches at the
`tLambda na sA sS A (tSort b) (tInd ind u pars), tProd ..` clauses and their inversion lemmas, want one
binder whose codomain is literally a sort), so `mvp_iocc` fails, NO copy is made, the copy checks hold
vacuously, the compiled target keeps the field `p2box (fun _ _ => ..)`, and `mvp_fields_okb` refuses it. This
is the second alternative foreseen in the "G7c-3 determination" paragraph. Pinned by `p2box_lam_*`,
`pf2box_lam_*` (`_fields_rejected`, `_copy_vacuous`, `_rejected`, `_rejected_cap`, `_env_rejected`,
`_container_env_ok`).

Consequence: G7c-3 is not "a compiler change in `mvp_beta` with an invariance lemma". Widening `mvp_beta`
alone changes nothing observable (no key is collected, so no copy has a β-field with a two-binder lambda).
Multi-binder support needs, in this order: (1) key-argument recognition of a lambda telescope (closed and
capture recognisers `mvp_lam_arg_mb` / `mvp_clam_arg_mb`, the parameter-type test `A -> Type_b` generalised to
`A1 -> .. -> An -> Type_b`, their inversion lemmas and the typing of the copy arguments); (2) `mvp_beta`,
`mvp_beta_okb`, `mvp_beta_redb`, `mvp_beta_clamb` on an application spine, with the invariance lemma (same
result where the old function returns `Some`); (3) n-ary `copy_beta_clam_typed` (iterated `substitution`),
`GR.interp_mvp_beta`, `tau_spec_beta`; (4) the field-domain accumulator of G7c-2a per argument. That is a
stage of the size of G7c-1 + G7c-2a together, and the task's stop rule (not confirmed => stop) applies.

Options:
- (A) Do the full multi-binder stage as (1)-(4), capture mode only, with the first-version restrictions of
  G7c-1/2a per argument (closed domains, redex arguments captures or earlier fixed fields). Only blocks rejected
  today are affected (they fail `mvp_fields_okb`); the invariance of the compiled target must be proved through
  the recognisers (a single-binder key is recognised and compiled exactly as before), not through the copy
  check. Cost: about 2 stages.
- (B) Skip G7c-3 and go to G7d (B4 + B4'), which is where the first typing-block fields unlock according to
  the milestone table; come back to multi-binder keys only if a typing-block field needs a container
  parameter of arity >= 2 (Probe10 did not change in G7c-1, 2a, 2b, so G7c so far unlocked no field).
- (C) Do only step (2) now (spine-aware `mvp_beta` with invariance) as preparation. Not recommended: nothing
  can be observed or tested until (1) exists.
Recommendation: (B), after checking the typing-block field list for a parameter `P : A -> B -> Type`; if one
is needed, (A).

#### G7c-3 design (2026-11-10): option (A) chosen by the coordinator; multi-binder lambda keys, capture mode only

Decision. The coordinator chose option (A) of the "G7c-3 probe" entry (the full multi-binder lambda key stage,
capture mode only), against the previous recommendation (B). Reason: the per-field table of the typing block
shows that `ctx_inst (λ Γ _ _. typing Σ Γ _ _) Γ args ..` needs a 3-binder lambda key, the Case side
conditions a 2-binder one and `primitive_typing_hyps` a 4-binder one, so the first fields expected at G7d
cannot unlock without it.

Facts the design rests on (read from the code, the compile-level ones probed):
- The compiler is shared by both modes; `mvp_beta` reaches it only through `mvp_beta_or` in the `mk_fixed`
  case of `mvp_copy_field_m`, and `mvp_iocc` only through the reading of SOURCE fields.
- A copy field `X` that mentions the target and is not reduced gets the view `nfv_constant X`, fails
  `nested_retainedb` and so `mvp_copies_validb`, which both gates ask. A source field `tInd C u args`
  (`C <> kn`) that mentions `kn` and is not an `mvp_iocc` fails `mvp_field_okb`, which both gates ask.
  So neither widening can touch a block accepted today, PROVIDED the checks that become reachable are
  shown not to accept anything new in closed mode (invariance lemmas below).
- `mvp_beta_redb` checks the reduct only (unchanged). `interp` reads `tLambda _ _ s2 A _ t` through `s2` only
  (the codomain annotation is ignored) and `tApp _ _ sB _ _ u w` through `sB` only.
- Compile probe (`$S/g7c3/PC.v`, with the definitional changes (1) and (3) below applied): on
  `p2box`/`Tree := node (b : p2box (fun _ _ : nat => Tree))` the key is the 2-lambda and the copy is
  `pb2x (n m : nat) (p : Tree)`; on `pf2box` the copy field is `forall n m, Tree` (a function field into the
  block: stays for `tau_nopib`); on the `ctx_inst`-like
  `c3box (P : nat -> nat -> nat -> Type) (n : nat) := mk (i j : nat) (p : P n i j)` used as
  `T : nat -> Type := .. | node (n : nat) (b : c3box (fun g _ _ => T g) n) : T (S n)` the key is
  `[fun g _ _ => T g ; capture]` and the copy constructor is `mk (n : nat) (i j : nat) (p : T n)` with the
  capture index `n`. So the compiled targets are the expected ones.

Design, by layer. The single-binder case is the `n = 1` instance everywhere; every old definition is kept
under a `1`-suffixed name and related to the new one by a lemma.
1. Shape recognition (`NestedMvpIContainer.v`): `lam_occ_arg kn` becomes a fixpoint,
   `tLambda _ _ _ A _ t => no_ind_occ kn A && closedn 0 A && (direct_occ kn t || lam_occ_arg kn t)`; the old
   one is `lam_occ_arg1` (`lam_occ_arg_of1`, `lam_occ_arg_single`: equal on a lambda whose body is not a
   lambda). `mvp_key_arg`, `mvp_iocc` keep their definitions over the new `lam_occ_arg`.
2. Capture-mode key check (`NestedMvpTarget.v`): all disjuncts of `mvp_arg_capb` are kept and a last one is
   added, `mvp_clamn_arg_mb caps ui a p := mvp_clamn_mb caps [] a p.type@[ui]`, where `mvp_clamn_mb caps Δ a T`
   walks the lambda telescope of `a` against the Π-telescope `T` of the parameter type: at
   `tLambda na sA sS A B t` / `tProd na' sA' sS' A' T'` it asks `sA' == sA`, `sS' == sS`, `A' == A`, equal
   relevances, `A` closed, universe-free and `mvp_check`ed at `tSort sA`, `relevance_of_sort sA` the binder
   relevance, the codomain annotation `B` equal to `T'` up to binder names (`mvp_tele_eqb`), `T'` (and `B`)
   either the final `tSort b` with `sS = super b` or closed, universe-free and `mvp_check`ed at `tSort sS`
   (`mvp_tele_okb`), and recurses with `vass na sA A :: Δ`; at the leaf `tInd ind u pars` / `tSort b` it asks
   `Δ` non-empty and exactly the leaf conditions of `mvp_clam_arg_mb` at depth `#|Δ| + #|caps|` over
   `params ,,, captures ,,, Δ` (block at the parameters, index arguments by `mvp_inst_check`). The old check
   is kept as `mvp_arg_g7c2_capb` with `mvp_arg_capb_of_g7c2`; a single lambda accepted by `mvp_clam_arg_mb`
   is accepted by the new disjunct too (the `n = 1` instance).
   FIRST-VERSION RESTRICTION (decidable, affects only keys rejected today): the telescope is non-dependent,
   every binder domain is closed, universe-free and `mvp_check`ed (no captured variable and no earlier
   binder in a domain); the body is the block itself (not an applied lambda, not another container).
   Cheap to widen later (dependent telescopes need `mvp_inst_check`-style domains).
3. Compiler (`NestedMvpCompile.v`), same names and signatures: `mvp_app_spine t acc` (head and the list of
   `(codomain sort, domain, argument)`), `mvp_lam_body n t` (body under `n` lambdas), `mvp_beta_leaf`,
   and `mvp_beta` reduces a Π-spine ending in an application spine of `n` arguments whose head is a telescope
   of exactly `n` lambdas over a `tInd` of the target to `Π ȳ. (tInd ..){an .. a1}` (one simultaneous
   `subst (rev args) 0`; for `n = 1` this is `subst1 x 0` by computation). `mvp_beta_okb` asks the old
   per-argument condition (`mvp_beta_argb`) of every argument (`mvp_beta_argsb`). Old ones kept as
   `mvp_beta1`, `mvp_beta_okb1`; `mvp_beta_of1`, `mvp_beta_okb_of1`.
   CLOSED MODE STAYS SINGLE-REDEX: `mvp_beta_fieldb` gets, in its `Some` branch, the conjunct
   `match fd with None => isSome (mvp_beta1 target X) | Some _ => true end` (`fd = None` is the closed gate).
   Without it the closed gate would newly accept a container field `(fun a b => P) x y` at a direct key
   (rejected today by `mvp_copies_validb`), which is not the feature; with it the closed β-check is the old
   one (lemma). Pinned by a rejected test.
4. β-field check and typing: the `tApp` leaf of `mvp_beta_clamb` becomes `old || existsb` over the candidates
   with the n-ary key check, the head of the spine being `lift0 (d - #|caps|) a` and the body sort `s`
   (`mvp_lamn_sortb`). `copy_arg_src` gets the n-ary branch (per level `type_Lambda` and two alpha
   conversions, by a lemma from `mvp_tele_eqb` to `eq_term`); `copy_beta_clam_typed` gets the n-ary branch:
   the key is flattened to a telescope `Δ` of closed domains with the body typed in
   `Σt ;;; params ,,, Γc ,,, Δ`, weakened by the copy fields, and the arguments (variables whose `doms` entry
   is the domain) form a `subslet`; PCUIC `substitution`. No subject reduction.
5. Semantics: `GR.interp_mvp_beta` keeps its statement, its proof is generalised (spine as iterated `app`,
   iterated `app_lam`, one `interp_subst`). τ layer (`ModelNestedTauSource.v`): an inductive
   `tau_lamn q a T` (leaf: the block at `container_args npars (q + m) ++ idx` against `tSort`, `q >= 1`; lam
   step) as a new disjunct of `tau_arg_g`, membership by iterated `lam_in_pi`, and `tau_args_of_capb` maps the
   new disjunct. Closed mode (`ModelNestedMvpCorr.v`): threading only (the closed check is the old one).

Invariance (lemmas, not only tests):
- recognition: `mvp_iocc1 -> mvp_iocc`; a field with `mvp_iocc` but not `mvp_iocc1` fails the old
  `mvp_field_okb` (stated with `mvp_iocc1`); so on blocks accepted today (old `mvp_fields_okb`) the two
  recognisers agree on every source field, hence the keys and the compiled originals are the same;
- compiler: `mvp_beta1 X = Some t' -> mvp_beta X = Some t'`; if `mvp_beta1 X = None` and `mvp_beta X = Some _`
  then `X` mentions the target and its old view `nfv_constant X` is not valid; so a copy field whose old view
  is valid has the same new view;
- closed gate: the closed β-field check equals the old one (`mvp_beta1`/`mvp_beta_okb1` version), and the
  closed key-argument check `mvp_arg_okb` is untouched (it refuses every lambda whose body is a lambda);
- capture gate: every changed check is `old || new`.
Expected flips (capture mode only): `p2box_lam_fields_rejected`, `p2box_lam_rejected_cap`,
`p2box_lam_env_rejected`. `pf2box` stays rejected (`tau_nopib`); closed verdicts unchanged.
New rejected pins: a 2-binder key with a dependent / non-closed domain; a closed-mode multi-redex container
field at a direct key; the `c3box` shape is added as an accepted test if the gate takes it.

#### G7c-3 DONE (2026-11-10): multi-binder lambda keys, capture mode only

Implemented as designed above (option (A)); the single-binder case is the `n = 1` instance and every old
definition is kept under a `1`-suffixed name. What is accepted now, in capture mode only: a container
parameter of type `A1 -> .. -> An -> Type` instantiated with `fun x1 .. xn => T idx` (`T` in the block, `idx`
over the block parameters, captures and the binders), e.g. the `ctx_inst` shape
`c3box (P : nat -> nat -> nat -> Type) (n : nat) := mk (i j : nat) (p : P n i j)` used as
`node (n : nat) (b : c3box (fun g _ _ => T g) n) : T (S n)` (3-binder key over a captured index).

By layer (files under `theories/`):
- recognition, `NestedMvpIContainer.v`: `lam_occ_arg` is a fixpoint over the lambda telescope (old:
  `lam_occ_arg1`); `mvp_key_arg`, `mvp_iocc` textually unchanged (old: `mvp_key_arg1`, `mvp_iocc1`).
- compiler, `NestedMvpCompile.v`: `mvp_app_spine`, `mvp_head`, `mvp_args`, `mvp_lam_body`, `mvp_beta_leaf`;
  `mvp_beta` reduces an application spine of `n` arguments at a telescope of exactly `n` lambdas over the
  target by one simultaneous substitution; `mvp_beta_okb` asks the old per-argument condition of every
  argument (`mvp_beta_argsb`). Old: `mvp_beta1`, `mvp_beta_okb1`, `mvp_beta_or1`.
- gate checks, `NestedMvpTarget.v`: `mvp_tele_eqb`, `mvp_tele_okb`, `mvp_clamn_mb`, `mvp_clamn_arg_mb`
  (reflected by the Type-valued `mvp_clamn_spec`, `mvp_clamn_mbP`); `mvp_arg_capb` = the seven old disjuncts
  `|| mvp_clamn_arg_mb` (old: `mvp_arg_g7c2_capb`, `mvp_arg_capb_of_g7c2`); `mvp_beta_clamb` leaf = old
  `existsb || ` n-ary `existsb` (`mvp_lamn_sortb`, `mvp_clam_cand_of1`); `mvp_beta_fieldb` gets the conjunct
  `mvp_beta_single fd X` (closed mode stays single-redex). The closed key check `mvp_arg_okb` is untouched.
- typing, `NestedMvpCtorTyping.v`: n-ary branch of `copy_arg_src` (`copy_clamn_src`, `copy_clamn_tgt`,
  `copy_tele_eq`, `copy_tele_ok`) and of `copy_beta_clam_typed` (closed telescope weakened over the copy
  fields, `subslet` of the spine arguments, PCUIC `substitution`; no subject reduction).
- semantics: `ModelGenericBlockRealization.v` `interp_mvp_beta` same statement, proof over spines
  (`beta_app`, `beta_push`, `interp_app_spine`, `beta_fold_app`); τ layer `ModelNestedTauSource.v`:
  `tau_lamn`, `tau_lamn_arg` as sixth disjunct of `tau_arg_g`, `tau_lamn_mem`, `tau_lamn_of_spec`,
  new case of `tau_args_of_capb`. Nothing else changed (ModelNestedEnv.v, the three final theorems and
  `genv_checked` are untouched).

New restrictions (all decidable, all on keys/fields rejected before; decisions made under the stop-rule
exemption "affects only blocks rejected today and cheap to widen", recorded here):
- R1 non-dependent telescope: every binder domain of the lambda key is closed, universe-free and
  `mvp_check`ed in the empty context (no capture and no earlier binder in a domain). Pin: `pdbox_lam_*`
  (rejected already by `mvp_fields_okb`: the recogniser asks `closedn 0 A`).
- R2 annotation discipline: the parameter type's Π-telescope and the lambda's codomain annotations are
  compared syntactically (`mvp_tele_eqb`, up to binder names) and checked by the syntactic `mvp_check` at
  exactly the annotated sort, so the annotation of `nat -> Type0` must be the inferred
  `Sort.sort_of_product Sort.type0 Sort.type1`, not `Sort.type1`. The hand-written pins `p2box`/`pf2box`
  carry `Sort.type1` and STAY REJECTED (they are now pins of R2, see flips below); `p2fbox`/`pf2fbox` are the
  faithfully annotated variants. Blocks coming from the checker carry inferred annotations. Widening = compare
  sorts up to `eq_sort`/cumulativity instead of syntactically (deferred, cheap).
- R3 `mvp_tele_okb` also asks `closedu_sort 0 s` of the annotated sort (redundant with the universe-freeness
  of the `mvp_check`ed domain; needed by the τ transport as stated).
- R4 the key body is the block itself at its parameters (not another lambda application, not a container).
- R5 closed mode stays single-redex (`mvp_beta_single`): a container field `(fun a b => P) x y` at a direct
  key is refused by the closed gate as before (pin `mrbox_rejected`), and accepted in capture mode
  (`mrbox_accepted_cap`): this multi-argument β-field at a direct key is a second, intended capture-mode
  acceptance of the spine `mvp_beta` besides multi-binder keys.
- a function field into the block produced by a partially applied key (`pf2fbox`, `mrfbox`: the copy field is
  `forall n m, Tree`) stays rejected by `tau_nopib`, as for one binder (`pfbox`).

Invariance on blocks accepted before G7c-3 (lemmas; all in the three files above):
- I1 recognition. `lam_occ_arg_of1`, `lam_occ_arg_single`, `mvp_key_arg_of1`, `mvp_iocc_of1` (old implies
  new); `mvp_key_arg_eq1`, `mvp_key_args_eq1`, `mvp_iocc_eq1` (EQUAL whenever no argument is a lambda
  telescope of two or more binders over the block); `lam_occ_arg_occ`, `mvp_key_args_not1`, `mvp_iocc_not1`
  (a newly recognised type is a `tInd` of another inductive that mentions the block);
  `mvp_field_okb1`/`mvp_fields_okb1` (the field check before G7c-3), `mvp_field_okb1_new` (a newly recognised
  field was refused by it), `mvp_field_okb1_iocc`, `mvp_field_okb_of1`, `mvp_fields_okb1_spec`
  (`mvp_fields_okb1 -> mvp_fields_okb` and the two recognisers agree on every constructor field). Every use
  of `mvp_iocc` by the compiler and the gates is at a source field type (`mvp_occurrence`, `mvp_genuine`,
  `mvp_first_occ`: checked by grep), so on a block passing the old field check the collected keys and the
  compiled originals are the same.
- I2 compiler. `mvp_beta_of1` (old reduct = new reduct), `mvp_beta_okb_of1`; `mvp_beta_occ` (a term reduced
  by `mvp_beta` mentions the target), `mvp_beta_view` (its view is `nfv_constant`), `mvp_beta_new_invalid` (a
  copy field reduced by `mvp_beta` and not by `mvp_beta1` had an INVALID view: the block failed
  `mvp_copies_validb`, which both gates ask), `mvp_beta_or_valid1` (on a valid old view `mvp_beta = mvp_beta1`
  and `mvp_beta_or = mvp_beta_or1`), `mvp_beta_or_of1`. `mvp_beta` reaches the compiler only through
  `mvp_beta_or` in the `mk_fixed` case of `mvp_copy_field_m`, so the compiled copies are the same.
- I3 gate checks. `mvp_beta_fieldb1`, `mvp_is_betab1`, `mvp_fdom1`, `mvp_beta_fdom1`, `mvp_no_betab1`,
  `mvp_beta_fieldsb1` (the checks before G7c-3) and `mvp_beta_agree1`/`mvp_beta_agree` (the two reductions
  agree on the key-specialised fields): `mvp_beta_fieldb_eq1`, `mvp_is_betab_eq1`, `mvp_beta_fdom_eq1`,
  `mvp_no_betab_eq1`, `mvp_beta_fieldsb_eq1` (under agreement every check EQUALS the old one, in both modes);
  `mvp_beta_fieldb_some1`, `mvp_beta_fieldb_agree`, `mvp_beta_fieldsb_agree`, `mvp_beta_fieldsb_closed1`
  (the closed field check implies agreement and the old check). Capture gate: `mvp_arg_capb_of_g7c2`,
  `mvp_clamn_arg_mb_of1`, `mvp_clam_cand_of1` (every changed check is `old || new`).
- Argued, not stated as one theorem (it would need a second copy of the compiler and of both gates over the
  `1`-definitions): (a) old gate true => same verdict, keys and target: old gate asks `mvp_fields_okb1` and
  `mvp_copies_validb` on the old copies, so I1 gives the same keys and originals, I2 the same copies (hence
  `mvp_beta_agree` on every copy field), I3 equal β-checks, and the remaining checks are `old || new` or
  untouched. (b) new closed gate true => old closed gate true: `mvp_beta_fieldsb_closed1` for the β-checks;
  for the field check, a newly recognised field yields a key argument that is a lambda whose body is a
  lambda over the target, and the closed `mvp_arg_okb` has no disjunct for it (`mvp_direct_arg_okb` and
  `mvp_idirect_arg_mb` ask a `tInd`, `mvp_lam_arg_okb` a lambda whose body is a `tInd`,
  `mvp_closed_arg_okb` an `mvp_check` in the environment WITHOUT the target); the last point (an
  `mvp_check`ed term does not mention an undeclared inductive) is not proved as a lemma, it is pinned by
  `p2fbox_lam_rejected`, `c3box_lam_rejected`, `mrbox_rejected` and by the unchanged closed verdicts of the
  whole test file. No verdict of `NestedMvpCompileTests.v` and no previously accepted verdict of
  `ModelNestedEnvTests.v` changed.

Tests (`ModelNestedEnvTests.v`). Verdict tuples (fields_okb, copy_okb closed, copy_capb, closed gate, capture
gate, env with block, container env): p2box/pf2box (T,F,F,F,F,F,T); p2fbox (T,F,T,F,T,T,T);
pf2fbox (T,F,T,F,F,F,T); c3box (T,F,T,F,T,T,T); pdbox (F,T,T,F,F,F,T); mrbox (T,F,T,F,T,T,T);
mrfbox (T,F,T,F,F,F,T).
- Flips (exactly the feature): `p2box_lam_fields_rejected` -> `p2box_lam_shape_recognised` and
  `pf2box_lam_fields_rejected` -> `pf2box_lam_shape_recognised` (`mvp_fields_okb` now true: the shape is
  recognised). `p2box_lam_copy_vacuous`/`pf2box_lam_copy_vacuous` (no key before, vacuously true) are replaced
  by `_lam_copy_rejected` and `_lam_copy_cap_rejected` (there is a key now and it fails R2).
- DEVIATION from the expected flips of the design entry: `p2box_lam_rejected_cap` and `p2box_lam_env_rejected`
  did NOT flip, because the hand-written `p2box` annotates `nat -> Type0` with `Sort.type1` (R2). The
  acceptance is shown on the faithful variant instead.
- New accepted: `p2fbox_lam_fields_ok`, `p2fbox_lam_copy_cap_ok`, `p2fbox_lam_accepted_cap`,
  `p2fbox_lam_env_accepted`, `pf2fbox_lam_copy_cap_ok`, `c3box_lam_fields_ok`, `c3box_lam_copy_cap_ok`,
  `c3box_lam_accepted_cap`, `c3box_lam_env_accepted`, `mrbox_copy_cap_ok`, `mrbox_accepted_cap`,
  `mrbox_env_accepted`, and the container environments `p2box_container_env_ok`, `pf2box_container_env_ok`,
  `p2fbox_container_env_ok`, `pf2fbox_container_env_ok`, `c3box_container_env_ok`, `pdbox_container_env_ok`,
  `mrbox_container_env_ok`, `mrfbox_container_env_ok`.
- New rejected pins: `p2box_lam_copy_rejected`, `p2box_lam_copy_cap_rejected`, `pf2box_lam_copy_rejected`,
  `pf2box_lam_copy_cap_rejected` (R2); `p2fbox_lam_copy_rejected`, `p2fbox_lam_rejected`, `c3box_lam_rejected`
  (closed mode has no multi-binder keys); `pf2fbox_lam_rejected`, `pf2fbox_lam_rejected_cap`,
  `pf2fbox_lam_env_rejected` (function field into the block); `pdbox_lam_fields_rejected`,
  `pdbox_lam_rejected`, `pdbox_lam_rejected_cap`, `pdbox_lam_env_rejected` (R1); `mrbox_copy_rejected`,
  `mrbox_rejected` (R5); `mrfbox_copy_rejected`, `mrfbox_rejected`, `mrfbox_rejected_cap`,
  `mrfbox_env_rejected`. Unchanged: `p2box_lam_rejected`, `p2box_lam_rejected_cap`, `p2box_lam_env_rejected`
  and the `pf2box` ones; rose, ptree, uopen, dep_bad, eqbox, nuvec, vbad rejected in both modes.

Verification of the G7c-3 tree (2026-11-10, run on exactly the sources of the G7c-3 commit before committing):
`make -k -j16` in utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0; 342
setmodel `.v` files, no missing or stale `.vo`. `tools/test-nested-positivity.py`: 52 PASS lines, then the
known failure at its last check only (`expected 15 PCUIC typing constructors, found 18`, not ours);
`tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass.
`Print Assumptions checked_sprop_consistency` is identical to G7c-2b (27 IZFU `Z.*` parameters and the
primitive Int63/Float/String axioms, nothing else).

Probe10 on the typing block (scratchpad `g7c3/p10.g7c3.out` against `g7/p10.g7b2.out`): this is the first
stage where typing-block fields unlock, at the recognition level only. `mvp_field_okb` flips from false to
true on four fields: the `ctx_inst` field of `type_Ind`, `type_Construct` and `type_Proj` (3-binder lambda key
`[fun Γ t T => typing ..; Γ]`) and the `primitive_typing_hyps` field of `type_Prim` (4-binder lambda key
`[Σ; fun .. => typing ..; _; _]`). The first occurrence moves accordingly (`type_Ind` 11 to 10,
`type_Construct` 13 to 12, `type_Proj` 18 to 15, `type_Prim` 10 to 9). The block is still rejected in both
modes: `mvp_fields_okb` stays false (remaining refused fields: `All_local_env` in eight constructors, the four
`tApp`-headed fields of `type_Prod`/`type_Lambda`/`type_LetIn`/`type_App`, `case_side_conditions` and
`case_branch_typing`, the `All` fields of `type_Fix`/`type_CoFix`, `convSpec0`). Because two keys are now
collected (per-key probe, scratchpad `g7d/Probe18.v`: `ctx_inst` with arguments `[lam3; rel]` and
`primitive_typing_hyps` with `[rel; lam4; rel; rel]`), the downstream checks that were vacuously true on the
typing block now report false: `mvp_copies_validb`, `mvp_order_okb` (`mvp_late_okb` and `mvp_orig_lead_okb`
false, `mvp_containers_orderb` true), `mvp_copy_sorts_okb`, `mvp_copy_okb`, `mvp_indexed_okb`,
`mvp_copy_capb` (`mvp_container_okb` and `mvp_container_capb` false on both keys; `mvp_caps_okb`,
`mvp_copies_recb`, `mvp_caps_closedb` true), and `mvp_depsb` on `type_Ind`, `type_Construct`, `type_Proj`.
This is not a change on an accepted block (the typing block was and is refused at `mvp_fields_okb`, and the
flips are confined to the two new keys); it is the list of what G7d and later stages have to make true for
these two keys. Probe10 itself now takes about 75 s instead of 9 s, since the compiler has copies to build.

#### G7d design pass (2026-11-10): STOPPED FOR A DECISION (P0 is now binding)

No `.v` file is changed by this entry. Probes: scratchpad `g7d/Probe18.v` (per key and per conjunct),
`g7d/Probe19.v` (the collected keys in full), `g7d/Probe20.v` (sort annotations of the typing environment),
`g7/Probe15.v` (index declarations of the containers); working notes `g7d/notes.txt`.

What the real block looks like after G7c-3. Two keys are collected: `ctx_inst [fun Γ t T => typing Σ Γ t T; Γ]`
and `primitive_typing_hyps [Σ; fun .. => typing ..; _; _]`, two captures each. `mvp_container_capb` per
conjunct (instance closed / `mvp_args_capb` / `mvp_rec_fields_okb` / `mvp_rec_sorts_okb` /
`mvp_copy_lead_okb` / `mvp_copy_indices_okb` / `mvp_beta_key_okb` / `mvp_cap_sorts_okb`):

| key | closedu | args | rec fields | rec sorts | lead | indices | beta key | cap sorts |
|---|---|---|---|---|---|---|---|---|
| `ctx_inst` | T | F | T | F | F | F | F | T |
| `primitive_typing_hyps` | T | F | T | T | F | F | F | T |

Also false: `mvp_late_okb`, `mvp_orig_lead_okb`, `mvp_occ_sorts_okb` on the four constructors with a
recognised field (`type_Ind`, `type_Construct`, `type_Proj`, `type_Prim`), `mvp_res_instb` on the same four
(it is required only when a constructor has a genuine occurrence; it is also false, but not yet required, on
ten more, and true only on `type_Conv`, `type_Up`, `type_Raise`, `type_Lower`, whose result indices are bare
variables), and the compiled copy constructor `prim_array_hyps`.
True: `mvp_caps_okb`, `mvp_copies_recb`, `mvp_caps_closedb`, `mvp_containers_orderb`, every other compiled
copy constructor.

Finding 1 (decisive): these failures are not, in the first place, the blockers B4/B4'. They are P0.
`typing_block` and `typing_environment` are produced by `annotate`/`plain` in
`safechecker/theories/nested/PCUICNativeTypingData.v` (L65-137), which write `witness_sort := Sort.type0`
and `witness_type := tSort Sort.type0` into every annotation of `tProd`, `tLambda`, `tApp`, `tLetIn`,
`tProj`, `tCase` and into every `decl_sort`. Probe20: every parameter and index `decl_sort` of the typing
block and of `ctx_inst` is `Type0`, while the constant `context` has type `Type@{max(0, BasicAst.191, .790,
.791)}` and the sort of `term` has nine levels. Probe19: the key lambda `fun Γ t T => typing ..` carries
`Type0` as the sort of each domain and `tSort Type0` as the type of each body. So:
- `mvp_args_capb` is false because `mvp_clamn_arg_mb` (G7c-3, restriction R2) checks each telescope domain
  with `mvp_check .. [] A (tSort s)` at the annotated `s`;
- `mvp_copy_indices_okb` / `mvp_copy_lead_okb` are false on `context` because `mvp_ctx_check` compares the
  inferred sort with `decl_sort` (the "sort mismatch" of Probe15 is this placeholder, not cumulativity);
- a `tApp` case of `mvp_infer` would compare the annotated domain and codomain with the inferred type of
  the function, and every `tApp` of the block is a `witness_app`.
Every check G7d is meant to widen is sensitive to annotations, and the soundness proofs need them to be
right (the typing judgment of the fully annotated syntax does). Hence no design of G7d can change any
Probe10 verdict on today's `typing_block`; from here on the real block is observable only with faithful
annotations. The recognition-level unlocking that the task expected at G7d already happened at G7c-3
(`mvp_field_okb` does not look at annotations).

Finding 2: what B4/B4' really are once annotations are faithful.
- B4, polymorphic instance. `list` is `Polymorphic_ctx ([nAnon], no constraints)`; `mvp_infer` is run with
  the oracle `mvp_mono_inst` (monomorphic declarations at the empty instance only), so `list term` infers
  `None`. `context`, `term`, `prim_val`, `ctx_inst` and the typing block itself are monomorphic.
- B4', applied terms. The index `prim_val term` is an applied constant. More important and not recorded
  before: `mvp_res_instb` (G7a) checks the RESULT indices of each block constructor with a genuine
  occurrence by `mvp_inst_check`, and those of the typing constructors are applied terms
  (`subst_instance u (ind_type idecl)`, `type_of_constructor ..`, `subst0 ..`, `lift0 (S n) (decl_type decl)`,
  `mkApps ..`). A `tApp` case of `mvp_infer` is therefore needed by the block's own constructors as soon as
  one of their container fields is recognised (four today, 14 in the end), not only by container indices.
- Index types that mention container parameters (`All`: `list A`; `All2i`) are not closed, and
  `mvp_ctx_check` runs in the empty context. `ctx_inst` and `primitive_typing_hyps` do not need this.

Decision D1 (needed first; P0, a deferred item, so the stop rule applies): where do faithful annotations
come from?
- (a) Safechecker/pipeline side: replace `annotate` by a translation that fills real sorts and types (from
  a typed export, or by running a type inference on the quoted block). Outside setmodel; nothing in this
  worktree does it today.
- (b) Setmodel side, untrusted elaborator: a function `mvp_reannot` that recomputes the annotations of a
  block and of the container declarations it uses (domains by `mvp_infer`-style inference, sorts by the
  syntactic `sort_of_product`), applied by the probe/pipeline BEFORE the gate. The gate and its soundness
  are untouched and keep checking the result, so the elaborator needs no proof; no accepted block changes.
  Cost: one new file. Only the block, the six containers and the constants of their telescopes have to be
  re-annotated, not the 891 declarations of `typing_environment`.
- (c) Make the gate insensitive to annotations (compare modulo annotations). Not recommended: the
  soundness proofs build typing derivations of the annotated syntax, so this moves the elaboration into
  the proofs of every typing lemma of NestedMvpCtorTyping.v.
Recommendation: (b), unless a faithful translation already exists elsewhere on the safechecker side (then
(a)); in both cases as a separate stage G7d-0 before G7d, since without it G7d through G7h can be validated
only on hand-built shapes. (b) is cheap to drop later if (a) arrives.

Decision D2 (scope of G7d proper; can be developed on hand-built faithful shapes before D1 is settled).
Three independent pieces, all capture mode only:
- Q1, `tApp` in the inference. Not by adding a case to `mvp_infer` (it is shared by the closed gate, which
  would then accept more): a second inference `mvp_infer_app` with the extra case
  (`infer f == Some (tProd na sA sB A B)`, `check x A`, result `B {0 := x}`), the lemma
  `mvp_infer .. = Some T -> mvp_infer_app .. = Some T`, and capture-gate variants of the checks that use it
  (`mvp_res_instb`, `mvp_copy_lead_okb`, `mvp_copy_indices_okb`) written `old || new`. Reach with faithful
  annotations: the result indices of the block constructors, `prim_val term`.
- Q2, polymorphic instances. An oracle `mvp_poly_inst` accepting, besides `mvp_mono_inst`, a
  `Polymorphic_ctx` with NO constraints at an instance of the right length whose levels are declared; its
  soundness is the hypothesis `hoki : oki ud u -> consistent_instance_ext Σ ud u` that `mvp_infer_sound`
  already takes. `mvp_mono_inst` occurs 71 times in 8 files; the lemmas are to be generalised over the
  oracle, the closed gate keeping `mvp_mono_inst`. Reach: `list term` (the `ctx_inst`, `conv_ctx_inst`
  indices). Declarations with constraints stay refused (first-version restriction, to be pinned).
- Q3, index telescopes over container parameters (check the index context in the parameter context, or
  per key after specialisation). Needed by `All`/`All2i` only; proposed for the stage that brings their
  fields (G7e), not for G7d.
Proposed G7d = Q1 + Q2, test shape "`ctx_inst`-like container indexed by a polymorphic `list nat` whose
block has an applied result index", rejected pins for a constrained polymorphic declaration and for an
index type over a container parameter (Q3). Invariance plan: the closed gate is textually unchanged; each
capture-gate check becomes `old || new`; `mvp_infer_app` extends `mvp_infer` (lemma above); the oracle is
monotone (`mvp_mono_inst ud u -> mvp_poly_inst ud u`) and `mvp_infer_mono` transports old verdicts.
Materially different alternative for Q1/Q2: a mode flag inside `mvp_infer` and a single oracle parameter
everywhere. Same reach, fewer definitions, but every closed-gate lemma is restated at `flag = false`; the
separate-function design keeps the closed side untouched and is the one recommended.

Why stopped rather than implemented: (1) D1 is the deferred item P0, now binding, and it decides whether
G7d can be observed on the real block at all; (2) the expected observable of G7d ("Probe10 first shows
typing-block fields unlocking") cannot be met by any G7d design on today's block; (3) Q1 has a wider
footprint than recorded (result indices of the block itself), which changes the expected count of
constructors per stage in the milestone table (the "Ctors" column assumed `mvp_res_instb` passes).

### Decisions D1 and D2 (coordinator, 2026-11-10)

- D1 = (b). A setmodel-side, UNTRUSTED re-annotation elaborator `mvp_reannot`, applied before the gate, as a
  new stage G7d-0 that comes before G7d proper. The gate and its soundness proofs stay untouched and nothing
  accepted today changes. Reason: no faithful translation exists on the safechecker side (`annotate`/`plain`
  in `safechecker/theories/nested/PCUICNativeTypingData.v` write `witness_*` placeholders); (b) is cheap and
  becomes merely redundant if a faithful translation appears later. Nothing outside `setmodel/` is edited.
- D2 = confirmed as proposed: capture mode only; a separate `mvp_infer_app` with a `tApp` case, extending
  `mvp_infer` by lemma while the closed gate keeps `mvp_infer`; `mvp_poly_inst` for constraint-free
  polymorphic declarations (`list`); index types over container parameters (`All`, `All2i`) moved to G7e; the
  `tApp` case also serves the block's own result indices (`mvp_res_instb`).
- `mvp_reannot` is a preprocessing function with tests. It is not inside the gate nor in any final statement;
  whether a theorem "if the gate accepts `mvp_reannot` of an environment then ..." is wanted is a later
  question.
- Process (coordinator, same day): `origin/fully-annotated-syntax` is being refactored. Do NOT rebase onto it
  any more, even when a fetch shows it moved; note in the report by how many commits it moved, the coordinator
  handles rebases between stages. The user decided that this work is published on the remote branch
  `full-nested-positivity` (the coordinator pushed 27457dc8c there) and that nothing is pushed to
  `fully-annotated-syntax` until the user says so. The agents never push.

### G7d-0 DONE (2026-11-10): the re-annotation pass and the first honest table

Files: `theories/NestedMvpReannot.v` (after `NestedMvpInfer.v` in `_RocqProject.in` and `_RocqProject`),
`theories/NestedMvpReannotTests.v` (after `ModelNestedEnvTests.v`; 28 s). No other `.v` file changed.

What the pass is.
- `mvp_type_of lk Γ t : option term`: NOT recursive, it reads the type of a node on the node itself:
  `tRel` (lifted `decl_type`), `tSort` (`Sort.super`), `tUp s s' A` (`tSort s'`), `tProd` (`tSort
  (sort_of_product sA sB)`), `tLambda` (`tProd na sA sB A B`), `tLetIn` (`T {0 := b}`), `tApp` (`B {0 := a}`),
  `tConst` (`cst_type@[u]`), `tInd` (`tSort ind_sort@[u]`), `tConstruct` (`cstr_node_type`); `None` elsewhere.
- `mvp_reannot_tm lk Γ t : term × option term`: structural recursion, no fuel, total. `tProd`: both sorts are
  the sorts read on the re-annotated domain and codomain. `tLambda`: domain sort likewise, the codomain is
  REPLACED by the type computed for the body, its sort read on it. `tApp`: when the type computed for the
  function is syntactically a `tProd`, its five components (name, two sorts, domain, codomain) become the
  annotation. `tLetIn`: result type and sort from the body. `tInd`/`tConstruct`/`tUp`: arguments mapped.
  Wherever a type is not available the INPUT annotation is kept.
- It gives up (node returned unchanged, type `None`) on `tCase`, `tFix`, `tCoFix`, `tProj`, `tPrim`, `tEvar`,
  `tVar`, and it never unfolds or reduces: an application whose function type is not syntactically a product
  (a constant whose type is a definition, a β-redex in a type) keeps its input annotation. It is not a type
  checker: no argument is compared with a domain, no universe instance is checked, and it never inserts a
  `tUp` (that would change the shape).
- Blocks and environments: `mvp_reannot_ctx` (every `decl_sort` := sort read on the re-annotated type,
  outermost first), `mvp_reannot_block lk kn md` (parameters, then for each body `ind_indices`, `ind_type`,
  `ind_type_sort`, then the constructors' `cstr_args`, `cstr_indices`, `cstr_type` with the lookup extended
  by the block's own re-annotated arities), `mvp_reannot_env` (oldest first, each declaration against the
  re-annotated older ones; constants: `cst_type` only), `mvp_reannot_env_sel deep` (also the bodies `cst_body`
  of the selected constants), `mvp_reannot_decl_in rest kn md` (environment and block together).
- Measure of what is left: `mvp_annot_defects`, `mvp_ctx_defects`, `mvp_block_defects` count the nodes and
  declarations whose annotation is not the one read on their components.

The shape pin. `annot_erase` resets exactly the slots the pass may write (`tProd`: two sorts; `tLambda`: two
sorts and the codomain; `tLetIn`: sort and result type; `tApp`: name, two sorts, domain, codomain;
`decl_sort`; `ind_type_sort`) and nothing else. Proved, for every lookup and every input:
`mvp_reannot_tm_erase`, `mvp_reannot_ctx_erase`, `mvp_reannot_block_erase :
annot_erase_block (mvp_reannot_block lk kn md) = annot_erase_block md`, `mvp_reannot_env_erase`,
`mvp_reannot_env_names` (`map fst` preserved). So what the gate accepts after elaboration is the same
inductive up to those slots. Note that the codomain of a `tLambda` and the domain/codomain of a `tApp` are
whole terms: "annotation only" is meant in the sense of the fully annotated syntax, where these slots are
determined by the typing derivation.

Cost. Computing is cheap, READING BACK is not. `#|mvp_reannot_env rest|` on the 891 declarations of
`typing_environment`: 2.9 s; block defects through the re-annotated environment: under 4 s. But `Definition
rest' := Eval vm_compute in mvp_reannot_env rest` takes 6 to 8 minutes and 34 to 40 GB, and the block alone
25 to 47 s. RULE: never bind the re-annotated block or environment with `Eval vm_compute`; define them
un-normalised (`Definition rest' := mvp_reannot_env rest.`) and compute booleans and numbers only. All probes
and the test file follow it.

Measured on the real data (examples in `NestedMvpReannotTests.v`).
- Block: 734 defects before, 2 after. Both are in `type_Proj`: the application of the constant
  `subst_instance_sort` (its type is `UnivSubst sort` applied, a definition, not syntactically a product) and
  the application on top of it. Same shape: true. Idempotent: true. Size of the fields 2057 -> 3317 nodes.
- Environment, types and inductive blocks: 4502 defects before, 3 after (`convSpec0` 2,
  `singleton_obligation_1` 1). Idempotent: true. Size 28224 -> 35602 nodes. With the bodies as well
  (`mvp_reannot_env_sel (fun _ => true)`, 8 s): 4475 body defects before, 194 after in 193 constants (under
  `tCase`/`tFix`/`tProj`); the block is the same either way, the gate reads no constant body today.
- Hand-built faithful blocks are fixed points with 0 defects (`c3box`, `c3tree`, `p2fbox`, `p2ftree_lam`,
  `pf2ftree_lam`, five `kidx_*`, the `kidx_clam_*` and `kidx_pbox_*` blocks). The placeholder variant of
  `p2fbox` and its tree (`Sort.type1` on `nat -> Type0` and `nat -> nat -> Type0`) is mapped exactly to the
  faithful one (`ra_p2p_box`, `ra_p2p_tree`, `ra_p2p_env`).
- NOT a fixed point: the test environments `pbox_env` and `ctxbox_env`. `pbox_param` carries `nb_sort :=
  Sort.type1` for `nat -> Type0`, the pass writes `Sort.sort_of_product Sort.type0 Sort.type1`
  (`ra_pbox_env_changes`, `ra_pbox_env`); the blocks over them are fixed points over both versions. So
  re-annotating an environment accepted today can change it: one more reason to keep the pass out of the
  gate. Whether the verdicts of the `pbox`/`ctxbox` tests are the same over the re-annotated environments
  has not been measured (to do when a statement about `mvp_reannot` is wanted).

The per-conjunct table, raw block -> re-annotated block and environment (probes `g7d0/Probe10r.v`,
`g7d0/Probe18r.v`, 75 to 80 s each; baselines `g7d0/p10.out`, `g7d0/p18.out`).

| Conjunct | raw | re-annotated |
| --- | --- | --- |
| `mvp_copy_sorts_okb` | false | TRUE |
| `mvp_occ_sorts_okb` | false on 4 constructors (`type_Ind`, `type_Construct`, `type_Proj`, `type_Prim`) | TRUE on all 18 |
| `mvp_rec_sorts_okb`, key `ctx_inst` | false | TRUE (`primitive_typing_hyps`: true, true) |
| `mvp_cap_sorts_okb`, both keys | true (vacuous: placeholders are `Type0`) | FALSE, see B13 |
| `mvp_args_capb`, `mvp_copy_lead_okb`, `mvp_copy_indices_okb`, `mvp_beta_key_okb`, both keys | false | false |
| `closedu_instance`, `mvp_rec_fields_okb`, both keys | true | true |
| `mvp_caps_okb`, `mvp_copies_recb`, `mvp_caps_closedb`, `mvp_containers_orderb` | true | true |
| `mvp_late_okb`, `mvp_orig_lead_okb` | false | false |
| `mvp_res_instb` | false on the 4 constructors that need it; true only on `type_Conv`, `type_Up`, `type_Raise`, `type_Lower` | same |
| compiled copy constructors | all valid except `prim_array_hyps` | same |
| `mvp_block_okb` | true | true |
| `mvp_source_shapeb`, `mvp_fields_okb`, `mvp_copies_validb`, `mvp_order_okb`, `mvp_copy_okb`, `mvp_deps_okb`, `mvp_indexed_okb`, `mvp_copy_capb` | false | false |

Per key, the eight conjuncts of `mvp_container_capb` (closedu / args / rec fields / rec sorts / lead /
indices / beta key / cap sorts) are now `T F T T F F F F` for both `ctx_inst` and `primitive_typing_hyps`.
Keys are unchanged: `ctx_inst` (3-binder lambda, `Γ`), `primitive_typing_hyps` (`Σ`, 4-binder lambda, two
more), two captures each.

Fields (`mvp_field_okb`), unchanged by re-annotation: 20 failing fields in 14 of 18 constructors.
`All_local_env` in Rel, Sort, Const, Ind, Construct, Fix, CoFix, Prim (8); an applied-variable field in
Prod, Lambda, LetIn, App (4); `case_side_conditions` and `case_branch_typing` in Case (2); `All` three times
in Fix and twice in CoFix (5); `convSpec0` in Conv (1). `type_Proj`, `type_Up`, `type_Raise`, `type_Lower`
have no failing field. (The design-pass table counted 24 fields in 15 constructors before G7b/G7c.)

Reading of the table.
1. Every SORT conjunct that failed because of placeholders is now true. What remains false is structural:
   index telescopes and applied indices (`mvp_args_capb`, `mvp_copy_lead_okb`, `mvp_copy_indices_okb`,
   `mvp_beta_key_okb`, `mvp_res_instb`: G7d), the unrecognised fields (G7e, G7f), and B13 below.
2. B13 (NEW blocker, found by this measure): capture sort against container sort. `mvp_cap_sort_okb s nb :=
   is_propositional nb.(nb_sort) || (nb.(nb_sort) == Sort.type0) || (nb.(nb_sort) == s)` (NestedMvpTarget.v,
   "sufficient, graph-free" for `constructor_arg_smaller nb_sort bc.(ind_sort)@[ui]`, lemma
   `mvp_cap_sort_okb_smaller`). Real sorts: capture `global_env_ext : Type@{Environment.8939}`, capture
   `context : Type@{max(Set, BasicAst.191, .790, .791)}`; `ctx_inst` lives in `Type@{max(Set, BasicAst.191,
   .790, .791, EnvironmentTyping.1927)}`, `primitive_typing_hyps` in `Type@{max(Set, All_Forall.82,
   All_Forall.83)}`, the typing block in `Type@{EnvironmentTyping.1927}`. So `context` in `ctx_inst` would
   pass a syntactic level-subset test; `global_env_ext` in `ctx_inst` needs the constraint graph (8939 <=
   1927); in `primitive_typing_hyps` neither capture sort is below the container sort syntactically.
   Options, NOT decided: (i) level-subset test `nb_sort ⊆ s` (decidable, graph-free, covers one capture of
   four); (ii) a decidable entailment test against the declared constraints of the environment (covers what
   Rocq itself accepted, needs a checker for `leq_sort` on the global graph and its soundness; the proof
   obligation is exactly `constructor_arg_smaller`); (iii) compile the copies at the sort of the SOURCE block
   instead of the container's sort when the captures are below it (the captured values are arguments of a
   constructor of the source block already, so their sorts are below the source block's sort in any
   well-typed source; changes the compiled target of capture blocks, so it needs the stop rule). This blocks
   the two recognised keys of the real block whatever G7d does and must be scheduled (proposed: G7d-1 or with
   G7e); it does not affect any block accepted today.
3. The universe side of `list term` and similar (a polymorphic instance at a larger type) does not show up
   in this table yet because those fields fail earlier (unrecognised); it will with `mvp_poly_inst`. The
   fully annotated syntax has no cumulativity, `annotate` inserts no `tUp`, and the pass must not insert one.

### G7d-1 DONE (2026-11-10): `mvp_infer_app`, `mvp_poly_inst`, applied/polymorphic result indices (capture mode)

First part of G7d proper (decision D2). What exists now:

- `NestedMvpInfer.v`, appended (nothing existing changed): `mvp_infer_app lk oki Γ t` = `mvp_infer` plus the
  case `tApp na sA sB A B f a` (relevance of `sA` vs `na`; `A` inferred to `tSort sA` in `Γ`; `B` to `tSort sB` in
  `Γ ,, vass na sA A`; `f` to exactly `tProd na sA sB A B`; `a` to `A`; result `B {0 := a}`; all syntactic
  equalities, no conversion, no `tLambda` case). `mvp_check_app`. `mvp_infer_app_of_infer oki0 (hoki0 : oki0 ⊆ oki)`:
  `mvp_infer lk oki0 Γ t = Some T -> mvp_infer_app lk oki Γ t = Some T` (extension, and monotone in the oracle).
  Soundness `mvp_infer_app_sound` (rule `type_App`), with the REFINED oracle hypothesis
  `hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u`: the declared-levels
  part of a polymorphic instance comes from the `wf_universes` hypothesis soundness already has.
  `mvp_poly_inst ud u` := `u = []` for `Monomorphic_ctx`; `(#|u| == #|c.1|) && UnivConstraintSet.is_empty c.2` for
  `Polymorphic_ctx c`. `mvp_poly_inst_of_mono`, `mvp_poly_inst_sound`.
  FIRST-VERSION RESTRICTION R6: a polymorphic declaration with a nonempty constraint set is refused by
  `mvp_poly_inst` (decidable; widening = check `valid_constraints` of the instantiated constraints against the
  global graph, which needs a constraint-entailment decision procedure; nothing accepted today is affected, the old
  oracle `mvp_mono_inst` refuses every nonempty instance). Pinned by `idx_res_poly_cstr_rejected`.
- `NestedMvpILead.v`, new `Section InstApp` after `End Inst.`: `mvp_inst_check_app`, `mvp_ctx_check_app` with
  `_length`/`_forall`/`_assumptions`, the extension lemmas `mvp_inst_check_app_of`, `mvp_ctx_check_app_of`, and
  soundness `mvp_inst_check_app_sound`, `mvp_ctx_check_app_sound` (same statements as the plain ones).
- `NestedMvpTarget.v`: `mvp_res_inst_appb` (= `mvp_res_instb` over `mvp_inst_check_app (mvp_ext_lookup Σ kn md)
  mvp_poly_inst`), `mvp_res_inst_appb_of`, `mvp_indexed_capb` (= `mvp_indexed_okb` with that check),
  `mvp_indexed_capb_of_okb`, `mvp_indexed_capb_spec`, `mvp_indexed_capb_assumptions`. Every PROOF consumer of the
  result-index check (`mvp_original_constructor_valid`, `mvp_compile_valid`, the section hypothesis of
  `NestedMvpCtorTyping.v` with `orig_res_inst`, `NestedMvpBodyCheck.v`, `nested_target_step_cap`) now takes
  `mvp_indexed_capb`; `mvp_indexed_okb` itself and its lemmas are unchanged.
- Gates (`ModelNestedEnv.v`, `ModelNestedStep.v`): the CLOSED gate `mvp_nested_block_checksb` / `mvp_block_checksb`
  keeps `mvp_indexed_okb` verbatim and converts with `mvp_indexed_capb_of_okb` at the call of
  `mvp_compiled_target_environment`. The CAPTURE gate `mvp_nested_cap_checksb` has `mvp_indexed_capb` in place of
  `mvp_indexed_okb` (implied by the old conjunct, so everything accepted before is accepted).
  `mvp_nested_okb_of_cap` takes the extra hypothesis `mvp_indexed_okb`; new `mvp_nested_okb_indexed`.
- `genv_checked`: the discriminator between `nested_step` and `nested_tau_step` is now
  `mvp_copy_okb && mvp_deps_okb && mvp_indexed_okb` (same move as G7b-2). Both gates contained `mvp_indexed_okb`
  before, so on every block accepted before G7d-1 the third conjunct is true and the branch is unchanged; a block
  whose result indices pass only `mvp_indexed_capb` is a capture-mode block (interpreted by `nested_tau_step`, with
  or without captures). `nested_env_checked` proof adapted; final theorems untouched.

Tests (`ModelNestedEnvTests.v`; no existing verdict changed, so there is NO FLIP of an existing test; the shapes
below are new and were rejected before G7d-1 by `mvp_indexed_okb`, as their first component still shows).
`g7d_verdicts env md` = (`mvp_indexed_okb`, `mvp_indexed_capb`, `mvp_nested_okb`, `mvp_nested_cap_okb`):
`idx_res_fn_accepted_cap` (result index `idx_fn n`, an annotated application of a constant) = (false, true, false,
true); `idx_res_fn_env_ok`; `idx_res_poly_accepted_cap` (index type `polybox@{Set} nat`, result index `pbx n`) and
`idx_res_poly_fn_accepted_cap` (`pbx (idx_fn n)`) = (false, true, false, true). Rejected pins:
`idx_res_fn_bad_rejected` (wrong sort annotation on the application), `idx_res_poly_cstr_rejected` (R6),
`idx_res_app_indexed_cap_rejected` (lambda-headed application: `mvp_infer_app` has no `tLambda` case; the old
`idx_res_app_rejected`/`_cap` still hold).

NOT yet moved to the application-aware inference (still `mvp_infer` with `mvp_mono_inst`): the later-field checks
(`mvp_late_okb`, `mvp_orig_lead_okb`), the container-side checks shared by both modes (`mvp_copy_lead_okb`,
`mvp_copy_indices_okb`), and the key-argument checks of capture mode (`mvp_args_capb`, `mvp_beta_key_okb`,
`mvp_clamn_arg_mb`, capture binders). See "G7d-2" below / RESUME HERE.

#### Measured reach of D2 on the real block, and blocker B14 (prototype probes, 2026-11-10)

A proof-free prototype of the application-aware inference with the polymorphic oracle was run on the RE-ANNOTATED
typing block and environment (`$S/g7d1/Probe27.v`, `Probe28.v`):

- Result indices: of the four constructors that need the check (`type_Ind`, `type_Construct`, `type_Proj`,
  `type_Prim`) only `type_Construct` passes (it needs the polymorphic `list`). Over all 18 constructors the result
  indices infer on `type_Sort`, `type_Construct`, `type_Conv`, `type_Up`, `type_Raise`, `type_Lower`.
- Container index contexts: `ctx_inst` passes (`list term`, polymorphic instance only); `primitive_typing_hyps`
  fails (`prim_val term`); `All_local_env`, `conv_ctx_inst` pass; `All`, `All2i` pass only inside their parameter
  context (the G7e item).
- Container constructors: `ctx_inst` fields infer, its result indices do not; `primitive_typing_hyps` does not.
- Why `mvp_args_capb` fails on the two collected keys: for `ctx_inst` ONLY because `mvp_tele_okb` requires
  `mvp_univ_free` of the lambda telescope codomain `context -> term -> term -> Type@{l}` (obstacle U1); every other
  sub-check of the lambda key passes. For `primitive_typing_hyps` the codomain sort of the lambda differs from the
  sort of the container's parameter telescope (U2 below).

Three obstacle families, none of which D2 addresses:

- U1 (`mvp_univ_free` on telescopes and capture types that mention real levels). The requirement was a cheap way to
  get `wf_universes` and instance-invariance; on the real block every sort is a real level. Replace by a
  declared-levels test (`wf_universeb` against the global level set, decidable) where the proof only needs
  `wf_universes`; where it needs invariance under the key instance, `closedu 0` is already there. To be designed
  with G7e.
- U2 = NEW BLOCKER B14, implicit cumulativity of the source. The fully annotated system has no cumulativity rule
  (explicit `tUp`, rules `type_Up`/`type_Raise`/`type_Lower`), and `annotate` inserts no `tUp`. The quoted source
  uses cumulativity everywhere a monomorphic constant or inductive with a parameter `A : Type@{l}` is applied to
  `term : Type@{9-level max}` (`decl_type`, `subst_instance`, `rev`, `dtype`, `prim_val`, `context_decl`,
  `binder_annot name`, `predicate`, `branch`, `def`, `mfixpoint`), and where a container's predicate parameter
  sort differs from the block's sort (`primitive_typing_hyps`). These subterms are ILL-TYPED AS TRANSLATED in the
  fully annotated system: no gate extension can accept them, and `mvp_reannot` must not repair them (it would
  change the shape). Options: (i) a `tUp`-inserting elaborator on the setmodel side (untrusted, shape-changing: the
  shape pin `annot_erase` would have to become "equal up to `tUp`"), plus a `tUp` case in `mvp_infer_app` whose
  soundness needs `leq_sort` on the global constraints, i.e. a decidable sufficient test (level-subset, or a
  constraint-graph check); (ii) the same elaboration on the safechecker side when a faithful translation is written
  there (D1's alternative (a)); (iii) restate the gate on a system with cumulativity (excluded for now: "do not
  integrate any cumulativity branch"). This is a coordinator/user decision; nothing was implemented.
- U3 = B13 (capture sort vs container sort, recorded with G7d-0).
- plus δ (B3): `aname` vs `binder_annot name` (`type_Prod`/`Lambda`/`LetIn`/`App`), `context` vs `list context_decl`
  (`type_Case`).

So on the real block D2 moves `mvp_res_instb` on one constructor and the index context of `ctx_inst`; the machinery
is nevertheless the prerequisite of every option above (the `tUp` case would be one more case of `mvp_infer_app`).

### G7d-2 DONE (2026-11-10): copy-side lead/index checks and source-side order checks in capture mode

Every check below now exists in two forms selected by a boolean `app`: `false` is DEFINITIONALLY the pre-G7d check
(`mvp_infer` with `mvp_mono_inst`) and is the one the closed gate keeps; `true` uses `mvp_infer_app` with
`mvp_poly_inst` and is the one the capture gate and all soundness proofs use. Each has a proved `false -> true`
lemma, so nothing accepted before is lost and the closed gate accepts exactly what it did.

- `NestedMvpILead.v`: `Section Lead` takes `app` first; `mvp_lead_ic` is the selector; `mvp_lead_instb`,
  `mvp_lead_fieldb`, `mvp_lead_fieldsb`, `mvp_copy_lead_ctorb`, `mvp_copy_lead_okb`, `mvp_lead_ctorb_at` and
  their lemmas take `app` as first explicit argument; monotonicity `mvp_lead_instb_app`, `mvp_lead_fieldb_app`,
  `mvp_lead_fieldsb_app`, `mvp_lead_ctorb_at_app`, `mvp_copy_lead_okb_app`. New `mvp_copy_indices_capb`
  (container index contexts with `mvp_ctx_check_app .. mvp_poly_inst`), `_spec`, `mvp_copy_indices_capb_of_okb`;
  `mvp_copy_indices_okb` is unchanged.
- `NestedMvpTarget.v`: selectors `mvp_src_check app`, `mvp_src_ic app` (+ `mvp_src_check_app`, `mvp_src_ic_app`);
  `mvp_late_field0b/1b`, `mvp_late_fieldb`, `mvp_late_fieldsb`, `mvp_late_okb`, `mvp_orig_instb`,
  `mvp_orig_leadsb`, `mvp_orig_lead_okb`, `mvp_order_okb` and their lemmas take `app` first; monotonicity
  `mvp_late_fieldsb_app`, `mvp_orig_leadsb_app`, `mvp_order_okb_app`. Closed `mvp_container_okb` uses
  `mvp_copy_lead_okb false` and `mvp_copy_indices_okb`; capture `mvp_container_capb` uses `mvp_copy_lead_okb true`
  and `mvp_copy_indices_capb`; `mvp_copy_okb_capb` converts. `mvp_beta_key_okb` keeps `mvp_lead_ctorb_at false`
  (shared by both modes, meaning unchanged). `mvp_res_instb` untouched (G7d-1 gave it the twin
  `mvp_res_inst_appb`).
- `NestedMvpCtorTyping.v`, `NestedMvpBodyCheck.v`: consumers are stated at `true` / `_capb` and use
  `mvp_check_app_sound`, `mvp_inst_check_app_sound`, `mvp_ctx_check_app_sound` with `mvp_poly_inst_sound`. The
  move was mechanical because these soundness uses get `wf_universes` independently of `mvp_univ_free`.
- `ModelNestedStep.v`: closed `mvp_block_checksb` has `mvp_order_okb false`; `nested_target_step` converts with
  `mvp_order_okb_app`.
- `ModelNestedEnv.v`: closed `mvp_nested_block_checksb` has `mvp_order_okb false`, capture `mvp_nested_cap_checksb`
  has `mvp_order_okb true` (and `mvp_indexed_capb` from G7d-1). `mvp_nested_okb_of_cap` takes the two extra
  hypotheses `mvp_indexed_okb ..` and `mvp_order_okb false ..`; the `genv_checked` discriminator between
  `nested_step` and `nested_tau_step` is `mvp_copy_okb && mvp_deps_okb && mvp_indexed_okb && mvp_order_okb false`.
  Before G7d both gates contained these two checks in that (then only) form, so the branch taken on every
  previously accepted block is unchanged (same move as G7b-2); `genv_checked` is unchanged on blocks accepted
  before, and the final statements are untouched.

NOT moved (still `mvp_infer`/`mvp_mono_inst` in both modes): the key-argument checks `mvp_args_capb`
(`mvp_arg_capb`, `mvp_clamn_arg_mb`, `mvp_tele_okb`, `mvp_cap_binder_okb`, `mvp_cap_telescope_okb`) and
`mvp_beta_key_okb`. Their soundness derives `wf_universes` from `mvp_univ_free` (obstacle U1 of the previous
section), so moving them is the same work as lifting U1 and is part of the G7e design below, not a mechanical
`app` switch.

Tests (`ModelNestedEnvTests.v`; no existing verdict changed, no flip of an existing test in G7d-1 or G7d-2;
the calls `mvp_order_okb`/`mvp_late_okb` of the existing tests take `false`, same verdicts):
- new blocks: `pvec` (`pvec (A : Type0) : polybox@{Set} nat -> Type0`, constructors `pvnil : pvec A (pbx 0)`,
  `pvcons n a (v : pvec A (pbx n)) : pvec A (pbx (idx_fn n))`), `pvtree_block idx`
  (`Tree := leaf | node (n : nat) (v : pvec Tree idx)`), `idx_late_fn_block`, `avec` (index type `list A` over the
  container parameter).
- accepted in capture mode only: `pvtree_var_accepted_cap` (index `pbx n`), `pvtree_fn_accepted_cap`
  (index `pbx (idx_fn n)`), `idx_late_fn_accepted_cap` (late field `T (idx_fn n)`), `pvec_container_env_ok`,
  `pvec_copy_checks` (closed forms false, capture forms true).
- rejected pins: `pvtree_illtyped_rejected`, `pvtree_redex_rejected` (lambda-headed application: no reduction,
  G7e), `pvtree_cstr_rejected` (R6: constrained polymorphic declaration), `avec_param_index_rejected` (index type
  over a container parameter: G7e), plus the G7d-1 pins `idx_res_fn_bad_rejected`, `idx_res_poly_cstr_rejected`,
  `idx_res_app_indexed_cap_rejected`.
- observation (no test kept): a field `polybox@{Set} nat` is an inductive application, hence a container key and
  not a late field; such a block is accepted by the closed gate already, also over the constrained declaration.

#### Per-conjunct table on the re-annotated typing block after G7d-2 (probe `g7d2/Probe18s.v`, 77 s)

| check | G7d-0 | after G7d-2 (capture form) |
|---|---|---|
| `mvp_copy_indices` on `ctx_inst` | false | TRUE (`list term` through `mvp_poly_inst`) |
| `mvp_copy_indices` on `primitive_typing_hyps` | false | false (`prim_val term`: B14) |
| `mvp_copy_lead_okb` on both keys | false | false (`context_decl`/`prim_val` applied to `term`: B14) |
| `mvp_res_inst` on the 4 constructors that need it | 0 of 4 | 1 of 4 (`type_Construct`; `type_Ind`, `type_Proj`, `type_Prim` fail on B14) |
| `mvp_late_okb` | false | false (per constructor: only `type_Proj` fails) |
| `mvp_orig_lead_okb` | false | false (fails on `type_Ind`, `type_Construct`, `type_Proj`, `type_Prim`) |
| `mvp_args_capb`, `mvp_beta_key_okb` | false | false (not moved; U1 and B14) |
| `mvp_cap_sorts_okb` | false | false (B13) |
| `mvp_indexed`, `mvp_order`, `mvp_copy_capb`, gate | false | false |

Everything else is as in the G7d-0 table (20 failing fields in 14 of 18 constructors, `prim_array_hyps` the only
invalid copy constructor, `mvp_caps_okb`/`mvp_copies_recb`/`mvp_caps_closedb`/`mvp_containers_orderb`/all sort
checks except `mvp_cap_sorts_okb` true).

### G7e design pass (2026-11-10): STOPPED FOR A DECISION (E1-E4)

Written against the measured tables above (re-annotated block: 20 failing fields in 14 of 18 constructors; the
4 constructors with a recognised field fail on `mvp_args_capb`, `mvp_beta_key_okb`, `mvp_copy_lead_okb`,
`mvp_cap_sorts_okb`, `mvp_late_okb`/`mvp_orig_lead_okb`, `mvp_res_inst_appb`). The G7 milestone table assumed
that after G7d the class CI (3 fields) passes and that G7e (B3 + B6) then brings 17 more. The measurement shows
that four items stand BEFORE any field of the real block can pass, and that three of them are not in the B1-B12
list. Nothing below is implemented.

#### What the real block needs, in dependency order

1. **B14 (new): implicit cumulativity of the quoted source.** Monomorphic constants and inductives with a
   parameter `Type@{l}` are applied to `term : Type@{9-level max}` (`context_decl term`, `prim_val term`,
   `decl_type`, `subst_instance`, `rev`, `dtype`, `predicate`, `branch`, `def`, `mfixpoint`, `binder_annot name`,
   `leq_sort`/`eq_sort` through `t_`). The fully annotated system has no cumulativity rule; a lift is the explicit
   node `tUp s s' A` (rules `type_Up`, `type_Raise`, `type_Lower`), and `annotate` inserts none. These subterms
   are therefore ILL-TYPED as translated: no extension of the gate can accept them, and `mvp_reannot` (annotation
   slots only, shape preserved) cannot repair them. Hit by: result indices of 12 of 18 constructors, the lead
   and index checks of both real keys, the constructor `prim_array_hyps`, most constructor field contexts.
   Only the parameters of POLYMORPHIC inductives are already right (`list term` carries the sort of `term` as
   its instance, hence `ctx_inst`'s index context passes with `mvp_poly_inst`).
2. **U1: `mvp_univ_free` on key telescopes and capture types.** `mvp_tele_okb`, `mvp_clamn_mb`,
   `mvp_cap_binder_okb`, `mvp_arg_capb` demand that the term mention no universe level at all, because the
   soundness proofs get `wf_universes` for THREE environments (source, target, realised) from
   `mvp_univ_free_wf` (22 use sites in 5 files). The real key telescope `context -> term -> term -> Type@{l}`
   mentions a level. It is the only reason the `ctx_inst` lambda key fails `mvp_args_capb`.
3. **B13 (new): capture sort vs container sort** (`mvp_cap_sort_okb`: propositional, `Type0`, or syntactically
   the copy's sort). Real data: `context : Type@{max(Set, BasicAst.191, .790, .791)}` and
   `global_env_ext : Type@{Environment.8939}` captured into copies of sort
   `max(Set, BasicAst.191, .790, .791, EnvironmentTyping.1927)` (`ctx_inst`) and
   `max(Set, All_Forall.82, All_Forall.83)` (`primitive_typing_hyps`).
4. **B3 (δ at the type level), small form**: `aname` vs `binder_annot name`, `context` vs `list context_decl`
   in result indices and field contexts (syntactic `==` of an inferred type against a declared one up to
   unfolding a constant).
5. **B3 + B6 proper** (the original G7e): the keys of classes W, L, A1-A3 are `fun .. => lift_typing0 (..) ..`,
   `on_def_type ..`, `on_def_body ..`, `on_obligation ..`; after β, δ (`lift_typing0`, `lift_sorting`, `on_def_*`,
   `on_obligation`) and ι on constructor-headed judgments (`j_vass_s na t s` in the container constructors) they
   are chains `prod ∘ sigT ∘ prod ∘ Box` over the block: B6 inner-container chains.
6. **Index types over container parameters** (moved from G7d): `All (A : Type) (P : A -> Type) : list A -> Type`,
   `All2i`. `mvp_ctx_check_app` runs the index context in the EMPTY context; it has to run in the container's
   parameter context, and the copy (parameters specialised to closed keys/captures) has to instantiate it. The
   prototype probe shows `All`/`All2i` index contexts pass in the parameter context (pin today:
   `avec_param_index_rejected`).

#### Open choices

**E1. Where does βδι normalisation live, and what does the gate accept?** The hard rule "no fuel" excludes a
total normaliser inside the gate (βδι is not structurally recursive).
- (a) *Untrusted preprocessing + checked trace.* An elaborator (outside the gate, like `mvp_reannot`) produces
  the normalised block together with a reduction trace per rewritten subterm; the gate checks each trace by
  structural recursion on the trace (β step, δ step of a constant found in `rest`, ι step on a
  constructor-headed scrutinee, congruence) and proves `Σ ;;; Γ |- t ≡ t'` from it. The gate then accepts the
  ORIGINAL block and compiles the NORMALISED view; needs "convertible field types give the same inductive
  reading" on the source side (a transfer lemma between two blocks that differ by conversion of field types).
  Largest proof effort, no change of what the final theorem is about.
- (b) *Normalise before the gate, accept the normalised block.* The preprocessing rewrites the block's fields
  to normal form and the gate sees only the normalised block (no trace, no conversion proof). The final
  theorems then speak about the normalised declaration, which is a different (convertible) inductive from the
  quoted one: unlike `mvp_reannot`, this is not pinned by a shape lemma. Cheapest; it moves the question "is
  this the same inductive" outside the formal statement.
- (c) *Normalise at quoting time* (safechecker side / Rocq-level `Eval` of the inductive's fields before
  `annotate`): same reading as (b), nothing in setmodel; outside this worktree's remit.
- Recommendation: (a) restricted to the three step kinds above with traces produced by an untrusted
  setmodel-side function, developed first on the hand-built shape `P := fun x => prod (T x) unit` under a
  δ-constant; fall back to (b) only as a measuring device (to obtain the next honest table quickly), never in
  the final statements.

**E2. B14: who inserts the lifts?**
- (i) setmodel-side untrusted elaborator `mvp_lift_elab` inserting `tUp`/`Raise`/`Lower` nodes, plus a `tUp`
  case in `mvp_infer_app` with a decidable `leq_sort` test (see E4). It CHANGES THE SHAPE of the block, so the
  `annot_erase` pin does not apply; a second eraser (`tUp s s' A -> A`, and the term-level lifts) would pin
  "same inductive up to lifts".
- (ii) the same elaboration on the safechecker side (a faithful Template -> annotated translation); makes D1's
  pass redundant as well. Not editable from here.
- (iii) a typing judgment with cumulativity: excluded by the standing rule (no cumulativity branch).
- Recommendation: decide between (i) and (ii) at the coordinator level; (i) is feasible here and is the same
  kind of object as `mvp_reannot`, but it is an elaborator for the whole cumulativity discipline of the target
  system (term-level `Raise`/`Lower` included), not a local patch, and what the final theorem says about the
  quoted `typing` then depends on the eraser being accepted as the notion of "same declaration".

**E3. U1.** Replace `mvp_univ_free t` by `mvp_univ_free t || wf_universes (rest, φ) t` (boolean, computed
against the global levels of `rest`), with one lemma transporting `wf_universes` along the three environment
extensions used by the proofs. `old || new`, closed gate unchanged; no design alternative seen. Can be done
before any decision (it is independent of E1, E2, E4); measured gain on the real block: the `ctx_inst` lambda
key then passes `mvp_args_capb`.

**E4. B13 and the `leq_sort` test** (also needed by E2 (i) for `tUp`).
- (i) syntactic level-subset test (`max L <= max L'` when `L ⊆ L'`): accepts `context` in `ctx_inst`, nothing
  else on the real block.
- (ii) entailment against the declared constraints through the verified graph of `MetaRocq.Common.uGraph`
  (`check_leqb_sort` with its correctness lemma; needs the graph of `rest`'s universes built once and the
  invariant `is_graph_of_uctx`): accepts every true inequality; whether `global_env_ext`/`context` are below the
  sort of `primitive_typing_hyps`' copy in the declared constraints has to be measured (if not, the copy's sort
  must be raised: (iii)).
- (iii) compile the copies at a sort that dominates the captures by construction (the source block's sort, or
  `max` of the container sort and the capture sorts): changes the compiled target of capture-mode copies with
  non-`Type0` captures, all rejected today, so allowed; needs the positivity/typing proofs of the copy at the new
  sort.
- Recommendation: (iii) with the `max` sort if the copy's sort is free in the compiler (it is today
  `subst_instance` of the container's sort), otherwise (ii); (i) is not worth a stage of its own.

#### Proposed order once decided

E3 (U1) -> E4 (B13) -> index contexts in the parameter context (item 6; no open choice, `old || new` on
`mvp_copy_indices_capb`) -> E2 (B14) -> small B3 (item 4, by the E1 mechanism) -> B3 + B6 proper. The first
three are implementable and testable on hand-built shapes without waiting for E1/E2; they move no constructor
of the real block to "accepted" because every one of the four constructors with a recognised field also fails
on B14. The first constructor that can pass after E2 + E3 + E4 is `type_Construct`/`type_Ind` (class CI,
`ctx_inst`), provided `mvp_beta_key_okb` and `mvp_late_okb` pass once their B14 sites are lifted (to be
re-measured then).

### G7e-1 DONE (2026-11-10): E3 (U1), declared universe levels in key telescopes and capture types

Coordinator decisions on the design pass above: E3 go; E4 = option (iii) with the `max` sort, guarded so that
no compiled target of a block accepted today changes; item 6 go; E2 (B14) NOT decided (the user was asked),
nothing implemented for it; E1 out of scope.

**What E3 is.** Every place of the copy checks that asked `mvp_univ_free t` (key telescopes, lambda domains,
closed key arguments, index arguments of keys, capture types, product domains of the β-checks) now asks
`mvp_ufreeb ue t`, where `ue : option LevelSet.t`:
`mvp_ufreeb None t` IS `mvp_univ_free t` (by reflexivity, `mvp_ufreeb_none`), and
`mvp_ufreeb (Some L) t = mvp_univ_free t || mvp_levels_okb L t` (`NestedMvpInfer.v`).
`mvp_levels_okb L t` is the declared-levels test: on the same term fragment as `mvp_univ_free` (`tRel`,
`tSort`, `tProd`, `tConst`, `tInd`, `tConstruct` with their arguments), every sort is a `Type` sort and every
level of every sort and instance belongs to `L`.

**Deviation from the design text, and why (no open choice left).** The design said
`mvp_univ_free t || wf_universes (rest, φ) t`. That test cannot be evaluated by the gate: the gate
(`mvp_env_okb`, `mvp_nested_cap_okb`) sees only `global_declarations`, not the global universe set, and giving
it the universe set (or a `checker_flags`, which `wf_universes` depends on through `on_sortb`) would change the
hypothesis `mvp_env_okb Σ.1.(declarations)` of the three final theorems (stop rule (c)). So the level set is
computed from declarations: `mvp_levels md cmd` = `lzero` plus every NON-VARIABLE level occurring in the
arities and constructor types of the source block `md` and of the container `cmd` (`mvp_lv`, a partial
traversal: `tSort`, `tProd`, `tLambda`, `tLetIn`, `tApp`, `tConst`, `tInd`, `tConstruct`, `tUp`; other
constructors contribute nothing, which only makes the set smaller). The proofs get exactly the `wf_universes`
they need: `mvp_ufreeb_wf Σ ue t : mvp_ue_ok ue (global_ext_levels Σ) -> mvp_ufreeb ue t -> wf_universes Σ t`,
and the set is declared because the two blocks are well typed: `mvp_lv_block_sub` (source block, from `wf Σ0`,
freshness, `on_udecl`, `on_inductive`), `mvp_lv_block_declared` (a declared block of a well-formed
environment), combined in `mvp_key_levels k cmd : mvp_container D k = Some cmd ->
LevelSet.Subset (mvp_levels md cmd) (global_levels Σ0.(universes))` (`NestedMvpCtorTyping.v`; monomorphic
levels are never in `levels_of_udecl`, so membership in `global_ext_levels` of a well-universed term gives
membership in `global_levels`). Why both blocks: key arguments and capture types are subterms of `md`, the
β-check domains and telescopes come from fields of `cmd`.

**`old || new`, at container level.** `mvp_container_capb_at ue Σ kn k cmd target md` is the former body of
`mvp_container_capb` with `ue` threaded;
`mvp_container_capb Σ kn k cmd target md := if mvp_container_capb_at None .. then true else
mvp_container_capb_at (Some (mvp_levels md cmd)) ..` (same signature as before; the `if` keeps the level set
unevaluated for every key accepted before, `vm_compute` being strict on `orb`).
`mvp_container_capb_of_old : mvp_container_capb_at None .. -> mvp_container_capb ..`. `mvp_key_ue` names the
`ue` actually used (`None` if the old check passes) and `mvp_copy_capb_spec` states the argument and β checks
at `mvp_key_ue`. `mvp_copy_capb`, `mvp_copy_okb`, the gates and `genv_checked` keep their signatures and
bodies. The CLOSED forms (`mvp_container_okb`, `mvp_copy_okb`, `mvp_args_okb None`, `mvp_beta_key_okb None`)
are instantiated at `None`, hence definitionally the pre-E3 checks.

**Per layer.**
- `NestedMvpInfer.v`: `mvp_lv_univ`/`_sort`/`_inst`, `mvp_lv`, `mvp_univ_okb`, `mvp_sort_okb`,
  `mvp_levels_okb`, `mvp_ufreeb` (+ `_none`, `_mono`, `_wf`), `mvp_ue_ok`, `mvp_lv_sub` (levels of a
  well-universed term are global), `mvp_lv_body`, `mvp_lv_block`, `mvp_levels`.
- `NestedMvpTarget.v`: `ue` is the first variable of `Section CopyChecks` and `Section BetaChecks`; every check
  defined there that tested `mvp_univ_free`, and everything built on them, takes `ue` first (their `_inv`
  lemmas take one more argument). New `mvp_container_capb_at`, `mvp_key_ue`, `mvp_key_ue_ok`,
  `mvp_container_capb_of_old`, `mvp_container_capb_ue`.
- `NestedMvpCtorTyping.v`: `Section Blocks` (`mvp_lv_block_sub`, `mvp_lv_block_declared`), `mvp_key_levels`,
  `mvp_key_hue`; `Section Copy` has `ue` and `hue : mvp_ue_ok ue (global_ext_levels Σ)` and uses
  `mvp_ufreeb_wf Σ ue _ hue` where it used `mvp_univ_free_wf`; `mvp_beta_red_typed` takes `ue hue`.
  `mvp_copy_arity_wf_caps` now also depends on `hud` and `fkn` (`NestedMvpBodyCheck.v` call adapted).
- Model: `ModelNestedTauSource.v` (`KeyFit` has `ue`, `hue`; `TContainer` has the hypothesis
  `keys_levels : forall k cmd, In k (mvp_keys ..) -> mvp_container rest k = Some cmd ->
  LevelSet.Subset (mvp_levels md cmd) (global_levels univs)`, next to `keys_consistent`),
  `ModelNestedTauNewInd.v` (same hypothesis, passed on), `ModelNestedEnv.v` (discharges it with
  `mvp_key_levels`, exactly as `keys_consistent` is discharged from the typing layer),
  `ModelNestedTauCert.v` (`ue := mvp_key_ue ..`), `ModelGenericBlockRealization.v`
  (`mvp_closed_arg_mem ue hue`), and the closed-mode files at `None` (`ModelNestedSourceTransfer.v`,
  `ModelNestedMvpCorr.v`, `ModelNestedMvpParsFit.v`).
- Statements of `checked_sprop_consistency`, `checked_prop_consistency`, `checked_empty_inductive`: unchanged.

**Restrictions (all decidable, all on blocks rejected before E3).** The new alternative accepts only `Type`
sorts (a `Prop`/`SProp` sort in a key telescope or capture type is refused, as `mvp_univ_free` refuses it),
only the term fragment of `mvp_univ_free`, and only non-variable levels (universe variables are refused: `L`
contains none; capture mode is monomorphic anyway). A level is accepted only if `mvp_lv` finds it in `md` or
`cmd`, which is the case for every term the checks look at that lies in the traversed fragment.
NOT done in E3: the key-argument checks still use `mvp_check`/`mvp_mono_inst` (not `mvp_check_app`,
`mvp_poly_inst`); that is B14-adjacent and was not in the decided scope.

**Tests** (`ModelNestedEnvTests.v`, hand-built): `ubox (P : Type@{u} -> Type@{u+1}) := ub (A : Type@{u})
(p : P A)`, `Tree := leaf | node (b : ubox (fun _ : Type@{u} => Tree))`, parametrised by the lambda domain.
`ue3_level_accepted`: with domain `Type@{u}` the pre-E3 capture copy check (`ue3_old_capb`, every key at
`None`) is false and `mvp_copy_capb`, the capture gate and `mvp_env_okb` are true: this is the only verdict
E3 changes, and it is the feature. `ue3_type0_unchanged` (domain `Type0`: true before and after),
`ue3_prop_rejected`/`ue3_prop_env_rejected` (domain `Prop`: refused before and after). The closed gate refuses
all three, as it refuses `pbox`. No existing test verdict changed (the test file compiled unmodified before
the new tests were added).

**Measured on the re-annotated typing block** (`g7e/ProbeE.v`, 102 s): `mvp_args_capb` on `ctx_inst` goes
false -> TRUE (its lambda key `fun Γ t T => typing Σ Γ t T` over `context -> term -> term -> Type@{l}` now
passes; this was the only U1 site of that key). `primitive_typing_hyps`: `mvp_args_capb` still false (two of
its four arguments fail in both modes, B14). `mvp_beta_key_okb` false for both keys in both modes (B14).
Every other conjunct as in the G7d-2 table. `Print Assumptions checked_sprop_consistency`: unchanged
(27 IZFU `Z.*` parameters, primitive Int63/Float/String axioms).

### G7e-2 DONE (2026-11-10): E4 (B13), the sort of a copy with captures (option (iii), `max` sort)

Decision E4: option (iii), guarded so that nothing accepted before changes. Implemented as decided; the
inequalities were all obtained WITHOUT any `leq_sort` decision against the constraint graph (see "Sort
inequalities" below).

**What changed, by layer.**
- Compiler (`NestedMvpCompile.v`). `mvp_cap_sort_okb`/`mvp_cap_sorts_okb` moved here (from `NestedMvpTarget.v`)
  and became the COMPILER's switch. `mvp_sort_lift caps s` = fold of `Sort.sup` over the capture sorts, on
  `sType` only (other sorts untouched); `mvp_cap_sort caps ui cmd s := if mvp_cap_sorts_okb caps ui cmd then s
  else mvp_sort_lift caps s`; `mvp_key_sort k cmd s` is that at the captures of the key. The copy body has
  `nbv_sort := mvp_key_sort k cmd (ind_sort b)@[ui]`. Since there is no implicit cumulativity, every sort
  ANNOTATION that names the sort of a copy follows it: the field of a source constructor that is an occurrence
  of the key (`mvp_orig_sort`/`mvp_orig_sorts`, positional pre-pass on the constructor arguments), the
  recursive field of a copy and the codomain sort of a pi field of a copy (`mvp_copy_sort`/`mvp_copy_sorts`,
  `mvp_copy_field_m` pi case). `mvp_fields` itself is unchanged (the field list is pre-transformed, as
  `mvp_inst_sorts` already did). All of it is under the `if`, so it is literally the previous value when the
  capture sort test passes.
- Unchanged-target lemma. `mvp_compile_ref` (end of `Section Compile`) is the compiler as it was before E4
  (reference only). `mvp_compile_ref_eq` (`NestedMvpTarget.v`): `mvp_compile = mvp_compile_ref` whenever every
  key with a container passes `mvp_cap_sorts_okb`. `mvp_copy_g7e1_capb` is the capture copy check as it was
  before E4; `mvp_copy_g7e1_capb_capb` (old implies new) and `mvp_compile_g7e1_unchanged`
  (`mvp_copy_g7e1_capb .. -> mvp_compile .. = mvp_compile_ref ..`): the compiled target of every block that
  passed the capture copy check before E4 is unchanged. `mvp_compile_closed_unchanged`: same for the closed
  gate (no captures).
- Gate (`NestedMvpTarget.v`). `mvp_container_capb_at` lost its last conjunct `mvp_cap_sorts_okb` (so `old ->
  new` is a projection: `mvp_container_capb_at_of_g7e1`); `mvp_copy_capb_sorts` is gone. The closed gate is
  literally unchanged. NO new restriction was needed: non-propositionality of the copy bodies and of the source
  bodies comes from checks that were already there (`copy_body_ishape`, `mvp_source_okb`).
- Typing (`NestedMvpCtorTyping.v`). New `Section SortLift` (P1-P4 below, `mvp_sort_lift_wf`,
  `mvp_cap_sort_relevance`, the four `mvp_arg_smaller_lift_*`); `lift_typing_resort`; `copy_key_sort_wf`,
  `copy_key_sort_rel`, `mvp_copy_sort_wf`; `orig_occ_typed` concludes at `mvp_key_sort ..`; `mvp_fields_typed`,
  `copy_fields_typed`, `copy_fields_lead`, `copy_ncc_typed`, `mvp_copy_ncc_typed` are stated on the re-sorted
  field lists / the key sort.
- Body check (`NestedMvpBodyCheck.v`). `mvp_check_ind_sorts_gen`, `mvp_original_universes_smaller` (P3),
  `mvp_copy_universes_smaller` (P1, P2, P4); `mvp_copy_body_check` splits on `mvp_cap_sorts_okb`: true = the
  former proof on identities, false = the lifted sort.
- Model. Closed path (`ModelNestedMvpCorr`, `ModelNestedSourceTransfer`, `ModelNestedNewInd`): the captures are
  empty, so the re-sorting is the identity (`mvp_capfree_key_sort`, `ST.ctor_orig_sorts`). Capture path: the
  semantic checks read only the TYPES of the fields (`tau_fields_okb_types`, `sfields_corr_types`,
  `mvp_fields_types`); `ModelNestedTauCert` is restated on `mvp_copy_sorts`/`mvp_key_sort` and uses
  `mvp_cap_sort_propositional`. No statement of `ModelNestedEnv.v` or `NestedEnvConsistency.v` changed.

**Sort inequalities (graph-free).** With `lift := mvp_sort_lift caps`, all proved from `val_sup` and `lia`
(`unfold_univ_rel`), the existing `leq_universe_sup_l/_r/_mon`, and hypotheses that were already there:
- P1 `mvp_sort_lift_cap`: every capture is `constructor_arg_smaller` than `lift (sType u)` (by construction).
- P2 `mvp_sort_lift_le`: `sType u <= lift (sType u)`; by transitivity the container's own (instantiated) field
  bounds carry over to the copy.
- P3 `mvp_sort_lift_lub`: `lift (sType u) <= s` from `sType u <= s` and every capture below `s`. Used for the
  source body holding the copy as a field: `sType u <= s` is the source's own `check_ind_sorts` (the occurrence
  field), and the captures are EARLIER FIELDS of the same source constructor (`mvp_caps_okb_spec`), so their
  bounds are in the same `check_ind_sorts`. This is the least-upper-bound property of `sup`, no graph query.
- P4 `mvp_sort_lift_mon`, `mvp_sort_lift_pi`: recursive and pi fields of a copy (`lift a <= lift b` from
  `a <= b`; `sort_of_product s1 (lift x) <= lift b` from `sort_of_product s1 x <= b`).
- `mvp_sort_lift_wf`: the lifted sort is well formed (capture sorts from the typed capture telescope).

**Tests** (`ModelNestedEnvTests.v`, `sbox_in`/`stree_in`/`e4_*`): `sbox (P : nat -> Type@{s}) : Type@{s}`,
`T : Type0 -> Type@{t}` with `node (A : Type0) (b : sbox (fun _ => T A)) : T A`. `e4_lifted_accepted`
(`s = t = Type2`: refused before E4, accepted now, copy compiled at `sup(Type2, Type1)`; this is the only
verdict E4 changes), `e4_equal_unchanged` (`Type1`: accepted before and now), `e4_illtyped_rejected`
(`s = Type2`, `t = Type3`: stays refused), `e4_lifted_env_ok`, `e4_illtyped_env_rejected`,
`e4_equal_target_unchanged` and `e4_pbox_cap_target_unchanged` (`mvp_compile = mvp_compile_ref` by computation),
`e4_pbox_cap_old_check`. No existing test verdict changed.

**Measured on the re-annotated typing block** (`g7e/ProbeE.v`, 142 s, output `g7e/pE4.out`). Every line of the
table after G7e-1 is unchanged. `mvp_cap_sorts_okb` is false for both keys, as before, but it is no longer a
gate conjunct: the copies are now compiled at the lifted sort (`ctx_inst`: 5 -> 6 level expressions,
`primitive_typing_hyps`: 3 -> 7). Remaining failing conjuncts of `mvp_container_capb_at`: `ctx_inst` = lead
(B14) and beta key (B14); `primitive_typing_hyps` = args, lead, indices (B14) and beta key. Copy constructors
valid except `prim_array_hyps`. `Print Assumptions checked_sprop_consistency`: unchanged (27 IZFU `Z.*`
parameters, primitive Int63/Float/String axioms).

### Item 6 (index contexts over container parameters): analysis and scoped plan (2026-11-10; IMPLEMENTED since, see "Item 6 DONE" below)

The run stopped before item 6 (context budget). Nothing of it is in the code; the pin
`avec_param_index_rejected` is unchanged. The analysis below replaces the one-line description in the G7e design
pass, which under-described the work ("no open choice" is true for the decision, not for the size).

**Findings.**
1. The compiler ALREADY instantiates the copy's index context at the key (`mvp_copy_index_binder`,
   `mvp_copy_cindices`: `subst (rev k.2) i t@[ui]`), so item 6 needs NO compiler change and cannot change a
   compiled target. Only checks and proofs change.
2. Write `I := bc.(ind_indices)` and `J k bc := subst_context (rev k.2) 0 I@[ui]` (the copy's index context,
   `mvp_copy_indices_context`). Key arguments live in `md.(ind_params) ,,, Γc` (block parameters and captures),
   and a "rel" key argument IS a block parameter, so `J` is in general NOT closed. About twelve lemmas of
   `Section Copy` (`NestedMvpCtorTyping.v`: `copy_indices_wf`, `copy_indices_facts`, `copy_arity_wf`,
   `copy_target_tele`, `copy_index_inst`, `orig_index_inst`, `orig_occ_typed`, and their users down to
   `mvp_copy_arity_wf_caps`; `NestedMvpBodyCheck.v` 412-526) use the closedness of `I` (identity of the key
   substitution, `closed_ctx_lift`, `closed_tele_subst_k`).
3. The ORIGINAL side has to change too: `mvp_orig_instb` (`NestedMvpTarget.v`, part of `mvp_orig_lead_okb`,
   hence of `mvp_indexed_capb`, a different gate conjunct from `mvp_copy_capb`) checks the index arguments of a
   source occurrence against `rev I@[u]`, the closed telescope. With a parameter-dependent `I` that telescope
   is ill-scoped in the source context; it must be `rev (J k bc)` with `k` the key of the occurrence (the
   callers have `mvp_occurrence .. = Some (ind, k)`).
4. Item 6 has no effect on the two keys of the real typing block today: `ctx_inst` already passes
   `mvp_copy_indices_capb`, and `primitive_typing_hyps` fails it on B14.

**Scoped plan (recommended; a restriction, decidable, applying only to blocks rejected today).** Require the
INSTANTIATED context `J k bc` to be closed and to check in the EMPTY context. This covers
`All term P : list term -> Type` and `All2i` at closed type arguments (a container parameter that occurs in an
index type must be instantiated by a closed key argument); a block parameter or a capture in an index type
stays rejected.
- Copy check, per key, inside `mvp_container_capb_at`: `mvp_copy_indices_capb Σ cmd || forallb (fun bc =>
  <I is made of assumptions> && mvp_ctx_check_app lk mvp_poly_inst [] (J k bc) && <mvp_ufreeb ue on the types
  of J, for wf_universes>) cmd.(ind_bodies)`. `old -> new` is the left injection.
- Proofs: replace the hypothesis `mvp_ctx_check_app .. [] bc.(ind_indices)` of the Section Copy lemmas by a
  package about `J` (closed, `wf_local Σ J`, assumptions, `nested_binders_context (mvp_copy_indices k bc) = J`)
  and `subst_instance ui bc.(ind_indices)` by `J` in their statements. The old check gives the package with
  `J = I@[ui]` (`closed_ctx_subst`); the new one gives it by `mvp_ctx_check_app_sound`.
- `copy_index_inst` is the one real generalisation: the lead check runs against `rev (lift_context #|Λ| 0 I)`
  (no `closed_ctx_lift` any more), `copy_lead_inst` transports it to `mapi (subst σ (#|Λ| + i) ∘ @[ui])`, and
  `commut_lift_subst_rec` turns that into the lift of `J`, which is `J` because `J` is closed.
- Original side: telescope `rev (J k bc)`. For `old -> new` at the gate one needs "the old copy check makes `I`
  closed" as a SYNTACTIC fact (no typing is available in a boolean lemma): prove
  `mvp_infer_app lk oki Γ t = Some T -> closedn #|Γ| t` (there is no such lemma today; `NestedMvpInfer.v` 465)
  and `mvp_ctx_check_app lk oki [] Δ -> closedn_ctx 0 Δ`. Proposed form of the check: telescope
  `if closedn_ctx 0 I then rev I@[u] else rev (J k bc)`, which is literally the old check when `I` is closed;
  the gate-level `old -> new` then follows from the syntactic lemma. A plain `old || new` on `mvp_orig_instb`
  is NOT sound (old original check with new copy check would type the index arguments against an ill-scoped
  telescope).
- Model layer: no use of `mvp_copy_indices_capb`, `mvp_ctx_check` or `mvp_orig_instb` was found
  (`tau_copy_realization` is fiberwise in the indices); expected impact small, not verified.
- Tests: `avec_param_index_rejected` flips if its key instantiates `A` by a closed type; add a rejected shape
  with a block parameter in the index type.
The general (non-closed `J`) version additionally needs the de Bruijn form of `copy_target_tele` and a syntactic
relation between a key and the actual arguments of its occurrences; it is not needed for `All`/`All2i` at
closed types and is not recommended now.

### Per-conjunct table on the re-annotated typing block after G7e-1 + G7e-2 (2026-11-10)

Probe `g7e/ProbeE.v` (run with `g7e/one2.sh`, 142 s, output `g7e/pE4.out`). Two keys, `ctx_inst` (arguments:
lambda with 3 binders, rel) and `primitive_typing_hyps` (rel, lambda with 4 binders, rel, rel), 2 captures each.

| conjunct of `mvp_container_capb_at` | `ctx_inst` | `primitive_typing_hyps` | note |
|---|---|---|---|
| `closedu_instance` | true | true | |
| `mvp_args_capb` (universe-free only) | false | false | |
| `mvp_args_capb` (declared levels, E3) | **true** | false | E3 moved `ctx_inst`; the other fails on B14 (2 of 4 arguments) |
| recursive fields / recursive sorts | true / true | true / true | |
| `mvp_copy_lead_okb true` | false | false | B14 |
| `mvp_copy_indices_capb` | true | false | B14 |
| `mvp_beta_key_okb` | false | false | B14 |
| capture sorts (`mvp_cap_sorts_okb`) | false | false | E4: no longer a gate conjunct; copies compiled at the lifted sort (5 -> 6 and 3 -> 7 level expressions) |

Block-level: `mvp_caps_okb`, `mvp_copies_recb`, `mvp_caps_closedb`, `mvp_containers_orderb` true;
`mvp_cap_telescope_okb` true for both keys; `mvp_occ_sorts_okb` true for all 18 constructors; copy constructors
valid except `prim_array_hyps`; `mvp_late_okb` false (only `type_Proj`); `mvp_orig_lead_okb` false (`type_Ind`,
`type_Construct`, `type_Proj`, `type_Prim`); `mvp_res_inst` (app form) true on `type_Sort`, `type_Construct`,
`type_Conv`, `type_Up`, `type_Raise`, `type_Lower`; `mvp_copy_okb`, `mvp_copy_capb`, `mvp_order_okb`,
`mvp_indexed_okb/capb` and the gate false. Compared with the table after G7d-2: `mvp_args_capb` on `ctx_inst`
false -> true (E3), B13 removed from the gate (E4), nothing else moved; no real constructor moved to accepted,
as the design pass predicted (everything left fails on B14, plus E1 for the fields that are not keys yet).

### Item 6 DONE (2026-11-10): index contexts over container parameters, scoped version (closed instantiated context)

Decision (coordinator): the scoped version of the plan above. A container body's index context
`I := bc.(ind_indices)` may now mention the container's parameters, provided the context instantiated at the
key, `J k bc := subst_context (rev k.2) 0 I@[k.1.2]` (`mvp_key_indices`), is CLOSED and well formed in the
EMPTY context over `rest`. This covers `All`-like containers at closed types (`allv nat Tree l`). Capture mode
only; the closed gate is literally unchanged.

**Restriction (new, decidable, applies only to blocks rejected before item 6).** After instantiation at the
key, no index type may mention a block parameter, a capture, or the block itself: `J` is checked by
`mvp_ctx_check_app (lookup_global rest) mvp_poly_inst [] J`, i.e. in the empty local context and with the
lookup of `rest` (which does not contain the block), plus `mvp_ufreeb ue` on its types (universe mode of the
key, as for key telescopes since G7e-1). Pinned by `cvec_cap_rejected` (a capture inside an index type: every
other container conjunct is true, only the index-context conjunct is false) and by `item6_key_restriction`
(key-level: open variable in the index type / the block in the index type / variable outside the index type =
false / false / true). A container parameter that occurs in an index type must therefore be instantiated by a
closed term over `rest`; the general (non-closed) version is a larger design (the twelve Section Copy lemmas
would have to carry `md.(ind_params) ,,, Γc`), not started.

**Differences from the five-step plan of the previous RESUME HERE** (all on the safe side):
- Step (1), the syntactic closedness lemmas for `mvp_infer_app`, is NOT needed and was not written. The
  original-side telescope is `mvp_occ_index_tele Σ k u bc := rev (if <old check on I> then I@[u] else J k bc)`
  with the test being the old boolean `mvp_ctx_check_app (lookup_global Σ) mvp_poly_inst [] I` itself, not
  `closedn_ctx 0 I`. When the old check holds, `I` is closed (semantically, from soundness) and the two
  telescopes agree; when it fails the block was rejected before. The gate-level `old -> new` is then a
  rewrite of the `if`.
- Step (4): `mvp_orig_instb` is NOT edited (it is shared with the closed gate through `mvp_order_okb false`).
  A new family carries the key: `mvp_orig_inst_ixb`, `mvp_orig_leads_ixb`, `mvp_orig_lead_capb`,
  `mvp_order_capb`. As the plan warned, a plain `old || new` is unsound here, and the formulation is not of
  that form: `mvp_order_capb` replaces `mvp_order_okb true` in the capture gate, with
  `mvp_order_capb_of_old : (forall key, old index check of its container) -> mvp_order_okb true -> mvp_order_capb`.
  The premise is supplied by the OLD copy check, which every block accepted before satisfied
  (`mvp_order_capb_of_g7e2`, `mvp_order_capb_of_closed`).

**Layers.**
- `NestedMvpILead.v` (end of file): `mvp_key_indices`, `mvp_copy_ixb ue Σ k bc := <old check on I> ||
  (<check on J in []> && forallb (mvp_ufreeb ue) (types of J))`, `mvp_copy_indices_keyb ue Σ k cmd` (per key,
  all bodies), `_spec`, `mvp_copy_indices_keyb_of_capb` (old -> new), `mvp_occ_index_tele`.
  `mvp_copy_indices_okb` / `mvp_copy_indices_capb` (body level, key independent) are unchanged and still used
  by the closed gate and as the "old" side.
- `NestedMvpTarget.v`: the sixth conjunct of `mvp_container_capb_at` is `mvp_copy_indices_keyb ue Σ k cmd`.
  The literal previous body is `mvp_container_g7e2_capb_at` (and `mvp_container_g7e2_capb`,
  `mvp_copy_g7e2_capb`), with `mvp_container_capb_at_of_g7e2`, `mvp_copy_g7e2_capb_capb` (old -> new),
  `mvp_copy_g7e2_capb_indices`, `mvp_copy_g7e1_capb_g7e2`; `mvp_container_g7e1_capb_at` is now defined over the
  g7e2 form, so `mvp_compile_g7e1_unchanged` keeps its meaning. `mvp_copy_capb_spec` exposes
  `mvp_copy_indices_keyb (mvp_key_ue ..) Σ k cmd`. Order side: the family above, `mvp_orig_lead_capb_spec`,
  `mvp_order_capb_of_old`, `_of_g7e2`, `_of_closed`.
- `NestedMvpCtorTyping.v`: general lemmas `rev_lift_context_nth`, `rev_subst_context_nth`,
  `mvp_key_indices_nth`, `_length`, `_assumptions`. Section Copy: the per-body hypothesis is
  `mvp_copy_ixb ue D k bc` and the statements speak about `mvp_key_indices k bc` instead of
  `subst_instance ui bc.(ind_indices)`. Base lemma `copy_ix_facts` (assumptions of `I`; `closedn_ctx 0 J`;
  `wf_universes Σu` of `I`; `wf_local Σ J`; `old check -> J = I@[ui]`): old branch as before plus
  `closed_ctx_subst`; new branch by `mvp_ctx_check_app_sound` at `Σ` with `mvp_ufreeb_wf`.
  `copy_occ_index_tele : mvp_occ_index_tele D k ui bc = rev J`. `copy_index_inst` is the real generalisation:
  the lead check is against `rev (lift_context #|Λ| 0 I)` in the container's parameter context (unchanged
  check `mvp_copy_lead_okb`, whose telescope `mvp_index_tele` already had this form), and the result is
  transported to `rev J` by `commut_lift_subst_rec` and closedness of `J` (no `closed_ctx_lift` on `I` any
  more). `orig_index_inst`, `orig_occ_typed` (hypothesis `mvp_orig_inst_ixb ..`), `copy_target_tele`,
  `copy_arity_wf`, `copy_cap_index_inst(_lift)`, `copy_fields_typed` adapted; after `End Copy` the seven
  `hord` hypotheses are `mvp_order_capb D kn target md`.
- `NestedMvpBodyCheck.v`: `hord : mvp_order_capb ..`; `mvp_compiled_target_environment` and
  `mvp_compiled_target_model` take `mvp_order_capb rest kn target md`.
- `ModelNestedEnv.v`: the order conjunct of `mvp_nested_cap_checksb` is `mvp_order_capb rest kn tg md`. The
  literal pre-item-6 capture gate is kept as `mvp_nested_cap_g7e2_checksb` / `mvp_nested_cap_g7e2_okb`
  (`mvp_order_okb true`, `mvp_copy_g7e2_capb`) with `mvp_nested_cap_okb_of_g7e2 : old gate -> new gate`, so no
  block accepted before can be rejected. `mvp_env_okb`, `genv_checked`, the closed gate `mvp_nested_okb` and
  the final theorems are untouched. `ModelNestedStep.v`: the closed -> capture step uses
  `mvp_order_capb_of_closed`.
- Compiler: `mvp_compile` and everything under it is NOT edited (finding 1 of the analysis: the copy's index
  binders were already instantiated at the key), so the compiled target of every block is the same term as
  before, definitionally; no new `_unchanged` lemma is needed and `mvp_compile_g7e1_unchanged` /
  `mvp_compile_closed_unchanged` are untouched.
- Model layer (`ModelNested*`): no change besides the two gate lines above; it only uses
  `mvp_copy_indices` / `mvp_copy_cindices`, never the checks (verified by the build, not only by grep).

**Tests** (`ModelNestedEnvTests.v`; shapes `allv` = `All`-like `allv (A B : Type0) : list A -> Type0`, and
`cvec (m : nat) (B : Type0) : pvec nat (pbx m) -> Type0`; tuple `item6_verdicts` = copy check before / now,
order check before / now, capture gate before / now, closed gate, environment; `item6_keys` = the container
conjuncts per key with the old and new index conjunct side by side):
- accepted, NEW (rejected by the pre-item-6 gate, which is exactly the feature): `allv_var_accepted_cap`
  (`node (l : list nat) (v : allv nat Tree l)`), `allv_nil_accepted_cap` (`node (v : allv nat Tree nil)`),
  `cvec_closed_accepted_cap` (`node (x : pvec nat (pbx 0)) (v : cvec 0 Tree x)`; passes only in the
  declared-levels universe mode because the index type mentions `polybox@{Set}`);
- rejected: `cvec_cap_rejected` (`node (n : nat) (x : pvec nat (pbx n)) (v : cvec n Tree x)`: the capture `n`
  is in the index type), `allv_illtyped_rejected` (index argument of the wrong type: `mvp_order_capb` false),
  `item6_key_restriction`;
- `allv_container_env_ok`: the container environment itself is accepted.
- NO existing verdict flipped. `avec_param_index_rejected` did not flip, contrary to what the plan expected:
  it probes only the two body-level checks `mvp_copy_indices_okb` / `mvp_copy_indices_capb`, which are
  unchanged (its comment now says so). Rose, ptree, uopen, dep_bad, eqbox, nuvec, vbad stay rejected.
- Two shapes could not be isolated at gate level: the block inside an index type, and a non-variable open key
  argument, yield no key at all (`mvp_keys` empty) and are rejected by other checks; hence the key-level probe.

**Real typing block** (`item6/ProbeI6.v` = `g7e/ProbeE.v` plus three lines, 166 s; output `item6/pI6.out`):
the per-conjunct table above is unchanged line for line. New lines: index conjunct old / new(None) /
new(Some levels) = `ctx_inst` true / true / true, `primitive_typing_hyps` false / false / false;
`mvp_copy_g7e2_capb`, `mvp_copy_capb`, `mvp_order_okb true`, `mvp_order_capb`, `mvp_orig_lead_okb true`,
`mvp_orig_lead_capb` all false. As predicted, item 6 does not move the real block.

**Verification.** All setmodel targets build. `Print Assumptions checked_sprop_consistency`: the same 60
names as after G7e-2 (27 IZFU `Z.*` parameters, 33 primitive Int63/Float/String entries), compared name by
name (`item6/pa.out.names` against `g7e/pa_e4.out.names`).

### E2 (B14) DECIDED by the user (2026-11-10): recorded here, NOT implemented, not in this run's scope

Decision as transmitted by the coordinator: the `tUp`s are computed by a function that follows the direct
Template checker's own recursion (its soundness proof already builds the lifted annotated witness:
`infer_template_direct_sound` in `safechecker/theories/typing/TemplateDirectCheck.v`,
`check_template_direct_environment_sound` in `TemplateDirectEnvCheck.v`, sort test `template_sort_leq` with
`template_sort_leq_sound` in `safechecker/theories/template/TemplateConversionCumulSound.v`). Its output
replaces `annotate` + `mvp_reannot` as the gate's input, the gate gets a `tUp` case decided by
`template_sort_leq`, and the "same declaration" pin becomes `trans (elab raw) = raw`. A longer-term
alternative (stating the set-model theorem at Template level) is noted but not chosen. A separate read-only
design pass writes to the scratchpad directory `e2/` (`DESIGN.md`); it does not touch this worktree.
Nothing of E2 is in the code: no `tUp` elaborator, no `tUp` case in `mvp_infer_app`, no `leq_sort` checker.

### E1 design (2026-11-10): conversion certificates, option (a)

Decision (coordinator): E1 = option (a) of the G7e design pass. An untrusted normaliser produces reduction
traces; the gate checks traces by structural recursion on the trace and still accepts the ORIGINAL block, so
the final theorems keep speaking about the original declaration. No fuel in the gate or in the proofs.

#### Facts the design rests on (read in the code, 2026-11-10)

- The typing judgment has `type_Conv : t : A -> B : tSort s -> Σ ;;; Γ ⊢ A =s B : tSort s -> t : B`
  (`pcuic/theories/PCUICTyping.v`), where `=s` is the TYPED conversion `convSpec0`
  (`PCUICCumulativitySpec.v:882`), indexed by one type. Rules used below: `conv_Trans` (needs
  `is_closed_context Γ`), `conv_Sym`, `conv_Refl` (needs a typing), `conv_delta` (`tConst c u =s body@[u] :
  cst_type@[u]`, premise: the `type_Const` typing), `conv_beta`, `conv_iota_rel`, and the typed congruences
  `conv_Ind` / `conv_Construct` (arguments compared by `conv_ctx_inst` along the declaration's telescope),
  `conv_App`, `conv_Prod`, `conv_Lambda`. Every congruence carries typing premises for the annotations of the
  node, so a congruence step of a trace needs the types of the subterms: the trace checker has to call the
  inference function, it cannot be a purely syntactic rewriting check.
- Every place where the gate compares an inferred type with an expected one is a syntactic `==` in
  `NestedMvpInfer.v` / `NestedMvpILead.v`: `mvp_check_app` (`T' == T`), the two `inst` loops of
  `mvp_infer_app` (arguments of `tInd` and `tConstruct` against the telescope), the `tApp` case
  (`Tf == tProd ..`, `Ta == A`), and through `mvp_check_app` the telescope checks `mvp_inst_check_app` and
  `mvp_ctx_check_app`. The gate families built on them: field contexts (`mvp_fields_okb`), result indices
  (`mvp_res_inst_appb` in `mvp_indexed_capb`), original-side index instances (`mvp_orig_inst_ixb` in
  `mvp_order_capb`), copy-side lead and index contexts (`mvp_copy_lead_okb`, `mvp_copy_indices_keyb`), key
  arguments and captures (`mvp_args_capb`, `mvp_beta_key_okb`).

#### Two tiers

**Tier 1: checks up to conversion (this is all that small B3 needs).** A comparison site `T == B` becomes
`(T == B) || cv s T B` where `cv` is a checked-conversion oracle and `s` is the sort at which `B` has just been
inferred. Soundness of the site: `t : T` (as today), `B : tSort s` (already established at each site, or
inferred in the new branch), `T =s B : tSort s` from the oracle, hence `t : B` by `type_Conv`. The conversions
live ONLY in typing derivations. The compiler is not touched: the compiled target of every block is the same
term as before, definitionally, and no transfer lemma between blocks is needed. Invariance on blocks accepted
today is pointwise (`old -> old || new` at each site).

**Tier 2: compiling a normalised view (B3 + B6 proper).** When the compiler has to SEE a structure that only
exists after reduction (a key `fun .. => lift_typing0 ..` that becomes a chain `prod ∘ sigT ∘ prod ∘ Box` after
βδι), a certificate per field is not enough: the gate needs the normalised field types `md'` and has to compile
from them. Sketch, NOT validated against the code: the certificate is, per constructor field, a normalised type
and a trace; the gate checks each trace (`field type of md =s field type of md'` in the field's context), runs
today's checks and `mvp_compile` on `md'`, and accepts `md`. The proofs then need one of: (i) a transfer lemma
"two blocks whose constructor field types are pairwise convertible have the same reading" (an environment
conversion lemma for typing derivations: every `tConstruct`/`tCase` on the block is retyped with `type_Conv`;
large, generic, independent of nesting); or (ii) keep `md` as the source everywhere and use the traces only on
the target side, where the τ translation relates an original field `P x` to the copy applied to its captures
(the conversion is then used once, in the typing of the compiled constructor). (ii) looks smaller but was not
examined. Tier 2 is not started and must begin with its own design pass.

#### Trace format

    Inductive mvp_cstep := cs_delta_l | cs_delta_r.          (* implemented in the small instance *)
    Definition mvp_ctrace := list mvp_cstep.

`cs_delta_l` unfolds the head constant of the left term, `cs_delta_r` of the right term; the empty trace is
syntactic equality. Planned extensions, in the order the real block needs them (none implemented):
`cs_ind (trs : list mvp_ctrace)` (congruence under a saturated `tInd`, same inductive and instance; rule
`conv_Ind`, each argument compared at the telescope entry's type and sort: needed for `list aname` against
`list (binder_annot name)`), the same for `tConstruct`; `cs_prod`, `cs_app`, `cs_lambda` (typed congruences);
`cs_beta` (on an annotated redex `tApp na sA sB A B (tLambda ..) a`, rule `conv_beta`), `cs_iota` (rule
`conv_iota_rel`, constructor-headed scrutinee); a `tUp` congruence (`conv_Up`) once E2 is implemented. With
congruences the trace becomes a tree and the checker takes the inference function as a parameter.

#### What the gate checks (trace checker, trusted part)

`mvp_delta_head lk oki s t`: `t = tConst c u`, `lk c = Some (ConstantDecl cb)`, `cb.(cst_body) = Some b`,
`oki cb.(cst_universes) u`, and `cb.(cst_type)@[u] == tSort s`; result `b@[u]`. The sort test is what makes
the step usable in a conversion indexed by `tSort s` (a constant whose declared sort differs from the sort of
the comparison would need a lift, i.e. E2).
`mvp_conv_trb lk oki tr s T B`, by structural recursion on `tr`: `[]` is `T == B`; `cs_delta_l :: tr`
replaces `T` by its head unfolding and continues; `cs_delta_r :: tr` does so for `B`. No fuel: the trace is
the decreasing argument, and a wrong or too short trace is simply rejected.

Soundness lemma of the checker (`mvp_conv_trb_sound`): with `wf Σ`, `hlk : forall k, lk k = lookup_env Σ.1 k`,
`hoki` (as for `mvp_infer_app_sound`), `wf_local Σ Γ`, `wf_universes Σ T`, `wf_universes Σ B`:
`mvp_conv_trb lk oki tr s T B -> (T = B) + (Σ ;;; Γ ⊢ T =s B : tSort s)`. Each step is `conv_delta` (its
typing premise is `type_Const`), a right step goes through `conv_Sym`, steps compose by `conv_Trans`
(`is_closed_context` from `wf_local`). The sum avoids `conv_Refl`, hence no typing of `T` or `B` is needed.
`wf_universes` of an unfolded body: the constant is declared in a well-formed environment, its body is typed
there (`typing_wf_universes`), and `wf_universes_inst` instantiates it.

#### Where the traces come from, and the one point that needs a decision (E5)

The oracle is a parameter of the checks: `cv : Sort.t -> term -> term -> bool` with the soundness hypothesis
`hcv : cv s T B -> .. -> (T = B) + (Σ ;;; Γ ⊢ T =s B : tSort s)`. Two instances are provided:
- `mvp_cv_table lk oki tbl`: looks the pair `(T, B)` up in a table `tbl : list (term × term × mvp_ctrace)` and
  checks the trace found. This is the entry point for an EXTERNAL untrusted normaliser.
- `mvp_cv_delta decls lk oki`: computes a trace with `mvp_delta_gen decls T B` and checks it. The generator
  walks the declaration list `decls` (newest first) and unfolds the head constant at each declaration that
  defines it; it is structurally recursive on `decls`, so it needs no fuel, and NOTHING is proved about it (it
  is untrusted in the sense of option (a): only its output is checked).

The capture gate uses `mvp_cv_delta rest`. Reason, and deviation from the letter of the decision: the hard rule
says the hypothesis `mvp_env_okb Σ.1.(declarations)` of the final theorems keeps its shape, and the gate
receives nothing but the declarations; an externally produced table can only reach the gate through a new
argument. For δ alone this does not matter (the generator is structural). For β and ι it will: no structural
generator exists, so Tier 2 needs externally produced traces.
**E5 (open, for the coordinator; stop rule (c)).** How do external certificates reach the gate?
- (T1) a certificate-indexed gate `mvp_env_okb_tr tbl decls` with `mvp_env_okb decls` kept as the instance
  without certificate, and NEW final theorems `checked_*_tr : mvp_env_okb_tr tbl Σ.1.(declarations) -> ..`
  beside the three existing ones (which keep their statements and become corollaries). The proofs between the
  gate and the final theorems (`genv_checked`, `ModelNestedStep.v`, `NestedEnvConsistency.v`) are generalised
  over `tbl`.
- (T2) keep the gate's shape and restrict certificates to what a structural in-gate generator can produce
  (δ only). Not enough for B3 + B6 proper.
- (T3) store the certificates in the environment. Not recommended: the declarations would no longer be the
  quoted ones.
Recommendation: T1, decided before Tier 2 starts. Nothing in Tier 1 depends on the answer: every check takes
`cv` as a parameter, and switching the gate from `mvp_cv_delta rest` to `mvp_cv_table .. tbl` is local.

#### Soundness lemma needed by each layer (Tier 1)

- `NestedMvpConv.v` (new): the checker and `mvp_conv_trb_sound`, `mvp_cv_table_sound`, `mvp_cv_delta_sound`
  (both are the checker's lemma: nothing about the table or the generator).
- Telescope check: `mvp_inst_check_cv lk oki cv Γ ts Δ` is `mvp_inst_check_app` with the argument comparison
  `mvp_check_app Γ t ty || mvp_check_cv ..`; `mvp_inst_check_cv_sound` has the SAME conclusion as
  `mvp_inst_check_app_sound` (`ctx_inst (lift_typing Σ) Γ ts Δ`) with the extra hypotheses `wf Σ` and `hcv`;
  `mvp_inst_check_cv_of_app : mvp_inst_check_app -> mvp_inst_check_cv` for every `cv`.
- Gate family: the check is restated with `mvp_inst_check_cv`; the consumers of the old boolean only use the
  `ctx_inst` derivation given by the soundness lemma, so they change by one line. The derivation is then
  renamed and weakened into the target environment by typing-level lemmas (`rename_ctx_inst`,
  `mvp_lift_typing_swap`), which carry `type_Conv` nodes like any other.
- Later sites, same pattern: `mvp_orig_inst_ixb` (consumer `orig_index_inst`), `mvp_copy_lead_okb` (consumer
  `copy_index_inst`); then conversion INSIDE inference (arguments of `tInd` / `tConstruct` / `tApp`), which
  needs a new inference function `mvp_infer_cv` with its own soundness theorem and a lemma
  `mvp_infer_app Γ t = Some T -> mvp_infer_cv Γ t = Some T`, after which every family switches at once.
- Compiler, τ translation, model layer: nothing in Tier 1.

#### Invariance on blocks accepted today

Every changed check is pointwise `old || new` (`mvp_inst_check_cv_of_app`), the previous capture gate is kept
literally (`mvp_nested_cap_i6_okb`) with a lemma `previous gate -> new gate`, the closed gate is not edited,
and `mvp_compile` is not edited (compiled targets definitionally unchanged).

#### Smallest instance implemented first ("small B3", head δ)

Site: result indices. `mvp_res_inst_cvb` is `mvp_res_inst_appb` over `mvp_inst_check_cv` with
`cv := mvp_cv_delta rest`; `mvp_indexed_capb` uses it. Hand-built shape: an indexed nested block one of whose
fields has an abbreviation as its type and is used as a result index (`n : natalias` with
`natalias := nat`, conclusion `.. : T n`). Rejected shapes: an abbreviation of another type, an abbreviation
whose declared sort is not the sort of the comparison, a constant without body.

#### Relation with E2 (B14)

On hand-built shapes Tier 1 needs no `tUp`. On the real block it cannot be measured before E2: the
abbreviations of the quoted source (`context`, `aname`) are monomorphic constants whose declared sorts are
their own levels, while the comparison sites are at the sorts of `list ..`; after the E2 elaboration the
terms carry `tUp` nodes, and the trace format will need the `tUp` congruence listed above. This is NOT
needed for the instance of this run and is not implemented.

### E1 smallest instance DONE (2026-11-10): head-δ conversion certificates at result indices ("small B3", Tier 1)

The commit carrying this section implements the smallest instance of the design above. Capture mode only; the closed
gate, `mvp_compile`, `mvp_reannot` and the final theorems are not edited. Nothing for E2: no `tUp` elaborator, no
`tUp` case, no `leq_sort` checker.

**What is accepted now.** In the result-index check of the block's own constructors (the conjunct
`mvp_indexed_capb` of the capture gate), an index `t` whose inferred type `T` is not syntactically the expected
index type `B` is accepted when `T` and `B` become syntactically equal after unfolding head constants on either
side, each unfolded constant `c@{u}` having a body, an instance accepted by the oracle (`mvp_poly_inst`) and a
declared type that is LITERALLY `tSort s` at the instance, where `s` is the sort inferred for `B`. Example:
`natalias : Type0 := nat`, `T : nat -> Type0 := .. | node (n : natalias) (u : list U) : T n`.

**New restrictions (all on blocks rejected before; decidable).**
1. Head position only: no unfolding under an application, a product, an inductive's arguments or a binder
   (`list natalias` vs `list nat` is still rejected). Congruence steps are the planned `cs_ind` / `cs_app` / ..
   constructors of the trace format.
2. The constant's declared type must be literally `tSort s` with `s` the comparison sort; an abbreviation declared
   one universe up (`natalias1 : Type1 := nat` compared at `Type0`) is rejected. Lifting this is cumulativity,
   that is E2.
3. δ only: no β, no ι (Tier 2 / later steps of Tier 1).
4. Only this one comparison site is extended (the top-level comparison of each result index with its index type,
   `mvp_inst_check_cv`). The comparisons INSIDE `mvp_infer_app` (argument vs domain, function type vs product,
   arguments of `tInd` / `tConstruct`) and the other telescope checks (`mvp_orig_inst_ixb`, `mvp_copy_lead_okb`,
   field contexts) are unchanged.

**Deviation from the letter of the E1 decision, to be confirmed (E5).** The decision says the normaliser lives
OUTSIDE the gate. The hard rule keeps `mvp_env_okb Σ.1.(declarations)`, whose only input is the declaration
list, so an externally produced table cannot reach the gate without a new argument (decision E5 in the design
section, still open). For this instance the trace is therefore produced by `mvp_delta_gen`, called by the gate:
it is untrusted (no lemma about it is used; soundness is that of the checker `mvp_conv_trb` on whatever trace it
returns), structurally recursive on the declaration list, and has no fuel. The table-driven oracle
`mvp_cv_table` (the entry point for external traces) is defined and proved sound with the same interface
(`mvp_cv_sound`), but no gate uses it. If the coordinator wants no generator in the gate at all, the switch is
one argument of `mvp_res_inst_cvb` once E5 is decided.

**Per layer.**
- New file `theories/NestedMvpConv.v` (in `_RocqProject.in` and `_RocqProject`). Syntax: `mvp_cstep`
  (`cs_delta_l | cs_delta_r`), `mvp_ctrace := list mvp_cstep`. Generator (untrusted): `mvp_head_unfolds decls t`
  (walks the declarations newest first, unfolds the head constant at the declaration defining it),
  `mvp_delta_gen decls T B`. Checker: `mvp_delta_head lk oki s t`, `mvp_conv_trb lk oki tr s T B` (structural on
  the trace; `[]` is `T == B`). Oracles: `mvp_cv_table lk oki tbl`, `mvp_cv_delta lk oki decls`, `mvp_cv_none`.
  Telescope check: `mvp_check_cv`, `mvp_inst_check_cv lk oki cv Γ ts Δ` (per entry
  `mvp_check_app .. || mvp_check_cv ..`, the pointwise `old || new`), `mvp_inst_check_cv_of_app` (old -> new),
  `mvp_inst_check_cv_none` (with `mvp_cv_none` it IS the old check), `mvp_inst_check_cv_length`.
  Soundness (Section Sound, `wf Σ`, `hlk`, `hoki`): `mvp_delta_head_sound` (`conv_delta`, plus `wf_universes`
  of the unfolded body by `on_declared_constant`, `typing_wf_universes`, `wf_universes_inst`),
  `mvp_conv_trb_sound : .. -> (T = B) + (Σ ;;; Γ ⊢ T =s B : tSort s)` (`conv_Trans`, `conv_Sym`; the sum avoids
  `conv_Refl`), `mvp_cv_sound cv` (what a check asks of an oracle), `mvp_cv_none_sound`, `mvp_cv_table_sound`,
  `mvp_cv_delta_sound`, `mvp_inst_check_cv_sound` (same conclusion as `mvp_inst_check_app_sound`; the converted
  entries go through `type_Conv`).
- `NestedMvpTarget.v`: `mvp_res_inst_cvb` (= `mvp_res_inst_appb` over `mvp_inst_check_cv` with
  `mvp_cv_delta (mvp_ext_lookup Σ kn md) mvp_poly_inst Σ`), `mvp_res_inst_cvb_of_app`; the literal previous check
  is kept as `mvp_indexed_i6_capb`; `mvp_indexed_capb` now uses `mvp_res_inst_cvb`; `mvp_indexed_capb_of_i6`
  (old -> new), `mvp_indexed_i6_capb_of_okb`, `mvp_indexed_capb_of_okb` (closed -> capture, unchanged statement);
  the third component of `mvp_indexed_capb_spec` speaks of `mvp_res_inst_cvb`.
- `NestedMvpCtorTyping.v`: `orig_res_inst` takes the cv check and uses `mvp_inst_check_cv_sound` with
  `mvp_cv_delta_sound` at `Σs` (`mvp_wf_source`); its two consumers (`mvp_original_ncc_typed`,
  `mvp_original_ncc_indices`) read `mvp_res_inst_cvb`. Nothing else changed: the conversion is consumed where the
  `ctx_inst` of the result indices is built in the source environment, before the transport to the target.
- `ModelNestedEnv.v`: the gate text is unchanged (`mvp_indexed_capb` is the changed definition). The literal gate
  before E1 is kept as `mvp_nested_cap_i6_checksb` / `mvp_nested_cap_i6_okb` with `mvp_nested_cap_okb_of_i6`
  (previous gate -> present gate) and `mvp_nested_cap_i6_okb_of_g7e2`; the pre-item-6 literal gate
  `mvp_nested_cap_g7e2_*` now names `mvp_indexed_i6_capb` (its literal check of that time).
- Model layer, `NestedMvpBodyCheck.v`, `ModelNestedStep.v`, `NestedEnvConsistency.v`: not edited.

**Invariance.** Per comparison the new check is `old || new`; `mvp_indexed_capb_of_i6` and
`mvp_nested_cap_okb_of_i6` give "accepted before implies accepted now" at the conjunct and at the gate. The
compiler was not edited, so the compiled target of every block is the same term as before (no reference-compile
lemma is needed). The source-side typing derivation of a newly accepted block contains `type_Conv` steps; the
compiled target does not see them.

**Tests (`ModelNestedEnvTests.v`).** Shapes `cva_*` (constants `cva_natalias`, `cva_natalias2`, `cva_listalias`,
`cva_natax`, `cva_natalias1`; `cva_block s A`, `cva_ctrl_block s A`, `cva_right_block`). `e1_verdicts` =
(result-index check before E1, now, capture gate before E1, now, closed gate, environment gate).
- Accepted now, rejected before, i.e. the feature: `cva_alias_accepted_cap`, `cva_alias2_accepted_cap` (two
  unfoldings), `cva_right_accepted_cap` (abbreviation on the expected side):
  `(false, true, false, true, false, true)`.
- Unchanged: `cva_plain_unchanged` (all true). No pre-existing test verdict changed (all earlier Examples compile
  with their expected values).
- Rejected, pinning the restrictions: `cva_other_rejected` (abbreviation of another type), `cva_nobody_rejected`
  (constant without body), `cva_sort_rejected` (declared sort `Type1`, comparison at `Type0`): all false, while
  the control shape (same field, not used as an index) is accepted, so the rejection is the result-index
  comparison alone.
- Checker alone: `cva_traces_ok`, `cva_traces_refused` (empty trace, step on the wrong side, a step too many,
  wrong sort, no body, wrong target), `cva_delta_gen`, `cva_table` (a wrong trace in the table is refused).

**Real typing block: nothing moves, and why (measured).** Probe `e1/ProbeE1.v` (output `e1/pE1.out` in the
scratchpad): `mvp_indexed_okb` / `mvp_indexed_i6_capb` / `mvp_indexed_capb` = false / false / false; per
constructor with a genuine occurrence, old / new result-index check: `type_Ind` false / false, `type_Construct`
true / true, `type_Proj` false / false, `type_Prim` false / false. The diagnostic `e1/ProbeE1b.v`
(`e1/pE1b.out`) walks the four result indices (`Σ : global_env_ext`, `Γ : context`, `t : term`, `T : term`) of
these four constructors: lowering succeeds everywhere; indices 1 to 3 already pass the SYNTACTIC comparison (the
inferred types are literally `global_env_ext`, `context`, `term`); the failures are all at index 4 of `type_Ind`,
`type_Proj`, `type_Prim`, where `mvp_infer_app` returns `None` on the index TERM itself. So at this site the real
block has no pending top-level abbreviation mismatch. The failure itself was located (`e1/ProbeE1c.v`,
`e1/pE1c.out`: path to the first failing subterm): in all three constructors it is an application whose function
type equals the declared product while the ARGUMENT's inferred type is a `tSort` different from the declared
DOMAIN, itself a `tSort` (a type passed where a larger universe is expected). That is B14, implicit
cumulativity, hence E2 and out of this stage's scope. Paths: `type_Ind`: `tConstruct term` argument, three
applications down the function side; `type_Proj`: inside a `tConstruct list` argument; `type_Prim`: inside the
declared domain of an application. The other per-conjunct
lines of the table are untouched by this stage (their checks were not edited). Small B3 in the sense of the G7e
design pass (`aname` vs `binder_annot name` inside key telescopes and field contexts) lives at the comparison
sites INSIDE `mvp_infer_app` and at the copy-side telescopes, which this instance does not reach.

**Verification.** All setmodel targets build. `Print Assumptions checked_sprop_consistency`: the same 60 names
as after item 6 (27 IZFU `Z.*` parameters, the others primitive Int63/Float/String). Full chain rerun on this stage's tree (all code of this commit): the eight directories status 0, `test-universe-state.py` and `test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails only at its known stale last check ("expected 15 PCUIC typing constructors, found 18") after 52 PASS lines.
No `Admitted`, `admit`, `Axiom`, `Parameter` or fuel added.

## E1 step 1 DONE: conversion at the comparison sites inside the inference (2026-11-10)

**What.** `NestedMvpConv.v` gains `mvp_infer_cv lk oki cv Γ t`, a copy of `mvp_infer_app` in which every
comparison of an inferred type with an expected one is `mvp_cmp_cv cv Γ s T B := (T == B) || cv Γ s T B`:
at the argument of an application (sort `sA`, the binder annotation of the node), at the type of the function
of an application (sort `Sort.sort_of_product sA sB`, the sort of the annotated product by `type_Prod`), and at
each argument of a `tInd` / `tConstruct` node (sort `decl_sort` of the telescope entry; shared loop
`mvp_inst_loop`). `mvp_check_cvi` / `mvp_inst_check_cvi` are the corresponding check and telescope check
(they also read the entry's type by `mvp_infer_cv`). Lemmas: `mvp_infer_cv_of_app` (old success, same answer),
`mvp_inst_check_cvi_of_cv` (the smallest instance's check implies the new one), `mvp_infer_cv_mono` /
`mvp_inst_check_cvi_mono` (monotone in the oracle), `mvp_infer_cv_sound`, `mvp_inst_check_cvi_sound`
(conversions consumed by `type_Conv`; Tier 1, compiler untouched).

**Soundness of the telescope loop.** A conversion at an entry needs the entry's type sorted at `decl_sort`.
It comes from the well-formedness of the whole telescope over `Γ` (`conv_boundary_ind_telescope`,
`conv_boundary_cstr_telescope`), preserved by substituting each typed argument (`substitution_wf_local`,
`subst_telescope_subst_context`): lemma `mvp_inst_loop_sound`. This uses `wf Σ` (available at every use:
`mvp_wf_source`).

**Deviation from the letter of the design: the oracle takes the context.** Oracles are now
`cv : context -> Sort.t -> term -> term -> bool` (`mvp_cv_table tbl Γ s T B`, `mvp_cv_delta decls Γ s T B`,
`mvp_cv_none`), and `mvp_cv_sound cv` states soundness in that `Γ`. Head-δ ignores `Γ`; the congruence steps of
step 2 need it (their unchanged components must be typed in `Γ` for `conv_Refl`).

**Gate.** `mvp_gate_cv Σ kn md` (end of `NestedMvpConv.v`) is THE oracle of the capture gate (E5 unchanged: an
untrusted structural generator, only the trace checker trusted; every check is stated over an arbitrary `cv`,
so swapping in `mvp_cv_table` is a one-argument change, test `cvi_table`). `NestedMvpTarget.v`:
`mvp_res_inst_cvib cv` (result indices by `mvp_inst_check_cvi`), `mvp_indexed_cvb cv` (monotone in `cv`),
`mvp_indexed_capb := mvp_indexed_cvb (mvp_gate_cv Σ kn md)`; the previous check is kept literally as
`mvp_indexed_e1a_capb` with `mvp_indexed_capb_of_e1a` (and `mvp_indexed_capb_of_i6` through it).
`ModelNestedEnv.v`: previous gate `mvp_nested_cap_e1a_checksb` / `mvp_nested_cap_e1a_okb`, lemmas
`mvp_nested_cap_okb_of_e1a`, `mvp_nested_cap_e1a_okb_of_i6`. Consumer `orig_res_inst`
(`NestedMvpCtorTyping.v`) now uses `mvp_inst_check_cvi_sound`. Closed gate, `mvp_compile`, final theorems:
untouched.

**Restrictions (decidable, pinned).** The oracle limits of the smallest instance are unchanged (head δ only,
the constant's declared type literally the comparison sort, no β/ι). Tests (`ModelNestedEnvTests.v`, fixtures
`cvi_env`, `cvi_succ_block`, `cvi_fn_block`, `cvi_farrow_block`; `e1b_verdicts` = result-index check before/now,
capture gate before/now, closed gate, environment gate): accepted `cvi_succ_accepted_cap` (`T (S n)`,
`n : natalias` or `natalias2`), `cvi_fn_accepted_cap` (`T (idx_fn n)`), `cvi_farrow_accepted_cap`
(`T (cvi_f n)`, `cvi_f : cvi_arrow := nat -> nat`), unchanged `cvi_plain_unchanged`; rejected
`cvi_succ_rejected`, `cvi_fn_rejected` (abbreviation of another type, constant without body, abbreviation at
another sort), `cvi_farrow_rejected` (function of type `list nat`'s abbreviation); `cvi_table` (table oracle:
right trace, wrong trace, no entry, syntactic case).

**Measure (real typing block, probe `e1w/ProbeE1d.v`).** Result-index check per constructor
(no occurrence / `appb` / `cvb` / `cvib`): `type_Prod`, `type_Lambda`, `type_LetIn`, `type_App` move from false
to true under `cvib`, but they have no genuine occurrence, so the gate did not consult the check for them;
`type_Rel`, `type_Const`, `type_Case`, `type_Fix`, `type_CoFix` (no occurrence) and `type_Ind`, `type_Proj`,
`type_Prim` (occurrence) stay false. The line `mvp_indexed_capb` stays false. First failing subterm of
`type_Ind` / `type_Proj` / `type_Prim` under `mvp_infer_cv` with the gate oracle: an application whose function
type IS the declared product and whose argument type differs from the declared domain, both `tSort`: B14
(missing `tUp`), as before.

## E1 step 2 DONE: congruence steps `cs_ind` / `cs_app` (2026-11-10)

**Trace format** (`NestedMvpConv.v`). `mvp_cstep := cs_delta_l | cs_delta_r | cs_ind (trs : list mvp_ctrace) |
cs_app (trA trB trf tra : mvp_ctrace)`, `mvp_ctrace := list mvp_cstep` (a nested inductive; induction principle
`mvp_ctrace_rect'`). A congruence step ENDS the trace (nothing may follow it) and carries one sub-trace per
compared component. `cs_app` has four sub-traces (domain, codomain, function, argument), a superset of the
`cs_app trf tra` of the design: the rule `conv_App` lets the two type annotations differ, and `tApp` nodes whose
annotations mention an abbreviation are the common case.

**Checker.** `mvp_conv_trb Γ tr Ty T B` now takes the context and a TERM `Ty` as the type of the comparison (the
oracles call it at `tSort s`; sub-traces are checked at the telescope entry / domain / product). It is recursive
on the step (`mvp_conv_stepb`, the trace walk is `mvp_conv_trb_gen`).
- δ step: as before, the constant's declared type must be literally `Ty`.
- `cs_ind trs`: both sides `tInd` of the same inductive with syntactically equal instance; the node's type
  `tSort ind_sort@[u]` is literally `Ty`; along the telescope (entries substituted by the LEFT arguments), an
  argument equal on both sides is typed by `mvp_check_app`, the others are compared by their sub-trace at the
  entry's type (`mvp_conv_args`).
- `cs_app trA trB trf tra`: both sides `tApp` with equal binder and sorts; relevance test; `A : tSort sA` by
  `mvp_check_app`; `A` / `Bc` / `f` / `a` each equal (and typed by `mvp_check_app`) or compared by its sub-trace
  at `tSort sA` / `tSort sB` (under the binder) / `tProd na sA sB A Bc` / `A`; `Bc{0 := a}` is literally `Ty`.
Soundness `mvp_conv_trb_sound` (`(T = B) + convSpec0 typing Σ Γ T B Ty`) by `conv_Ind`, `conv_App`, `conv_Refl`
for the unchanged components, `conv_Trans` / `conv_Sym` as before. Restrictions, decidable: no step for
`tConstruct` / `tProd` / `tLambda` nodes, no β/ι; unchanged components are typed syntactically (by
`mvp_check_app`, not up to conversion); a δ step at an argument needs the constant's declared type to be
literally the type of the telescope entry (otherwise the mismatch is a universe one: B14).

**Generator (untrusted).** `mvp_cong_gen all dT T B` unfolds the head of the left side along the declaration
list, then the head of the right side (`mvp_gen_right`), then compares two `tInd` or two `tApp` nodes component
by component; it stops as soon as the two sides are equal. Lexicographic structural recursion (declaration list,
then term), no fuel, nothing proved about it. `mvp_cv_cong := mvp_cv_delta || (check of the generated trace)`
(`mvp_cv_cong_of_delta`, `mvp_cv_cong_sound`), and `mvp_gate_cv := mvp_cv_cong ..`. E5 unchanged: the gate
still takes no certificate; `mvp_cv_table` works with the new steps (test `cvc_table`).

**Gate.** Only the definition of `mvp_gate_cv` changed. Previous check `mvp_indexed_e1b_capb` (the head-δ
oracle; `mvp_indexed_capb_of_e1b`, `mvp_indexed_e1b_capb_of_e1a`), previous gate `mvp_nested_cap_e1b_checksb` /
`mvp_nested_cap_e1b_okb` (`mvp_nested_cap_okb_of_e1b`, `mvp_nested_cap_e1b_okb_of_e1a`). Closed gate,
`mvp_compile`, final theorems: untouched.

**Tests** (`ModelNestedEnvTests.v`; fixtures `cvc_env`, `cvc_ix_block I A` =
`T : I -> Type0 := node (x : A) (u : list U) : T x`; `e1c_verdicts` = result-index check with the head-δ oracle /
now, capture gate with the head-δ oracle / now, closed gate, environment gate). Accepted
(`(false, true, false, true, false, true)`): `cvc_ind_accepted_cap` (`list cva_natalias` and
`list cva_natalias2` against `list nat`, the shape of `list aname` against `list (binder_annot name)`; two nodes
deep; the abbreviation on the expected side; `cva_listalias := list nat` against `list cva_natalias` and
`cvc_listalias2 := list cva_natalias` against `list nat`, the shape of `context` against `list context_decl`),
`cvc_app_accepted_cap` (`cvc_P cva_natalias` against `cvc_P nat`, both sides abbreviated, an application under
`list`). Unchanged: `cvc_plain_unchanged`. Rejected: `cvc_rejected` (under `list`: a constant without body, an
abbreviation of another type, an abbreviation at another sort; two different nodes; under an application:
another function, a constant without body). Checker and generator alone: `cvc_cong_gen`, `cvc_traces_ok`,
`cvc_traces_refused` (a step after a congruence step, an empty or missing sub-trace, wrong type of the
comparison, no body, declared type not the entry's type, different nodes, different functions, different
annotations).

**Measure (real typing block, probe `e1w/ProbeE1d.v` rerun).** No line moves with respect to step 1: the
per-constructor result-index table and `mvp_indexed_capb` (false) are the same, and the first failing subterm of
`type_Ind` / `type_Proj` / `type_Prim` is still an application whose argument is inferred at a `tSort` different
from the declared domain `tSort` (B14, missing `tUp`); the congruence steps are not reached there.

## E1 step 3 DONE: the copy-side and occurrence telescopes up to conversion (2026-11-10)

**What.** The three remaining families of telescope checks of capture mode are stated over the conversion-aware
inference `mvp_infer_cv` / `mvp_inst_check_cvi` of step 1, each over an arbitrary oracle and monotone in it.
Closed gate and every definition of `NestedMvpILead.v` literally unchanged (the new checks live in the new file
`NestedMvpCvLead.v`, after `NestedMvpConv.v`, and in `NestedMvpTarget.v`).

- *Context check* `mvp_ctx_check_cv lk oki cv Γ Δ` (`NestedMvpCvLead.v`): `mvp_ctx_check_app` with the type of
  each entry inferred by `mvp_infer_cv`. Lemmas `mvp_ctx_check_cv_of_app` (old success implies new success),
  `mvp_ctx_check_cv_mono`, `mvp_ctx_check_cv_assumptions`, `mvp_ctx_check_cv_sound` (`wf_local Σ (Γ ,,, Δ)`,
  from `mvp_infer_cv_sound`).
- *Copy lead* (index arguments inside a container, consumer `copy_index_inst`). `NestedMvpCvLead.v` restates
  the lead family over an abstract instance check `ic : context -> list term -> context -> bool`:
  `mvp_lead_instb_g`, `mvp_lead_fieldb_g`, `mvp_lead_fieldsb_g`, `mvp_copy_lead_ctorb_g`, `mvp_copy_lead_gb`,
  `mvp_lead_ctorb_at_g`, with the specification lemmas of the old family (`_spec`, `_rec`, `_pi`, `_free`,
  `_nil`) and monotonicity in `ic` (`*_g_mono`). At `ic := mvp_lead_ic true Σ` the generic family is the old one
  DEFINITIONALLY (`mvp_copy_lead_gb_app` etc., by `reflexivity`). The gate uses
  `mvp_copy_lead_cvb cv Σ C cmd := mvp_copy_lead_gb (mvp_lead_cvic cv Σ) C cmd` with
  `mvp_lead_cvic cv Σ := mvp_inst_check_cvi (lookup_global Σ) mvp_poly_inst cv`; old → new is
  `mvp_copy_lead_cvb_of_app` (through `mvp_inst_check_cvi_of_cv` / `mvp_inst_check_cv_of_app`).
- *Container index context* (consumer `copy_ix_facts`): `mvp_copy_ix_cvb cv ue Σ k bc := mvp_copy_ixb ue Σ k bc
  || mvp_ctx_check_cv .. cv [] bc.(ind_indices) || (mvp_ctx_check_cv .. cv [] (mvp_key_indices k bc) &&
  forallb (mvp_ufreeb ue ∘ decl_type) (mvp_key_indices k bc))`, literally `old || new generic || new at the key`;
  `mvp_copy_indices_cvb`, `mvp_copy_indices_cvb_of_keyb`, `_mono`, `_spec`. `mvp_occ_index_tele` is unchanged: its
  `if` still tests the OLD generic check `mvp_ctx_check_app`, so the telescope chosen for a previously accepted
  block is the same; when only the new generic check holds, the index context is closed (it is well-formed in
  the empty context), hence the generic and the key telescopes coincide (`copy_ix_facts`, helper `hbr1`).
- *Occurrence index* (index arguments of an occurrence of an indexed container in the block, consumer
  `orig_index_inst` / `orig_occ_typed`): `mvp_orig_inst_cvb cv Σ kn md Γ q k t` (as `mvp_orig_inst_ixb`, over
  `mvp_inst_check_cvi (mvp_ext_lookup Σ kn md) mvp_poly_inst cv`), `mvp_orig_leads_cvb`, `mvp_orig_lead_cvb`,
  `mvp_order_cvb cv`, with `_of_ixb` / `_of_capb` (old → new) and `_mono` lemmas, and the specification lemmas
  `mvp_orig_leads_cvb_spec`, `mvp_orig_lead_cvb_spec`.

**Oracles.** Source side (occurrence index, result index): `mvp_gate_cv Σ kn md` as before. Copy side (copy
lead, container index context): `mvp_copy_cv Σ := mvp_cv_cong (lookup_global Σ) mvp_poly_inst Σ`, the same
generator and trace checker over the lookup of the earlier declarations alone (the copy-side checks never see
the block). Both call the untrusted structural generator inside the gate; E5 is untouched (no certificate
argument, no `checked_*_tr`), and the table-driven oracle `mvp_cv_table` can be put in the place of either
(tests `cvl_table`).

**Gate.** `mvp_order_capb Σ kn target md := mvp_order_cvb (mvp_gate_cv Σ kn md) ..`; conjuncts 5 and 6 of
`mvp_container_capb_at` are `mvp_copy_lead_cvb (mvp_copy_cv Σ) Σ k.1.1 cmd` and
`mvp_copy_indices_cvb (mvp_copy_cv Σ) ue Σ k cmd`. Previous checks kept by name, literally: `mvp_order_e1c_capb`,
`mvp_container_e1c_capb_at`, `mvp_container_e1c_capb`, `mvp_copy_e1c_capb`, with `mvp_order_capb_of_e1c`,
`mvp_container_capb_at_of_e1c`, `mvp_container_e1c_capb_capb`, `mvp_copy_e1c_capb_capb`. Previous gate
`mvp_nested_cap_e1c_checksb` / `mvp_nested_cap_e1c_okb` (`ModelNestedEnv.v`) with `mvp_nested_cap_okb_of_e1c`
and `mvp_nested_cap_e1c_okb_of_e1b`; the reference gates `mvp_nested_cap_i6_okb`, `_e1a_okb`, `_e1b_okb` are
stated with the literal previous order and copy checks, so they remain the gates of their time, and
`mvp_nested_cap_okb_of_i6` / `_of_e1a` / `_of_e1b` / `_of_g7e2` still hold. The compiled target is unchanged
(`mvp_compile` does not depend on the gate). One observable difference in the proof route only: `mvp_key_ue`
(the universe mode in which a key is read, `None` when `mvp_container_capb_at None` holds) is computed with the
new, larger check, so a key formerly read in mode `Some` may now be read in mode `None`; both modes are sound
and the verdict and the target do not depend on it.

**Soundness.** `NestedMvpCtorTyping.v`: `copy_ix_facts` takes `mvp_copy_ix_cvb (mvp_copy_cv D) ue D k bc` and
proves the same five facts (four cases: old generic, old key, new generic at `Σu`, new key at `Σ`, by
`mvp_ctx_check_cv_sound`); `copy_index_inst` uses `mvp_inst_check_cvi_sound` at `Σu` (wf `wfΣ0`) and
`orig_index_inst` at `Σs` (`mvp_wf_source`), both with `mvp_cv_cong_sound`; the consumers only use the
`ctx_inst` / `wf_local` derivations, as the design said. Final theorems unchanged.

**Restrictions (each decidable, pinned).** The restrictions of steps 1-2 apply at the new sites: an entry is
accepted when its inferred type is syntactically the expected one or the oracle's trace is accepted (head δ of
constants with a body whose declared type is the comparison type, congruence under `tInd` / `tApp`); no β/ι, no
cumulativity. Not covered by step 3 (still syntactic comparison, as before): `mvp_fields_okb`, `mvp_args_capb`,
`mvp_beta_key_okb`, `mvp_late_okb` (late fields), `mvp_blead_okb`, and the closed gate.

**Tests (`ModelNestedEnvTests.v`).** Fixtures `cvl_env`, `cvl_occ_block`, `cvl_lvec_block`, `cvl_lead_tree`,
`cvl_ivec_block`, `cvl_ix_tree`; `e1d_verdicts` = (order check before step 3 / now, copy check before / now,
capture gate before / now, closed gate, environment), `e1d_keys` = per key (copy lead before / now, container
index context before / now). Accepted: `cvl_occ_accepted_cap` (`node (n : natalias) (v : vec Tree n)`, also
`natalias2`; by the order check alone), `cvl_lead_accepted_cap` (container
`lcons (n : natalias) (a : A) (v : cvl_lvec A n) : cvl_lvec A (S n)`; by the copy lead alone),
`cvl_ix_accepted_cap` (container `cvl_ivec (A) : forall m : natalias, vec nat m -> Type0`; copy lead, index
context and occurrence index together). Unchanged: `cvl_occ_plain_unchanged`, `cvl_lead_plain_unchanged`,
`cvl_ix_plain_unchanged` (all true, closed gate included). Rejected: `cvl_occ_rejected` (constant without body,
abbreviation at another sort, abbreviation of another type), `cvl_lead_rejected`, `cvl_ix_rejected` (constant
without body, abbreviation of another type). Oracle as an argument: `cvl_table`.

**Measure (real typing block, probes `e1w/ProbeE1e.v` (table), `e1w/ProbeE1f.v` (first failing subterm),
`e1w/ProbeE1d.v` (result index) in the scratchpad).** No line moves with step 3.
- Gate conjuncts shape / block / params / fields / copies_valid / order (before, now) / copy_sorts / copy
  (before, now) / deps / indexed = false, true, true, false, false, (false, false), true, (false, false), false,
  false. Order parts: `mvp_late_okb true` false, `mvp_containers_orderb` true, occurrence leads (before, now)
  (false, false).
- Occurrence index, per constructor (before, now): `type_Ind`, `type_Construct`, `type_Proj`, `type_Prim`
  (false, false), the 14 others (true, true). First failing subterm: for the three `ctx_inst` occurrences
  (`type_Ind` field 10, `type_Construct` field 12, `type_Proj` field 15) an index argument containing
  `list context_decl`-style nodes: the `tInd` telescope loop infers the argument `context_decl` at a `tSort`
  different from the `tSort` expected by the parameter of `list`: **B14** (a `Set`-level type passed at a
  universe-polymorphic `Type` parameter needs `tUp`). For `type_Prim` (occurrence of `primitive_typing_hyps`,
  field 9) the TYPE of an index entry of the container is an application whose argument is inferred at a
  `tSort` different from the declared domain `tSort` (function type equal to the declared product, domain and
  codomain annotations right): **B14**.
- Copy lead, per key (before, now): `ctx_inst` (false, false), `primitive_typing_hyps` (false, false). First
  failing subterm: `ctx_inst_nil` / `ctx_inst_ass` / `ctx_inst_def`: result index `@nil context_decl`-style
  constructor node, telescope loop, argument at a `tSort` different from the expected `tSort`: **B14** (the
  later failures listed by the probe for `ctx_inst_ass` / `ctx_inst_def` are applications whose codomain
  annotation is not inferable, below the first one; not classified further). `prim_int_hyps`,
  `prim_float_hyps`, `prim_string_hyps`, `prim_array_hyps`: type of an index entry, application with argument
  type ≠ domain, both `tSort`: **B14**.
- Container index context, per key (old at `None`, now at `None`, old at `Some`, now at `Some`): `ctx_inst`
  (true, true, true, true); `primitive_typing_hyps` (false, false, false, false), first failing subterm in the
  type of an index: application, argument type ≠ domain, both `tSort`: **B14**.
- Result index (`mvp_indexed_capb`, probe `ProbeE1d.v`): unchanged from step 2 (false; `type_Ind`, `type_Proj`,
  `type_Prim`: B14).
- No first failure on the real block is a missing conversion step: every first failure of the telescope checks
  is B14. The conversion steps (δ, `cs_ind`, `cs_app`) are not yet exercised by the real block because B14
  comes first on every failing path; what is behind B14 cannot be measured before E2.

**Verification.** All setmodel targets build (`make` in `setmodel/`, exit 0). Full chain `fullchain_g7.sh` (utils, common, pcuic, template, export, safechecker, setmodel, pipeline) run on this tree: every `make` status 0; `tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass; `tools/test-nested-positivity.py` fails only at its known stale last check ("expected 15 PCUIC typing constructors, found 18"), after all its typing-constructor checks passed. `Print Assumptions checked_sprop_consistency` (through the functor at an abstract `Z : IZFU`): 60 names, the 27 `Z.*` parameters and the primitive Int63/Float/String axioms, the same list as before E1. `NestedEnvConsistency.v`, `NestedMvpILead.v` and `NestedMvpInfer.v` are byte-identical to `48a8415a8` (final theorems and closed-gate definitions untouched). No `Admitted`/`Axiom`/`Parameter`/fuel added. Not machine-checked: that the compiled target of every previously accepted block is the same term; the argument is that `NestedMvpCompile.v` (where `mvp_compile` lives) is byte-identical to `48a8415a8` and does not mention the gate, and that the pinned verdict tuples of all earlier tests are unchanged.

## E2 stage 0: the `tUp` design in the repository, cost of deciding lifts (2026-11-10)

**Design document.** `setmodel/design/E2_TUP_DESIGN.md` (the design pass of 2026-11-10, with a header giving
the status, the user ruling on class (c) and the coordinator decisions D1-D6). Read it before any E2 work; the
stage sections below only record what was done and where it deviates.

**User ruling and decisions in force.**
- Lifts are explicit (`tUp s s' A`, `type_Up` / `type_Raise` / `type_Lower`); they are computed by an untrusted
  elaborator placed where the Template checker compares sorts, and the gate gets a `tUp` case.
- D1. Class (c) of the design (container universe instances such as `list@{s} X` against `list@{List.400}
  (tUp ..)`, 21 sites of the typing block) needs cumulativity for inductive types. It belongs to the separate
  cumulative-inductives work, which is not ready: NOTHING of it is implemented or imitated here (no instance
  conversion, nothing from `origin/cumulative-typing` / `origin/restore-universe-cumulativity`). DEPENDENCY:
  when cumulative inductives land upstream, the gate (trace checker, `cs_ind`) and the model need a case for
  the new conversion rule; until then the typing block cannot be accepted whole.
- D2 + E5. The inference takes the lift oracle as a parameter; the existing gate `mvp_env_okb` and the existing
  final theorems stay; an extended gate with the extra inputs (lift oracle, external trace table) is added
  beside them, implied by the old gate.
- D3. The pin of the elaborator against the checker is a test-level boolean, at the elaborator stage.
- D4. K1 (the compiler's β-step strips the outer lift of a key body), with an invariance lemma first.
- D5. `wf_ext` of the elaborated environment stays a hypothesis of the theorems. It is NOT met today: the
  constant bodies of the quoted typing environment carry placeholder annotations.
- D6. The elaborator never emits `tUp b b`.

**Measurements** (probes `ProbeU2.v`, `ProbeU3.v`, `ProbeU4.v` in the scratch directory `e2w/`; `Time Eval vm_compute` of
booleans, never binding the environment; `typing_environment` has 191 levels and 4,548 constraints, design
section 3).
- `prepare_universe_state LevelSet.empty ϕ` on the constraints of the typing environment: 46.3 s to 46.5 s
  (a model exists). Maximum resident memory of the probe: 1.1 GB.
- `leq0_universe_check ϕ` with the state prepared once: 2 queries 57.9 s in total, 20 queries 200.1 s in
  total, 80 queries 1203.8 s in total. So 6 to 15 s PER QUERY after the preparation (the cost depends on the pair). The pairs were taken from the constraints
  themselves (both directions), e.g. `Corelib.Init.Datatypes.190 <= Corelib.Init.Logic.19` true, converse false.
- Consequence for the gate: a query per lift site is not affordable (144 lifts in the block, each met by
  several checks). The decidable instance of stage 1 therefore queries the checker once per CANDIDATE pair
  (`mvp_orc_memo`; 33 distinct pairs in the block, 46 s of preparation plus 33 queries of 6 to 15 s each, a few minutes) and then only looks pairs up.
- `template_sort_leq` was not timed (it is the checker of `safechecker/`, over the Template universe
  structures; not needed for the decision above).
- Class (c): the constraints do NOT equate the two sides of a class (c) pair. Tested on the pair of the design
  (`option` / `list` instance `s = max(Set, BasicAst.191, BasicAst.532, BasicAst.533)` against
  `Stdlib.Lists.List.400`): `s <= List.400` is true and `List.400 <= s` is false (107 s for the two queries,
  preparation included). So the lift is valid, but the two instances are not equal universes: class (c) cannot
  be discharged by `conv_Ind` (which compares instances by equality) and really needs the cumulativity rule.
  The same test for the `list@{..82}` sites (finished after the stage-0 commit, 255 s): with the same `s`,
  against each level whose name ends in `.82` and against `Stdlib.Lists.List.970`, `(s <= c, c <= s)` is
  `(false, false)` for `Primitive.82` and `(true, false)` for `PCUICCumulativitySpec.82`, `All_Forall.82`,
  `ReflectEq.82` and `List.970`. No class (c) pair is equated by the constraints.

**Not done in stage 0.** The class table of the prototype (`e2/ProbeElab3.v`, design section 3) is NOT pinned
as tests: reproducing it needs the elaborator on the real environment (6:42 wall and tens of GB for the
prototype, which binds the elaborated environment). It belongs to the elaborator stage, as booleans.

## E2 stage 1 DONE: external inputs of the capture gate, lift case of the inference, extended gate (2026-11-10)

Design: `setmodel/design/E2_TUP_DESIGN.md`, section 5 and stage 1 of section 7; coordinator decisions D2 + E5
(header of that file). Capture mode only; the closed gate has no lift case and reads no input.

**What exists now.**

- `NestedMvpInfer.v`, block "E2 stage 1: the external inputs of the capture gate":
  - `Class mvp_orc := { mvp_upb : sort -> sort -> bool; mvp_tbl : list (term × term × mvp_ctrace) }`: the two
    untrusted inputs of the capture gate. `mvp_upb` is the lift oracle (D2), `mvp_tbl` the external trace table
    (E5 option T1). The trace types `mvp_cstep` / `mvp_ctrace` moved here from `NestedMvpConv.v` (same
    constructors; qualified names are now `NestedMvpInfer.cs_*`).
  - Instances: `mvp_orc_none` (refuses every lift, empty table); `mvp_orc_check ϕ tbl` (decides by
    `leq0_universe_check ϕ`, state prepared once); `mvp_orc_memo ϕ pairs tbl` (runs the checker once on each
    candidate of `pairs`, then only looks a lift up among the candidates that passed).
  - Soundness is a class, found by instance resolution: `mvp_up_sound {orc} ϕ : Prop := forall s s', mvp_upb s
    s' -> leq_sort ϕ s s'`, with `mvp_up_none_sound`, `mvp_up_check_sound`, `mvp_up_memo_sound` (none of them
    has a hypothesis), `mvp_up_sound_sub`, `mvp_up_sound_ext` (from the global constraints to
    `global_ext_constraints Σ`). Every soundness statement asks `mvp_up_sound (global_constraints Σ.1)`, so the
    same hypothesis serves `Σ`, the arity environments and the copy environments (same global universes).
  - `mvp_infer_app lk oki {orc}` has the arm `tUp s s' A`: infer `A`, ask the result to be `tSort s`
    syntactically, ask `mvp_upb s s'`, answer `tSort s'`. Sound by `type_Up` (`wf_sort Σ s'` comes from the
    `wf_universes` hypothesis the theorem already had). The pre-E2 fixpoint is kept as `mvp_infer_app_e1`, with
    `mvp_infer_app_none : mvp_infer_app (orc := mvp_orc_none) = mvp_infer_app_e1` (pointwise), and the
    inference is monotone in the lift oracle (`mvp_up_le`, `mvp_infer_app_up_mono`, `mvp_check_app_up_mono`).
- `NestedMvpConv.v`: the same arm in `mvp_infer_cv`, with `mvp_infer_cv_e1` and `mvp_infer_cv_none`; the cases
  of `mvp_infer_cv_of_app`, `mvp_infer_cv_mono`, `mvp_infer_cv_sound` for it. The oracle of the gate is
  `mvp_cv_ext decls := mvp_cv_cong decls || mvp_cv_table mvp_tbl` (`mvp_cv_ext_sound`, unconditional;
  `mvp_cv_ext_none`: with the empty table it is `mvp_cv_cong`); `mvp_gate_cv` and `mvp_copy_cv`
  (`NestedMvpCvLead.v`) are this oracle. So the table is read at every site that is up to conversion (result
  index, occurrence index, copy lead, container index context).
- Threading. The inputs are an implicit class argument `{orc : mvp_orc}` introduced by `Context` in a section
  `WithOrc<n>` wrapped around the body of each file between `NestedMvpInfer.v` and `ModelNestedEnv.v` that
  needs it (ILead, CvLead, Target, CtorTyping, BodyCheck, ModelNestedStep, ModelNestedMvpCorr,
  ModelNestedSourceTransfer (inside `Module ST`), and the existing sections of ModelNestedNewInd, TauSource,
  TauNewInd, TauCert). The soundness hypothesis is `{hup : mvp_up_sound ..}` on the lemmas that reach a typing
  derivation (`mvp_infer_app_sound`, `mvp_infer_cv_sound`, the sections of ILead / CvLead / CtorTyping /
  BodyCheck, `mvp_compiled_target_model`, `mvp_compiled_target_environment`, `nested_target_step`,
  `nested_cons_checked`, `nested_target_step_cap`, `nested_tau_cons_checked`).
  Functions that read the inputs (measured with `About`): `mvp_copy_okb`, `mvp_order_okb`, `mvp_copy_capb`,
  `mvp_order_capb`, `mvp_indexed_capb`, `mvp_key_ue`, `mvp_beta_key_okb`, `mvp_late_okb`, `mvp_blead_okb`,
  `mvp_gate_cv`, `mvp_copy_cv`, `mvp_ctx_check_app`. Functions that do not: `mvp_compile`, `mvp_keys`,
  `mvp_key_caps`, `mvp_caps_fn`, `mvp_base`, `mvp_fields_okb`, `mvp_copies_validb`, `mvp_copy_sorts_okb`,
  `mvp_indexed_okb`, `mvp_source_shapeb`, `mvp_block_okb`, `mvp_deps_okb` / `mvp_deps_capb`. Consequence: the
  compiled target and the interpretation `genv_checked` do not depend on the inputs.
  Because two closed-gate functions (`mvp_copy_okb`, `mvp_order_okb`) share code that takes the argument, the
  closed gate is instantiated at `mvp_orc_none` wherever it is used at the top level.
- `ModelNestedEnv.v`: the texts of `mvp_env_okb`, `genv_checked`, `mvp_env_ok`, `mvp_env_okbP` and
  `nested_env_model` are unchanged; they sit in sections `AtNone1` / `AtNone2` with `#[local] Existing Instance
  mvp_orc_none` (and `mvp_up_none_sound`), so they are the gate and the theorem at the trivial inputs. New, in
  `Section Extended`:
  - `mvp_env_okb_x {orc} decls`: as `mvp_env_okb`, the block test being `plain_blockb || mvp_nested_okb (orc :=
    none) || mvp_nested_cap_okb (orc := none) || mvp_nested_cap_okb (orc := orc)` (`old || new`);
  - `mvp_env_okb_x_of decls : mvp_env_okb decls -> mvp_env_okb_x decls`, for any inputs;
  - `nested_env_model_x {cf} univs retro decls {hup : mvp_up_sound univs.2}`: same statement as
    `nested_env_model` with `mvp_env_okb_x`, and the SAME interpretation `genv_checked decls`;
  - `mvp_env_okb_u Σ pairs tbl := mvp_env_okb_x (orc := mvp_orc_memo (global_constraints Σ) pairs tbl)
    Σ.(declarations)` and `mvp_env_okb_u_of`.
- `NestedEnvConsistency.v`: the existing theorems are textually unchanged (the diff removes only the import
  line). New: `checked_model_x`, `checked_consistency_gen_x`, `checked_empty_inductive_x` (any inputs, hypothesis
  `mvp_up_sound (global_constraints Σ.1)`), `checked_consistency_gen_u`, `checked_empty_inductive_u` (the
  decidable instance, no hypothesis on `pairs` / `tbl`), and the public `checked_sprop_consistency_x`,
  `checked_prop_consistency_x`, `checked_empty_inductive_x`, `checked_sprop_consistency_u`,
  `checked_prop_consistency_u`, `checked_empty_inductive_u` in `Module NestedEnvConsistency`.

**Why the decidable instance takes candidate pairs.** Stage 0 measured about 6 to 8 s per query of
`leq0_universe_check` on the constraints of the quoted typing environment, after 46 s of preparation. The
inference meets the same lift at many sites and is re-run by several checks, so the gate must not query the
checker per site. `mvp_orc_memo` queries it once per candidate; the candidates are an untrusted input (the
elaborator knows them: 33 distinct pairs in the typing block), a refused candidate is dropped.

**Accepted now** (tests `up_*` at the end of `ModelNestedEnvTests.v`; fixtures `up_orc`, `up_pair_block`,
`up_env`, `up_nat := tUp Set Type1 nat`, `up_tree_block X Y`, `up_idx_block i j`, `up_genv`, `up_pairs`):
- a lifted type as index argument of a result (`T : Type1 -> Set`, `leaf : T (tUp Set Type1 nat)`, with a
  container field `list U`): `up_idx_accepted`; verdicts (closed gate, capture gate at none, capture gate with
  the oracle, `mvp_env_okb`, `mvp_env_okb_x`) = (false, false, true, false, true). `up_idx_u_gate`: the same
  block through `mvp_env_okb_u` with the pair among the candidates.
- controls without lift keep their verdicts (`up_tree_ctrl`, `up_idx_ctrl`: all true); `up_orc_pairs` pins the
  oracle on four pairs; `up_table` pins the table path of `mvp_cv_ext` at the level of the oracle.

**Rejected, pinned** (`up_idx_rejected`, `up_idx_u_gate`):
- a lift with a false inequality (`tUp Type1 Set Set`), also when it is proposed as a candidate pair;
- a lift at the wrong source sort (`tUp Type1 Type2 nat`: `nat` is not at `Type1`);
- a valid lift whose target is not the expected sort (`tUp Set Type2 nat` where `Type1` is expected):
  comparison is still syntactic, this is stage 2;
- the lifted block without candidate pairs (this is the gate before E2).

**Facts measured, not changes.**
- A lift inside a block-free FIELD (`c : up_pair (tUp Set Type1 nat) Set`) is accepted by every gate, already
  before E2, and so is an ill-typed lift there (`tUp Type1 Set Set`): test `up_field_accepted`. The gates do
  not type block-free fields (`mvp_field_okb`: `no_ind_occ kn t` suffices; the field is copied unchanged into
  the compiled target, its typing comes from the well-formedness hypothesis of the theorems). The design's
  stage-1 test "a field `box (tUp Set u nat)`" is therefore not a new acceptance.
- DESIGN GAP. A lifted closed KEY argument (`p : up_pair (tUp Set Type1 nat) Tree`) is rejected by every gate,
  with or without the oracle; the only false conjunct is `mvp_copy_capb`. Closed key arguments are not checked
  by `mvp_infer_app` but by the CLOSED inference `mvp_check (lookup_global D) mvp_mono_inst [] a T` (no lift
  case, shared with the closed gate) together with `mvp_ufreeb ue a` (`mvp_levels_okb` has no lift case):
  `mvp_closed_arg_okb` (`NestedMvpTarget.v`). The same closed inference guards the domains of lambda key
  arguments, the index arguments of keys (`mvp_idx_arg_okb`, `mvp_cidx_arg_okb`), the telescopes of
  `mvp_clamn_mb`, and `tau_tele_ok`. The design (section 4) did not list these sites. See stage 1b
  (section below), which closes the gap for closed key arguments.

**Deviations from the design.**
- The parameter is a class with two fields (lift oracle and trace table) instead of a section variable `upb`,
  so that E5 option T1 needed no second threading.
- The top-level instance is `mvp_orc_memo` (candidate pairs) instead of `leq0_universe_check` per query (F2),
  for the cost reason above. `mvp_orc_check` and `mvp_up_check_sound` exist and can be used through the `_x`
  theorems.
- `mvp_univ_free` got NO lift arm (the design proposed one): it is the universe side condition of the closed
  gate. `mvp_wf` (`NestedMvpCompile.v`) got no lift arm either: nothing accepted so far puts a lift where
  `mvp_wf` is asked.
- The old gate is not "the instance at `fun _ _ => false`" of a generalised text by a lemma: its text is
  unchanged and elaborates at `mvp_orc_none`; the extended gate is `old || new` and `mvp_env_okb_x_of` is
  immediate.

**D5 (hypothesis not met today).** The theorems keep `wf_ext Σ` as a hypothesis. The quoted typing
environment's constant bodies still carry placeholder annotations (design, section 6), so `wf_ext` of the
elaborated environment is NOT established today; the gate skips constants. Nothing in this stage changes that.

**D1 (dependency, out of scope).** Class (c) of the design (container universe instances, 21 sites of the
typing block) needs cumulativity for inductive types. By user ruling this belongs to the separate
cumulative-inductives work and nothing of it is implemented or imitated here. When cumulative inductives land
upstream, the trace checker (`mvp_conv_trb`, case `cs_ind`, which today asks equal instances as `conv_Ind`
does) and the semantic layer need a case for the new conversion rule.

**Verification (stage 1).** Incremental builds with the scratch helper after each edit; then
`fullchain_g7.sh e2s1`: utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0.
Honest account: in that run every directory, setmodel included, had nothing left to rebuild, because the
incremental builds had already recompiled the whole reverse-dependency closure of `NestedMvpInfer.v` in
setmodel (ILead, Conv, CvLead, Target, CtorTyping, BodyCheck and every `Model*` file above them up to
`NestedEnvConsistency.v`, plus the four test files); nothing outside `setmodel/` was edited. No `.v` of
`setmodel/theories` is newer than its `.vo`. `tools/test-universe-state.py` and
`tools/test-nested-universe-sharing.py` pass; `tools/test-nested-positivity.py` fails at its last check
("expected 15 PCUIC typing constructors, found 18"), the known stale failure. `Print Assumptions` of the nine
public theorems `checked_{sprop_consistency,prop_consistency,empty_inductive}{,_x,_u}`: the same 60 names each
(27 `Z.*` and the primitive Int63 / Float / String axioms). `Check` confirms the statement of
`checked_sprop_consistency` (hypothesis `mvp_env_okb (declarations Σ.1)`). No `Admitted`, `admit`, `Axiom`,
new `Parameter` or fuel. NOT verified: the gate with lifts on the real typing block (needs the elaborator,
stage 4), and no run of `mvp_env_okb_u` on real constraints (only the cost of the queries was measured).

## E2 stage 1b DONE: closed key arguments with lifts (2026-11-10)

Closes the DESIGN GAP of stage 1 for the first of the closed-inference sites: a closed key argument that
contains lifts, `p : up_pair (tUp Set Type1 nat) Tree`. Capture mode only.

**What exists.**
- `NestedMvpInfer.v`, block "E2 stage 1b: the closed inference with lifts" at the end of the file:
  `mvp_infer_up` / `mvp_check_up` = the text of the closed inference `mvp_infer` (no application case) plus
  the lift arm of stage 1 (`tUp s s' A` at `tSort s'` when `A` is inferred at exactly `tSort s` and
  `mvp_upb s s'`); `mvp_levels_upb L t` = `mvp_levels_okb L t` plus a lift arm
  (`mvp_upb s s' && mvp_sort_okb L s && mvp_sort_okb L s' && ..`). Lemmas: `mvp_infer_up_none`,
  `mvp_check_up_none` (at `mvp_orc_none` it IS the closed inference), `mvp_levels_upb_none` (by
  `reflexivity`), `mvp_infer_up_of_infer`, lookup monotonicity `mvp_infer_up_mono` / `mvp_check_up_mono`,
  `mvp_infer_up_app` / `mvp_check_up_app` (into the application-aware inference), `mvp_levels_upb_wf`,
  `mvp_check_up_sound` (typing, under `mvp_up_sound` and `L` included in the levels of the environment).
- `NestedMvpTarget.v`: `mvp_up_arg_okb ue D ui a p` (capture mode `ue = Some L` only: `closedu 0 a`,
  `mvp_levels_upb L a`, `closedn 0 a`, closed expected type, `mvp_check_up .. [] a (p.(decl_type)@[ui])`),
  `mvp_up_arg_okb_inv`; it is the new LAST disjunct of `mvp_arg_capb`. The previous text is kept as
  `mvp_arg_g7c3_capb` with `mvp_arg_capb_of_g7c3` (old implies new). At the trivial inputs nothing is added:
  `mvp_up_arg_okb_none` (it implies `mvp_closed_arg_okb`) and `mvp_arg_capb_none` (new implies old at
  `mvp_orc_none`). `mvp_closed_arg_okb`, `mvp_levels_okb`, `mvp_ufreeb` and the closed gate are untouched.
  Consequence: `mvp_arg_capb` / `mvp_args_capb` now read the inputs (they did not in stage 1).
- `NestedMvpCtorTyping.v`, `copy_arg_src`: a first case for the new disjunct (typing by
  `mvp_check_up_sound`, then as the closed case).
- `ModelGenericBlockRealization.v`: `mvp_typed_arg_mem` (the membership of a closed argument from a typing
  derivation; the proof is the tail of `mvp_closed_arg_mem`, which is unchanged). That file reads no input.
- `ModelNestedTauSource.v`: `Section KeyFit` takes `{orc}` and `{hup : mvp_up_sound (global_constraints Σ)}`;
  `tau_closed_arg` is `(mvp_closed_arg_okb .. \/ mvp_up_arg_okb ..) /\ tau_free ..`; `tau_arg_mem` has the
  new sub-case; `Section TContainer` takes `{hup : mvp_up_sound univs.2}`; `tau_free_of_typing`;
  `tau_args_of_capb` has a first case for the new disjunct. `ModelNestedTauNewInd.v`: `Section NewInd` takes
  `{hup}`. Nothing else changed; `ModelNestedEnv.v` and `NestedEnvConsistency.v` are as in stage 1.

**Accepted (tests in `ModelNestedEnvTests.v`).** `up_key_accepted`:
`node (c : up_pair Set Set) (p : up_pair (tUp Set Type1 nat) Tree)` and the variant with the lift also in the
block-free field, verdicts `(false, false, true, false, true)` (closed gate, capture gate without inputs,
capture gate at `up_orc`, `mvp_env_okb`, `mvp_env_okb_x` at `up_orc`); `up_key_u_gate`: accepted by
`mvp_env_okb_u` with the candidate pairs, rejected with none.

**Restrictions (decidable; rejected tests).** `up_key_rejected`, all five verdicts false: a key argument
whose lift has a false inequality (`tUp Type1 Set Set`), a wrong source sort (`tUp Type1 Type2 nat`: the
inferred sort of the body must be syntactically the source), the wrong target sort for the parameter
(`tUp Set Type2 nat` where `Type1` is expected: the comparison with the parameter type is syntactic until
stage 2). A lifted key argument must be closed, application-free (`mvp_infer_up` has no `tApp` case, as the
closed inference), with every level of its sorts in the level set of the mode (`mvp_levels_upb`), and its
sorts must be `Type` sorts (`mvp_sort_okb` is false on `Prop` / `SProp`, as for `mvp_levels_okb`).

**Still on the closed inference without lifts (NOT changed).** The domains of lambda key arguments
(`mvp_lam_arg_okb`), the index arguments of keys (`mvp_idx_arg_okb`, `mvp_cidx_arg_okb`), the telescopes of
n-ary lambda keys (`mvp_clamn_mb`, `mvp_tele_okb`, `tau_tele_ok`), the container parameter telescope check.
Each needs the same treatment (an alternative by `mvp_check_up` + `mvp_levels_upb` in capture mode, the
consumer in `NestedMvpCtorTyping.v` and in `ModelNestedTauSource.v`); none was needed by a hand-built test so
far. Which of them the typing block needs is to be read off the elaborated block (stage 4).

**Verification (stage 1b).** Incremental builds with the scratch helper (the reverse-dependency closure of
`NestedMvpInfer.v` in setmodel up to `NestedEnvConsistency.v` and the four test files were recompiled by them),
then `fullchain_g7.sh e2s1b`: utils, common, pcuic, template, export, safechecker, setmodel, pipeline all
status 0, with nothing left to rebuild in any directory (honest account: the chain only confirmed that every
`.vo` is up to date; no `.v` of `setmodel/theories` is newer than its `.vo`). `test-universe-state.py` and
`test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails at its known stale last check.
`Print Assumptions` of the nine public theorems: output byte-identical to stage 1 (60 names each). No
`Admitted`, `admit`, `Axiom`, new `Parameter` or fuel. NOT verified: anything on the real typing block.

## E2 stage 2 DONE: types equal up to outer lifts (2026-11-10)

Design stage 2, with a simpler mechanism than the design's (no lift normal form). Capture mode only.

**Observation.** `type_Raise` and `type_Lower` give `tUp s s' A` and `A` the same inhabitants. So a term whose
inferred type is `T` can be used where `B` is expected as soon as `T` and `B` are syntactically equal after
ALL their outer lifts are stripped; the lifts of the two sides need not be the same nor compose, and
`conv_up_up` / `conv_up_refl` are not used. What lowering and raising need (the sorting of each layer,
`wf_sort` of the target, the inequality) comes from `inversion_tUp` (`PCUICConversionBoundary.v`) applied to
a sorting of the whole type. The expected type is sorted at every comparison of the gate. For the inferred
type there is NO validity lemma in this fork, so the check re-infers it (`mvp_infer_app`, which has the lift
case since stage 1).

**What exists (`NestedMvpConv.v` only; no other file of `theories/` changed except the tests).**
- `mvp_up_strip`, `mvp_isup`, `mvp_up_layersb` (every outer layer accepted by the lift oracle), and
  `mvp_cv_lift Γ s T B := (mvp_isup T || mvp_isup B) && mvp_up_layersb T && mvp_up_layersb B &&
  (mvp_up_strip T == mvp_up_strip B) && (if mvp_isup T then isSome (mvp_infer_app lk oki Γ T) else true)`.
- The oracle of the gate: `mvp_cv_ext := mvp_cv_cong || mvp_cv_table mvp_tbl || mvp_cv_lift`. The stage-1
  oracle is kept as `mvp_cv_ext_s1` with `mvp_cv_ext_of_s1` (old implies new). `mvp_gate_cv` and `mvp_copy_cv`
  are `mvp_cv_ext`, so the comparison up to lifts lands exactly where conversion is already allowed
  (`mvp_cmp_cv` in `mvp_infer_cv`: function type against the product, argument type against the domain,
  telescope entries, final check), i.e. in `mvp_indexed_capb`, `mvp_order_capb`, the copy lead and the
  container index context of `mvp_copy_capb`. The fixpoints `mvp_infer_cv` / `mvp_infer_app` are unchanged.
- At the trivial inputs: `mvp_cv_lift_none` (constantly `false`), `mvp_cv_ext_none` still an equality with
  `mvp_cv_cong`.
- Soundness notion changed: `mvp_cv_sound cv` is now a typing transport
  (`cv Γ s T B -> wf_local Σ Γ -> forall t, t : T -> B : tSort s -> t : B`); the previous notion (equality or
  a conversion) is `mvp_cv_conv_sound`, with `mvp_cv_sound_of_conv`; `mvp_cv_{table,delta,cong}_conv_sound`
  are the previous proofs and `mvp_cv_{table,delta,cong}_sound` follow. New: `mvp_up_lower`, `mvp_up_raise`,
  `mvp_cv_lift_sound`, `mvp_cv_ext_sound` (three cases). No downstream file needed a change.

**Accepted (tests in `ModelNestedEnvTests.v`, fixtures `up_raise_block`, `up_lower_block` inside the
functor).** `up_raise_accepted`: index type `tUp Set Type1 nat` (also under a second lift
`tUp Type1 Type1 (..)`) with the index argument `0 : nat`; `up_lower_accepted`: field
`n : tUp Set Type1 nat` used as an index of type `nat`. Verdicts `(false, false, true, false, true)`:
accepted at the inputs `up_orc` only. Controls `up_lift_ctrl`. `up_cv_lift` pins the oracle directly.

**Restrictions (decidable; rejected test `up_lift_rejected`, all verdicts false).** The stripped types must
be syntactically equal (`Set : Type1` where `tUp Set Type1 nat` is expected); every outer layer of both sides
must be accepted by the lift oracle (`tUp Type1 Set nat` as expected type or as field type); an inferred type
with outer lifts must be typed by `mvp_infer_app` (`n : tUp Type1 Type2 nat`, wrong source sort). Lifts
under a binder or inside an application are NOT crossed (`up_cv_lift`, fourth component: a product whose
codomain is lifted is not equal to the plain product).

**Deviations from the design.**
- No `mvp_up_norm` / `mvp_ty_eqb` and no use of `conv_up_up`: stripping all outer lifts on both sides accepts
  strictly more than equality of lift normal forms and needs only `type_Raise` / `type_Lower`.
- The comparison is an oracle of `mvp_cv_ext`, not a change of the `==` positions of `mvp_infer_app` (design
  G2). Consequence: the sites that still use `mvp_infer_app` / `mvp_check_app` / `mvp_check_up` WITHOUT a
  conversion oracle compare syntactically: `mvp_fields_okb`, `mvp_args_capb` (key arguments, stage 1b: the
  type of a lifted key argument must be syntactically the parameter type), `mvp_beta_key_okb`,
  `mvp_late_okb`, `mvp_blead_okb`, and `mvp_tele_eqb` (R2). These are the checks that E1 left syntactic.
- Reach toward the typing block, as far as it can be said without the elaborator: class (d) of the design
  (composed outer lifts, 2 sites) is covered by this comparison when it occurs at a `mvp_cmp_cv` position;
  class (e) (function-typed arguments, 19 sites: a lift under a binder, needs eta and `conv_up_Prod` /
  `conv_up_dom`) is NOT covered; class (c) is out of scope (D1).

**Verification (stage 2).** Incremental builds (`NestedMvpConv.v` and its whole reverse-dependency closure up
to `NestedEnvConsistency.v` and the test files were recompiled by them), then `fullchain_g7.sh e2s2`: all
directories status 0 with nothing left to rebuild; the two universe python tests pass, the positivity one
fails at its known stale last check. `Print Assumptions` of the nine public theorems: byte-identical to
stage 1 (60 names each). No `Admitted`, `admit`, `Axiom`, new `Parameter` or fuel. NOT verified: anything on
the real typing block.

## E2 measurement on the block elaborated by the PROTOTYPE (scratch only, 2026-11-10)

Not a result of the repository gate: a proxy for the table rerun of stage 4, done after stage 2 to see which
lines move. Scratch files `e2w/ProbeE2e.v`, `ProbeE2f.v`, `ProbeE2g.v` (outputs `pE2e.out`, `pE2f.out`,
`pE2g.out`) in the scratchpad, on top of the design prototype `e2/ProbeElab3.v` (recompiled against the
stage-2 `.vo` files: 426 s wall, 33.8 GB peak; it binds the elaborated environment and block with
`Eval vm_compute`, which the repository version must NOT do). The gate functions are the ones of the
repository at stage 2, applied to `rest := erest.1`, `md := eblock.1`, at two inputs: `mvp_orc_none`, and an
UNTRUSTED input that accepts every lift pair (`mvp_upb := fun _ _ => true`, empty table; the prototype emits
a lift only where the Template sort comparison succeeded, and nothing here re-checks that). No constraint
was decided, so nothing here says the block passes `mvp_env_okb_u`. The probes take about 70 s and 2.3 GB.

- **Conjuncts** (shape / block / params / fields / copies_valid / order / copy_sorts / copy / deps / indexed):
  `false true true false true false true false false false` at BOTH inputs. Against the E1 table only
  `copies_valid` differs (it was `false`), and that is not progress: see the last item.
- **Occurrence index of the result (`mvp_res_inst_cvib`), constructors with an occurrence.** `type_Ind`:
  `false` without lifts, `true` with them: the ONE line that the lift mechanisms of stages 1-2 move.
  `type_Construct`: `true` at both inputs (it was `false` on the re-annotated block of E1, so the annotations
  of the elaborator alone move it). `type_Proj`: `false` at both. Its first failing subterm is an argument
  whose inferred type is `list@{sup(Set, BasicAst.191, .532, .533, .790, .791, Universes.2081,
  PCUICPrimitive.76, MSetInterface.28)} term` where the declared domain is
  `list@{Stdlib.Lists.List.970} (tUp .. term)`: same inductive, DIFFERENT instance, arguments equal once
  outer lifts are stripped. That is exactly class (c) (container universe instance), out of scope (D1).
- **Order parts** (late / containers_order / orig_lead): `false true false` at both inputs. Original lead per
  constructor: `false` for `type_Ind`, `type_Construct`, `type_Proj` at both inputs. NOT classified.
- **Key `ctx_inst`** (copy lead / copy index context / key arguments / container check, capture mode):
  `false true true false` at both inputs; copy lead `false` for each of `ctx_inst_nil`, `ctx_inst_ass`,
  `ctx_inst_def`. NOT classified.
- **K1 is not optional.** After elaboration the key of `type_Prim` is
  `primitive_typing_hyps _ (fun .. => tUp _ _ (typing ..)) _ _ _`: the body of the key lambda carries an
  outer lift (before elaboration it is `typing ..`). The recogniser `mvp_iocc` then returns `false`, the
  field is refused by `mvp_fields_okb`, the key disappears from `mvp_keys` (only `ctx_inst` is left, which is
  why `copies_valid` reads `true`) and `type_Prim` has no recognised occurrence. So on the elaborated block
  the occurrence that the re-annotated block had is LOST until design stage 3 (lifted key body) is done.
  The key lambda of `ctx_inst` (3 binders, body `typing ..`) carries no lift.
- The other refused fields are the ones refused before E2 (`All_local_env`, `All`, `case_branch_typing`,
  `case_side_conditions`, `convSpec0`, the `lift_typing` applications); no field type of the block has an
  outer lift around a type that mentions the block.

## E2 stage 3 DONE (K1): a lambda key whose body is the block under lifts (2026-11-10)

Capture mode only. The closed gate reads no input and its field check is still pinned to `mvp_beta1` (unchanged)
by `mvp_beta_single`; with `fd = None` the new guard below is vacuous (`mvp_beta_src_none1`,
`mvp_beta_fieldb_closed_noup`), and `mvp_beta_fieldb_eq1` (the G7c-3 equality with the closed reference) is
still proved.

**What is accepted now.** A container occurrence `C (fun x1 .. xn => tUp s1 s2 (.. (tUp sk-1 sk B))) ..` in a
field of the block, where `B` is a direct occurrence of the block (`direct_occ kn`), with one or several
binders and one or several consecutive outer lifts. K1 of the design: the lift is transparent for the copy.
The copy of `C` at this key is taken at the bare occurrence: a container field `P x1 .. xn` becomes
`B[x1..xn]` mapped to the target (not the lifted term), and its sort annotation in the copy is the source sort
`s1` of the innermost lift, i.e. the sort of the block member, instead of the sort `sk` of the container
field. The copy's own sort is the E4 maximum, as before.

**Layers.**
- Recogniser (`NestedMvpIContainer.v`): `mvp_strip_up`, `mvp_up_src` (source sort of the innermost outer
  lift), `mvp_noup`; `lam_occ_arg` accepts a body `b` with `direct_occ kn (mvp_strip_up b)`. Previous
  functions kept: `lam_occ_arg_s2`, `mvp_key_arg_s2`, `mvp_iocc_s2`.
- Compiler (`NestedMvpCompile.v`): `mvp_beta_leaf` matches the stripped body of the head lambda and returns
  the bare occurrence; `mvp_beta_src target X` is the source sort when the β-leaf of `X` (top-level
  application only) crosses a lift; `mvp_copy_sort`, case `mk_fixed`, is that sort when there is one.
  `mvp_beta1` is UNCHANGED (deviation from the letter of the plan: it is the closed-mode β and the closed gate
  must not move). Previous functions kept: `mvp_beta_leaf_s2`, `mvp_beta_s2`, `mvp_beta_or_s2`,
  `mvp_beta_leaf_okb_s2`, `mvp_beta_okb_s2`, and the whole previous compiler as a textual copy
  `mvp_genuine_s2` .. `mvp_compile_s2` (26 definitions, inside `Section Compile`).
- Gate (`NestedMvpTarget.v`): the telescope check of a lambda key `mvp_clamn_mb` has the arm
  `tUp s1 s2 A, tSort b => (s2 == b) && mvp_upb s1 s2 && mvp_ue_sortb s1 && mvp_ue_sortb s2 &&
  mvp_clamn_mb caps Δ A (tSort s1)`, with the spec constructor `clamn_up`; `mvp_beta_clamb` refuses a lifted
  leaf under a product; `mvp_beta_fieldb` uses the syntactic disjunct `mvp_beta_redb` only when the field
  crosses no lift. `mvp_up_chain b s` (reflexive-transitive closure of the oracle) and
  `mvp_up_chain_leq`, `mvp_clamn_spec_up`, `mvp_beta_alt_up`, `mvp_beta_key_okb_up`: a β-field that crosses
  lifts from `b` has `leq_sort b (its declared sort)`. `mvp_key_indices` (`NestedMvpILead.v`) needed no
  change: the index context of a copy is the container's index context under the key substitution and is
  checked alone, closed and without the block (`mvp_copy_ixb`), so a key argument that names the block,
  lifted or not, never reaches an index type of an accepted copy. Not generalised: no demonstrated need.
- Typing (`NestedMvpCtorTyping.v`): `copy_clamn_src` / `copy_clamn_tgt` return a body `bdy` with
  `mvp_strip_up bdy = tInd ..` and the sort equation
  `match mvp_up_src bdy with Some b => b | None => sT end = ind_sort`; the `clamn_up` case is `type_Up`
  (`wf_sort` from the level set, `leq_sort` from `mvp_up_sound`). `copy_beta_clam_typed` concludes at
  `tSort (match mvp_beta_src target X with Some b => b | None => s end)`; `copy_fields_typed` types the
  `mk_fixed` field at that sort, the relevance being preserved by `leq_relevance_eq`.
- Universe check of the copies (`NestedMvpBodyCheck.v`): `mvp_arg_smaller_leq`,
  `mvp_copy_universes_smaller` (extra hypothesis: the lift-crossing fields are below their declared sort),
  `mvp_copy_universes_smaller_id`; `mvp_copy_body_check` no longer goes through the literal
  `mvp_copy_sorts_id` in its `eo = true` branch.
- Semantics: `interp (tUp _ _ A) = interp A` (`ModelInterp.v`, unchanged). `interp_strip_up`
  (`ModelGenericBlockRealization.v`) for `interp_mvp_beta`; `tau_lamn_up` in `ModelNestedTauSource.v`, whose
  membership proof is `interp_sort_leq` on the oracle's inequality, after moving the two sorts between the
  valuations `wt` and `v` (they are universe-closed).

**Restrictions (decidable, each pinned by a rejected test).**
- R-K1a: every outer lift of the key body is accepted by the oracle, the chain is consecutive, it starts at
  the sort of the block member and ends at the codomain sort of the family (`k1_lift_key_oracle_refuses`,
  `k1_lift_key_rejected` first and second components).
- R-K1b: the body under the lifts is a direct occurrence of the block (`k1_lift_key_rejected`, third).
- R-K1c: the sorts of a key lift are universe-closed and over the level set of the key check
  (`mvp_ue_sortb`; the semantic layer needs `closedu`, the typing `wf_sort`). Pinned at unit level
  (`k1_lift_sorts_pin`): no block-level test separates it from the other level checks.
- R-K1d: a container field that uses the lifted family under a product (`forall n, P n`) is refused
  (`k1_lift_key_rejected`, fourth): the product reduct would be ill-annotated. Such a field was already
  refused in capture mode by the product restriction of the copy (control without lift:
  `(true, false, false, true, true)`, accepted by the closed gate only).

**Invariance: PROVED.** `mvp_k1_invariance` (`NestedMvpTarget.v`):
`mvp_fields_okb_s2 Σ kn target md -> mvp_copies_validb_s2 Σ kn target md -> mvp_fields_okb Σ kn target md /\
mvp_keys = mvp_keys_s2 /\ mvp_compile = mvp_compile_s2 /\ (every key satisfies mvp_key_noupb)`.
The two hypotheses are checks of the previous gate (the field check with the previous recogniser, and the
validity of the previous copies, which every gate mode asks through `mvp_copies_validb`). Pieces:
`lam_occ_arg_eq_s2`, `lam_occ_arg_of_s2`, `mvp_iocc_eq_s2`, `mvp_iocc_of_s2`, `mvp_iocc_not_s2`
(recogniser); `mvp_field_okb_s2_iocc`, `mvp_fields_okb_s2_spec` (the previous field check forces the two
recognisers to agree on every field: `mvp_src_iocc_eq`); `mvp_beta_of_s2`, `mvp_beta_src_some`,
`mvp_beta_or_of_s2`, `mvp_beta_okb_of_s2` (β); `mvp_keys_eq_s2`, `mvp_originals_eq_s2`, `mvp_copies_eq_s2`,
`mvp_compile_eq_s2` (compiler, under `mvp_key_nonewb`: no field of a key copy has a new β-step);
`mvp_beta_new_invalid_s2`, `mvp_copies_validb_s2_nonew` (a field with a new β-step had an invalid previous
copy view, so the previous gate refused the block). There is no narrowing without the validity hypothesis
being needed: a container field `(fun x => tUp s s' Q) y` with `Q` a direct key is the shape where the two
compilers differ, and its previous copy was invalid.
Old into new, by name: `mvp_clamn_mb_of_s2`, `mvp_clamn_arg_mb_of_s2`, `mvp_arg_e2s2_capb` +
`mvp_arg_capb_of_e2s2` (the previous argument check), `mvp_arg_capb_of_g7c3` (now through it; the G7c-3
reference `mvp_arg_g7c3_capb` uses the literal previous telescope check), `mvp_clamn_mb_none` (at the inputs
that refuse every lift the telescope check IS the previous one, so `mvp_arg_capb_none` keeps its statement),
`mvp_beta_clamb_of_s2`, `mvp_beta_fieldb_of_s2` (the previous β field check `mvp_beta_fieldb_s2` implies the
new one on a field without new β-step).

**Deviations.**
- `mvp_beta1` not changed (above).
- The literal "previous capture gate implies new capture gate" is provided at the level of the sub-checks
  that changed (argument, telescope, β-field), not as `_s2` copies of `mvp_beta_fieldsb`,
  `mvp_beta_key_okb`, `mvp_copy_capb` and the gate (the G7c-3 precedent). The top-level statement is the
  invariance theorem.
- `mvp_copy_sorts_id`, `mvp_copy_body_ref`, `mvp_copies_ref`, `mvp_compile_ref_eq` and
  `mvp_compile_g7e1_unchanged` (the pre-E4 reference compiler, built on the current sub-functions) have one
  more hypothesis: no field of a key copy crosses a lift (`mvp_key_noupb`). It is discharged for closed mode
  by `mvp_copy_okb_noup` (`mvp_compile_closed_unchanged` keeps its statement) and for previously accepted
  blocks by the last component of `mvp_k1_invariance`.
- `mvp_ue_sortb` asks universe-closedness in addition to the level set (R-K1c).

**Tests (`ModelNestedEnvTests.v`).** Verdict tuple as in stage 1 (closed gate, capture gate without inputs,
capture gate at `up_orc`, `mvp_env_okb`, `mvp_env_okb_x` at `up_orc`). Fixtures `k1box`
(`pb (n : nat) (p : P n)`), `k1box2` (two-binder family), `k1pfbox` (`mk (f : forall n, P n)`), block
`Tree : Type@{s} := leaf | node (b : c key) with U : Set := mku | su (u : U)`. Accepted
`(false, false, true, false, true)`: `k1_lift_key_accepted` (one binder, two binders, two lifts
`Set <= Type1 <= Type2`); `k1_lift_key_copy` (the copy has sort `Type1` and its field is the bare member at
`Set`). Rejected at every input: `k1_lift_key_rejected` (four blocks), `k1_lift_key_oracle_refuses` (with the
control: the capture gate accepts it at an unsound oracle answering `true`). `k1_lift_sorts_pin`.
Invariance instances: `k1_new_block_previously_refused`, `k1_previous_targets_unchanged`. Observed, not a
restriction: a lift from a sort to itself is accepted when the oracle accepts it (the elaborator never emits
one). No existing verdict changed (the test file compiles unchanged above the new examples).

**Verification (stage 3).** Incremental builds of every touched file and its reverse-dependency closure, then
`make -k -j16` of the whole `setmodel` directory: exit 0, nothing left to rebuild. `Print Assumptions` of the
nine public theorems: identical to stage 2. No `Admitted`, `admit`, `Axiom`, new `Parameter` or fuel. The
final theorems of `NestedEnvConsistency.v` are untouched. NOT run at this commit: the full chain outside
`setmodel` (`fullchain_g7.sh`; run before the last code commit of the session, see below) and anything on
the real typing block.

## E2 stage 4 DONE: the untrusted elaborator `NestedMvpElab.v` (2026-11-10)

**What it is.** `setmodel/theories/NestedMvpElab.v` inserts the universe lifts that a block translated from
Rocq does not carry. It is the re-annotation pass of `NestedMvpReannot.v` with one more step,
`mvp_elab_coerce t T E` (a term `t` of computed type `T` used at the expected type `E`), applied where an
expected type is known: the argument of an application (domain read on the computed type of the function),
the arguments of `tInd` and `tConstruct` nodes (telescope of the declaration, `mvp_elab_ind_tele`,
`mvp_elab_ctor_tele`, through `mvp_elab_head_args`), and the result indices of a constructor (index
telescope of the body, in `mvp_elab_ctor pars idx c`). The coercion goes under the binder when `t` is a
lambda and `E` a product, keeps `t` when `T` and `E` are equal or equal up to their outer lifts, gives
`tUp b a t` when `T = tSort b`, `E = tSort a` and `b <> a` (D6: a lift from a sort to itself is never
emitted), and keeps `t` otherwise. Entry points: `mvp_elab_tm Γ t : term × option term`,
`mvp_elab_block lk kn md`, `mvp_elab_gdecl`, `mvp_elab_env ds` (fold from the oldest declaration, each one
elaborated against the already elaborated prefix; constant bodies are not touched), `mvp_elab_decl_in`.
Everything is total and structural, without fuel. No file of the gate and no theorem depends on it: the pass
is untrusted, the gate checks its output as it checks any block. D5 stands: `wf_ext` of the elaborated
environment is a hypothesis of the final theorems, not something this file provides.

**The pin (D3).** `mvp_pin_erase` overwrites the annotation slots the pass may write (as `annot_erase`) and
removes every `tUp`; `mvp_pin_blockb md md'` and `mvp_pin_envb ds ds'` compare two blocks / environments
after that erasure. They are the test-level booleans asked by D3. Beyond D3 the pin is also PROVED for every
input: `mvp_elab_coerce_pin`, `mvp_elab_args_pin`, `mvp_elab_head_args_pin`, `mvp_elab_tm_pin`,
`mvp_elab_decl_pin`, `mvp_elab_ctx_pin`, `mvp_elab_block_pin`, `mvp_elab_gdecl_pin`, `mvp_elab_env_pin`,
`mvp_elab_env_names`, and the boolean forms `mvp_elab_block_pinb`, `mvp_elab_env_pinb`. The pin is up to
annotations and lifts only (no eta is ever performed, so the "eta" of D3 is not used).

**Candidate pairs.** `mvp_ups t`, `mvp_ctx_ups`, `mvp_block_ups md`, `mvp_gdecl_ups`, `mvp_env_ups ds`
collect the `(s, s')` of the lifts; `mvp_block_ups` of the elaborated block is the `pairs` argument of
`mvp_env_okb_u`. `mvp_ups_trivial` counts the lifts from a sort to itself (always 0 on an output).

**Tests (`NestedMvpElabTests.v`, 30 s, 1.9 GB).**
- Fixed points, on the faithful hand-built blocks and environments: `el_mix_env_fix`, `el_c3_fix`,
  `el_p2f_fix`, `el_kidx_fix`, `el_kidx_clam_fix`; where no lift is needed the pass is the re-annotation pass
  (`el_is_reannot`); a block that already carries its lifts is a fixed point (`el_lifted_fix`).
- Lifts are inserted: a result index and a closed key argument (`el_idx_lift`, `el_key_lift`: the output is
  literally the stage 1 / 1b fixture), a lambda key whose body is the block at a family of a larger sort
  (`el_k1_lift`: literally the stage 3 fixtures, one and two binders), the emitted pairs (`el_k1_ups`),
  idempotence (`el_idem`), the pin (`el_pin`) and a block that differs by more than annotations and lifts
  (`el_pin_separates`, `false`).
- The gate on elaborated blocks (functor `NestedMvpElabTests (Z : IZFU) (C : ChoiceOp Z)`, verdict tuple of
  stage 1 in `el_verdicts`): `el_k1_gate` and `el_up_gate`: the blocks WITHOUT lift are
  `(false, false, false, false, false)`, their elaborations `(false, false, true, false, true)`;
  `el_k1_u_gate`: `mvp_env_okb_u` with the pairs `mvp_block_ups md` of the elaborated block is `true`, with
  no pair `false`.
- The native typing block: `el_kn`, `el_rest0`, `el_rest := mvp_elab_env el_rest0`,
  `el_typing := mvp_elab_block (lookup_global el_rest) el_kn typing_block` are plain `Definition`s (never
  bound by `Eval vm_compute`; only booleans and counts are computed). `el_typing_pin = (true, true)` (block
  and environment), `el_typing_ups = (0, 0, 517, 0, 2515, 0)` (lifts and trivial lifts before: none; after:
  517 in the block, 2515 in the environment, none trivial), `el_typing_idem = (true, true)`.

**Restrictions of the pass** (it is untrusted, so these are limits of what it finds, not soundness
conditions; each is visible in the measurement below).
- R-El1: in an application whose function has a computed type that is not SYNTACTICALLY a product, the
  input annotation is kept and nothing is coerced (no head normalisation: the pass has no reduction). Seen
  on field 17 of `type_Proj` (the type of `subst_instance_sort` is an application of `UnivSubst`, a product only after δβ),
  where the placeholder annotation of the native translation survives.
- R-El2: only an outer `tSort b` against `tSort a` produces a lift. Nothing is done when the computed and
  the expected type differ under a binder (class (e)) or in the instance or the arguments of an inductive
  type (class (c)).
- R-El3: constant bodies are not elaborated (the gate reads the types).

**Deviations.** The pin is proved in general in addition to the test-level boolean. Constructor result
indices are coerced too (not in the prototype `e2/ProbeElab3.v`; needed for `el_idx_lift`).

## E2 measurement on the real block elaborated by `NestedMvpElab.v`: classified table (scratch probes, 2026-11-10)

Scratch probes `k1/c/C1.v` ... `C7.v` of the scratchpad (not in the repository; `run.sh` there compiles one
against the `.vo` files; C1 185 s, the others 14 to 90 s, 1.7 GB; none binds the environment by
`Eval vm_compute`). `rest2 := mvp_elab_env typing_environment.(declarations)`,
`md2 := mvp_elab_block (lookup_global rest2) kn typing_block`; the gate functions are the committed ones.
Inputs: `mvp_orc_none`; an UNTRUSTED oracle accepting every pair (`orc_all`); and, once, the real one (last
item). "What-if" lines replace the conversion argument of the gate by an unsound comparison up to a
normaliser, only to find which missing step a line needs: they are not checks.

**Conjuncts** (shape / block / params / fields / copies_valid / order / copy_sorts / copy / deps / indexed):
`false true true false false false true false false false`, the same at `mvp_orc_none`, at `orc_all` and at
the real oracle on three pairs. Against the prototype table (section "E2 measurement on the block
elaborated by the PROTOTYPE") `copies_valid` is `false` again: K1 gives the key `primitive_typing_hyps`
back, and its copy has the invalid constructor it had before E2. The `primitive_typing_hyps` field of
`type_Prim` is no longer refused: K1 works on the real block.

**Size.** 18 constructors, 194 fields (Rel 6, Sort 5, Prod 9, Lambda 11, LetIn 12, App 13, Const 8, Ind 11,
Construct 13, Case 18, Proj 18, Fix 12, CoFix 11, Prim 10, Conv 9, Up 8, Raise 10, Lower 10). Block
parameters `H : checker_flags`, `gc : GuardChecker`; indices `Σ Γ t T`. Two keys: `ctx_inst` (arguments: a
3-binder lambda with body `typing ..`, a capture) and `primitive_typing_hyps` (arguments: the block
parameter `H`, a 4-binder lambda with LIFTED body `typing ..`, two captures).

**Every false line, by first failing subterm.** Classes: (c) container universe instance; (e) lift under a
binder; CONV a conversion step the gate does not have; SYN a site compared or inferred without conversion;
ELAB a site the elaborator leaves wrong; SHAPE a field or key shape outside the supported fragment (as
before E2, independent of lifts).

| conjunct | line | first failing subterm | class |
|---|---|---|---|
| shape | `type_Case` | 2 let-in fields | SHAPE |
| deps | `type_Case` | the same let-in fields | SHAPE |
| fields | `All_local_env (fun Γ j => lift_typing typing ..) Γ` in Rel, Sort, Const, Ind, Construct, Fix, CoFix, Prim (8 fields) | key argument: 1-binder lambda whose body is an APPLICATION mentioning the block, not the block under lifts | SHAPE |
| fields | Prod, Lambda, LetIn, App (4 fields) | the field is a β-redex: head a lambda, applied to `Σ Γ (judgment)` | SHAPE |
| fields, MEASURED at item 3 (2026-11-10) | the 8 `All_local_env` fields | key `fun Γ0 => lift_typing0 (fun t T => tUp (typing Σ Γ0 t T))`: the block is reached through the constant `lift_typing0` (then `lift_sorting`, `option_default`, `j_term`): positive only after δβι of the COPY fields | SHAPE, needs (N) + (K) + (L), decision N-A / N-B |
| fields, MEASURED at item 3 (2026-11-10) | Prod, Lambda, LetIn, App (4 fields) | `(fun Σ Γ => lift_typing0 (..)) Σ Γ (Judge None A (Some s) ..)`: normal form `prod unit (sigT t (fun s => prod (typing Σ Γ A (tSort s)) (Box ..)))` | SHAPE, needs (N) + (K) + (L), decision N-A / N-B |
| fields | `type_Case`: `case_side_conditions`, `case_branch_typing` (2) | key arguments: a 4-binder lambda with lifted body `typing` (K1 shape) AND a 2-binder lambda with lifted body `All_local_env ..` (a container of the block as key argument) | SHAPE |
| fields | `type_Fix`: `All` x3; `type_CoFix`: `All` x2 (5) | key argument is an application mentioning the block (no lambda) | SHAPE |
| fields | `type_Conv`: `convSpec0` (1) | 4-binder lifted `typing` lambda among 8 arguments, one of them a constructor term | SHAPE |
| copies_valid | `prim_array_hyps` (copy of `primitive_typing_hyps`) | a container (`All`) inside the container | SHAPE |
| order, late | `type_Proj` field 16 (the recursive premise) | `list@{big} term` against `list@{List.970} (tUp .. term)` | (c) |
| order, late | `type_Proj` field 17 (`eq_sort .. (subst_instance_sort u ..) s`) | head `subst_instance_sort : UnivSubst (tUp .. t)`, a product only after δβ; placeholder annotation `Pi Sort, Sort` kept | ELAB (R-El1) |
| order, orig lead | `type_Ind` field 10, `type_Construct` field 12, `type_Proj` field 15 (the `ctx_inst` occurrences) | an argument of type `context` (Proj: `tUp .. context`) at a domain `list (tUp (context_decl (tUp t) (tUp term)))` | CONV + (c) |
| indexed | `type_Proj`, result index | same subterm as its field 16 | (c) |
| copy (key `ctx_inst`), lead | `ctx_inst_nil` | `nil : list (context_decl (tUp t) (tUp term))` at the index type `context` | CONV |
| copy (key `ctx_inst`), lead | `ctx_inst_ass`, `ctx_inst_def` | telescope argument of `cons`: `context` against `list (context_decl (tUp t) (tUp term))` | CONV |
| copy (key `ctx_inst`), β key | `ctx_inst_ass` field 6 | β-field refused by `mvp_beta_okb`; index side `[index free; no beta; blead ok] = F F F` | not classified |
| the same, AFTER step 1c index side (2026-11-10) | `ctx_inst_ass` field 6 | index side TRUE (`mvp_blead_cvb`: the lead of the specialised constructors checked with the conversion oracle); the β-field itself is still refused by `mvp_beta_okb`: its redex has the closed constant `context` as domain annotation and `mvp_wf 0` has no `tConst` case | (c1) SYN |
| the same, AFTER step 1c (c1) (2026-11-10) | `ctx_inst_ass` field 6 | TRUE: the constants `global_env_ext`, `context` are accepted as domain annotations (`mvp_wfc`, capture mode, flag on); the key `ctx_inst` passes `mvp_container_capb_at` | closed by (c1) |
| copy (key `primitive_typing_hyps`), args | first key argument `tRel 3` | it is the block parameter `H`: no disjunct of `mvp_arg_capb` accepts a block parameter variable as key argument ("rel is not a capture") | SHAPE |
| the same, AFTER step 1b (2026-11-10) | none | TRUE: `mvp_par_arg_okb` accepts the block parameter `H` (per-key vector of `primitive_typing_hyps` is now `[false; true; true; false]`; no failing key argument for either key) | closed |
| copy leads, AFTER step 2a (2026-11-10), environment elaborated by `mvp_elab_env_b` | `ctx_inst_nil`, `ctx_inst_ass`, `ctx_inst_def`: TRUE. `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps`: still false | the whole result index: inferred `sigT prim_tag (fun t => prim_model (tUp[big > P.117] term) t)` against declared `prim_val (tUp[big > P.345] term)`; the body of `prim_val` is now `fun term => sigT prim_tag (fun t => prim_model (tUp[P.345 > P.117] #1) #0)`; equal after δ at the head of the application, one β step, and `tUp (tUp A)` against `tUp A` under a lambda inside an inductive argument | **CONV** (δ-app, β, lambda congruence, `conv_up_up`) |
| copy (key `primitive_typing_hyps`), lead | `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps` | result index `existT (fun tag => ..) ..`: `mvp_infer_cv` has no `tLambda` case; with one, the product would differ from the declared one in the binder NAME only | SYN |
| the same, AFTER step 1a (2026-11-10) | the same three | the lambda and the binder name are now accepted; first failing subterm is the third argument of `existT`: telescope entry `(fun tag => ..) tag0` (β-redex) against the inferred `prim_model ..` | **CONV-β** (one β step in the conversion oracle) |
| the same, AFTER step 1a2 (2026-11-10) | the same three | the β-redex entry is now accepted (`existT` arguments all typed); first failing subterm is the WHOLE result index: inferred `sigT@{..} prim_tag (fun t => prim_model (tUp term) t)` against the declared `prim_val (tUp term)` (an applied constant). After δ of `prim_val` and one β step the sides differ by the lambda annotations and by the lift target, because the BODY of `prim_val` in the elaborated environment is not elaborated | **ELAB-δ** (bodies of constants are left alone by `mvp_elab_gdecl`), then δ at the head of an application + β |
| copy (key `primitive_typing_hyps`), lead | `prim_array_hyps` | the same, plus `array_model (tUp term)` against `array_model (tUp (tUp term))` (stacked lifts at an argument position) | SYN + CONV |
| copy (key `primitive_typing_hyps`), β key | `prim_array_hyps` fields 2, 3 (β-fields with a lift), field 4 (`All`) | `mvp_beta_okb` refuses 2 and 3; field 4 is checked by `mvp_copy_late_fieldb` (closed inference without conversion) | not classified / SYN |
| the same, classified at step 1c (2026-11-10) | `prim_array_hyps` fields 2, 3 | the first two redex arguments (`Σ`, `Γ`) pass since (c1); the last two are open non-variable terms (`array_default term a`, `array_type term a`, `tSort ..`): no rule of `mvp_beta_argb` | (c2) SEM: needs membership of an open term under the field telescope |
| copy leads, AFTER step 2b (2026-11-10) | `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps`, `prim_array_hyps` | TRUE (flag on): `mvp_xcv`, one δβ step on `prim_val (tUp term)`, congruence under `sigT` / lambda / `prim_model` at equal instances, stacked lift; lead of the key `primitive_typing_hyps` true | closed by 2b |

Detail of the CONV lines. `context` is a constant with body `list (context_decl t term)` (`t` the type of
sorts).
(1) Orig leads: the δ step is refused by `mvp_delta_head`, which asks that the DECLARED type of the constant
be literally the sort of the comparison (the type of `context` is at another sort than the one compared);
after δ the two sides still differ by lifts at ARGUMENT positions of `list` and `context_decl`, and by the
`list` instance (class (c)). In the what-ifs these three pass only with "δ + (c)".
(2) Copy leads of `ctx_inst`: here the δ step is allowed, and the two sides then differ ONLY by lifts under
the arguments of inductives, two levels deep (stage 2 strips OUTER lifts only; the `cs_ind` congruence asks
equal instances and convertible arguments, and no step relates `X` and `tUp s s' X` under it). No class (c).
The three pass in the what-if "δ + argument lifts, exact instances".

**The two open leads, classified.** Orig lead of `type_Ind` / `type_Construct` / `type_Proj`: a missing
conversion step (δ of a constant declared at another sort) + lifts at inductive-argument positions + class
(c). Copy lead of `ctx_inst_nil/ass/def`: lifts at inductive-argument positions after an allowed δ; no class
(c), no class (e).

**Class (e)** (lift under a binder) is the first failing subterm of NO line, and a what-if that also erases
lifts under binders changes nothing. No design is written for it.

**What-if table** (conversion replaced by equality after the named normalisation; unsound, diagnosis only):

| variant | orig lead false | result index false | copy lead false | late `type_Proj` 16 / 17 |
|---|---|---|---|---|
| actual gate | Ind, Construct, Proj | Proj | nil, ass, def, 4 prim | F / F |
| (c): instances and sorts erased, argument lifts stripped | Ind, Construct, Proj | none | the same 7 | T / F |
| δ + argument lifts (exact instances) | Ind, Construct, Proj | Proj | 4 prim | F / F |
| δ + β | as δ | as δ | as δ | F / F |
| δ + (c), δ + β + (c), and with lifts under binders erased | none | none | 4 prim | T / F |

**If class (c) alone were solved.** Constructors with no false line today: `type_Up`, `type_Raise`,
`type_Lower` (3 of 18). Field-level false lines: 20 refused fields (14
constructors), 2 let-in fields (`type_Case`), 3 occurrence fields with a false orig lead (Ind 10, Construct
12, Proj 15), 2 late fields (Proj 16, 17), 1 occurrence field whose key fails (Prim 9): 28 lines for 194 fields.
Class (c) alone: +0 constructors, +1 field (`type_Proj` 16), and the result index of `type_Proj`, so the
whole `indexed` conjunct becomes `true`. No other conjunct moves. With (c) AND δ at any sort AND lifts at
argument positions: also the 3 orig-lead fields and the 3 copy leads of `ctx_inst`; `type_Proj` is then
blocked only by field 17 (ELAB), the key `ctx_inst` only by its β key, and the key `primitive_typing_hyps`
by its first argument, the lambda case, the stacked argument lifts and its β key. The 20 refused fields and
`type_Case` are untouched by any of this: they are the pre-E2 shape gaps.

**One run of the real oracle.** The elaborated block emits 517 lifts, 36 distinct pairs;
`global_constraints typing_environment` has 4548 constraints. `mvp_orc_memo` on these constraints with the
first 3 distinct pairs: the real checker (`leq0_universe_check`) accepts the 3 (`[true; true; true]`, 222 s
under `vm_compute`, graph construction included and not separated), and the ten conjuncts at that oracle are
the vector above. The 36-pair run was not done (minutes per pair if the cost is per query; not measured).
Nothing here says the block passes `mvp_env_okb_u`: it does not.

**Verification (stage 4).** `make -k -j16` of the whole `setmodel` directory: exit 0. `Print Assumptions` of
the nine public theorems: identical to stage 3 (the elaborator is not in their dependency cone). Full chain
outside `setmodel` (`fullchain_g7.sh`), run once after stages 3 and 4: `make -k -j16` in `utils`, `common`,
`pcuic`, `template`, `export`, `safechecker`, `setmodel`, `pipeline` all exit 0, and in each of them there
was NOTHING to rebuild (stages 3 and 4 touch `setmodel` only, already rebuilt above; no file of `pipeline`
was recompiled, so this run shows that nothing outside is stale, not that it was recompiled against the new
`.vo` files). `tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass;
`tools/test-nested-positivity.py` fails on its last check as before ("expected 15 PCUIC typing
constructors, found 18", the stale count, typing constructors 0 to 17 pass). No `Admitted`, `admit`, `Axiom`, new
`Parameter` or fuel. No file of the gate was touched at this stage, so no verdict can have moved.

### Gate gaps after E2, step 1a DONE (2026-11-10): lambda arm of `mvp_infer_cv`, comparison insensitive to binder names

First of the small gate gaps (option (d) of the previous RESUME HERE). Two additions, both guarded by a
new MODE FLAG of the external inputs.

**The flag.** The class `mvp_orc` (`NestedMvpInfer.v`) has a third field `mvp_extb : bool`. It is `false`
in `mvp_orc_none` and `true` in `mvp_orc_check` / `mvp_orc_memo`; `mvp_orc_base orc` is `orc` with the flag
off. It is not an oracle: every check it guards is sound for both values (the soundness proofs never read
it). Its only role is to keep the gate at `mvp_orc_none`, hence `mvp_env_okb` and the closed and capture
disjuncts of `mvp_env_okb_x`, LITERALLY unchanged, so that `mvp_env_okb_x` keeps its `old || new` form and
every `_none` lemma keeps its statement. `mvp_up_le o1 o2` is now the conjunction (lifts of `o1` accepted
by `o2`) /\ (flag of `o1` implies flag of `o2`); `mvp_up_base_le : mvp_up_le (mvp_orc_base orc) orc`,
`mvp_up_base_sound`. Alternative NOT taken: unconditional arms (same trust; it would widen `mvp_env_okb`
itself and break the `_none` equalities). Gate-level monotonicity in the flag (gate at `mvp_orc_base orc`
implies gate at `orc`) is NOT proved; only the component lemmas below are. To report to the coordinator as
a design choice made (it narrows nothing).

**Lambda arm** (`NestedMvpConv.v`, `mvp_infer_cv`): `tLambda na s1 s2 A B b`, when `mvp_extb` and
`relevance_of_sort s1 == binder_relevance na`: `A` must infer to exactly `tSort s1`, `B` to exactly
`tSort s2` and `b` to a type compared with `B` by `mvp_cmp_cv` at `s2`, the last two under
`Γ ,, vass na s1 A`; the answer is `tProd na s1 s2 A B`. Sound by `type_Lambda` (new bullet of
`mvp_infer_cv_sound`). `mvp_infer_cv_e1` (pre-E2 text) is unchanged; `mvp_infer_cv_none` (statement and
proof unchanged) still says that at `mvp_orc_none` the function is `mvp_infer_cv_e1`, so the old text is
kept by name; `mvp_infer_cv_up_mono` (new): an answer at `o1` is the answer at `o2` when `mvp_up_le o1 o2`,
in particular from `mvp_orc_base orc` to `orc` (old -> new).

**Comparison insensitive to binder names.** `mvp_alpha_eqb X Y` (`NestedMvpConv.v`): syntactic equality, or
two products / two lambdas with equal sort annotations, equal binder RELEVANCE and related components
(names ignored; nothing else is related: no application, no inductive argument). New oracle disjunct
`mvp_cv_alpha Γ s T B := mvp_extb && mvp_alpha_eqb T B && mvp_check_app lk oki Γ T (tSort s)` (the inferred
side must itself be typed at the comparison sort by the plain checker), and
`mvp_cv_ext := mvp_cv_cong || mvp_cv_table mvp_tbl || mvp_cv_lift || mvp_cv_alpha`. Previous text kept as
`mvp_cv_ext_s2`, lemma `mvp_cv_ext_of_s2` (old -> new), `mvp_cv_ext_of_s1` kept, `mvp_cv_ext_none`
statement unchanged. Soundness `mvp_cv_alpha_sound`: `mvp_alpha_eq` gives
`PCUICEquality.eq_term empty_global_env Σ T B`, then `PCUICAlphaCase.alpha_convSpec0_closed` and
`type_Conv`. Restriction (decidable): relevance and both sort annotations equal, and `T : tSort s` checked.

**Compiled targets.** `mvp_compile`, `mvp_keys`, `mvp_key_caps` take no external-input argument at all, so
the compiled target of any block cannot depend on the flag; nothing to prove.

**Tests** (`ModelNestedEnvTests.v`, end of the module): `lam_verdicts env md` = (closed gate, capture gate at
`mvp_orc_none`, capture gate at `mvp_orc_base up_orc`, capture gate at `up_orc`, `mvp_env_okb`,
`mvp_env_okb_x` at `up_orc`) on `lam_idx_block i` (`T : (nat -> nat) -> Type0 := leaf : T f | node (u : list
U) : T i`). `lam_ctrl_unchanged` (constant at the index: six `true`), `lam_accepted` (lambda with the
declared binder, lambda with a NAMED binder, `fun x => S x`: each `(false, false, false, true, false, true)`),
`lam_rejected` (body of another type, irrelevant binder, wrong codomain sort annotation, function of another
type: all `false`), `lam_alpha_oracle` (the oracle alone: flag on `true`, flag off `false`, relevance
mismatch `false`, other codomain `false`, under a binder `true`).

**Real block after 1a (probes `k1/c/C1.v`, `D3.v` = P-lines of `C4.v`, at `orc_all` with the flag on).** The
ten conjuncts are unchanged: `false true true false false false true false false false`. Per-key vectors
unchanged (`ctx_inst [false; true; true; false]`, `primitive_typing_hyps [false; true; false; false]`). The
copy leads of `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps` are STILL false, but their first failing
subterm MOVED: the lambda `fun tag => ..` (second argument of `existT`) is now inferred and accepted against
its telescope entry; the failure is now the THIRD argument of `existT` (`construct prim_model ..`), whose
telescope entry after substitution is the β-redex `(fun tag => prim_model term tag) primInt`
(`tApp .. (tLambda ..) a`) while the inferred type is `prim_model ..` (probe: "TELESCOPE ARG MISMATCH:
construct prim_model; delta: DIFF; delta+beta: EQ; first diff raw: HEADS ind prim_model / app"). So these
three leads need ONE β step in the conversion oracle (class CONV-β, new line of the table), nothing else
according to the what-if. `prim_array_hyps` lead: unchanged diagnosis (argument of `array_model`, lift on
inferred against lift on declared, i.e. the stacked lifts; plus the same β step).
Key `primitive_typing_hyps` measured (probe `D2.v`): instance `[]`, 2 captures (types `context`,
`global_env_ext`), first argument `tRel 3` at container parameter type `checker_flags` (closed), i.e.
`tRel (#|caps| + 1)` = block parameter `H` (`md.(ind_params)` innermost first: `gc` is 0, `H` is 1).

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0, see the commit
message for the run); `Print Assumptions` of the nine public theorems and of `checked_model_x`; no
`Admitted`, `admit`, `Axiom`, new `Parameter` or fuel in the diff; statements of the public theorems
untouched (`NestedEnvConsistency.v` is not in the diff).

### Gate gaps after E2, step 1a2 DONE (2026-11-10): one β step in the conversion oracle

**What was added** (`NestedMvpConv.v`). A fifth disjunct of the conversion oracle:
```
mvp_cv_beta Γ s T B := mvp_extb &&
  match B with
  | tApp na sA sB A Bc (tLambda _ _ _ _ _ body) a =>
      (T == body {0 := a}) && (Bc {0 := a} == tSort s) && mvp_check_app lk oki (Γ ,, vass na sA A) body Bc
  | _ => false end
mvp_cv_ext := mvp_cv_cong || mvp_cv_table mvp_tbl || mvp_cv_lift || mvp_cv_alpha || mvp_cv_beta
```
`B` (the expected type) is a β-redex whose reduct is syntactically the inferred type `T`. The annotations
of the LAMBDA are not read (on the real block its binder name differs from the one of the application
node); the body is re-checked under the binder of the node. Sound (`mvp_cv_beta_sound`) by
`PCUICAlphaAdmissible.inversion_tApp` on the typing of `B`, `mvp_check_app_sound` for the body, then
`type_Conv` with `conv_Sym (conv_beta ..)`. Guarded by the mode flag `mvp_extb` (off in `mvp_orc_none`), so
`mvp_env_okb` is unchanged; `mvp_cv_ext_none` keeps its statement. Previous oracle kept as `mvp_cv_ext_s3`
with `mvp_cv_ext_of_s3` (old -> new) and `mvp_cv_ext_s3_sound`. Restriction (decidable, documented here):
exactly one redex at the HEAD of the expected type, reduct syntactically equal to the inferred type, the
redex on the expected side only. No compiled target changes (`mvp_compile` has no external input).

**Tests** (`ModelNestedEnvTests.v`, end of the module): `beta_redex`, `beta_idx_block` (index binder type
`(fun _ : nat => nat) 0`), `beta_ctrl_unchanged` (all six verdicts true), `beta_accepted` (named and
anonymous lambda binder: `(false, false, false, true, false, true)`, i.e. accepted only with the flag on),
`beta_rejected` (index of another type), `beta_oracle` (`(on, flag off, not the reduct, body not at the
codomain, other sort) = (true, false, false, false, false)`).

**Measured on the real block after 1a2** (probes `C1`, `D3`, `D5`, `D7` of the scratchpad, at `orc_all` with
the flag on). Ten conjuncts unchanged `[false; true; true; false; false; false; true; false; false; false]`;
per-key vectors unchanged. The oracle now accepts the pair of the fourth `existT` argument of
`prim_int/float/string_hyps` (the β step works there). These three leads fail one level up: the whole
result index infers `sigT@{0, max(0,PCUICPrimitive.76,MSetInterface.28)} prim_tag (fun t : prim_tag =>
prim_model (tUp[big > PCUICPrimitive.117] term) t)` while the index telescope declares
`tApp (tConst prim_val []) (tUp[big > PCUICPrimitive.345] term)` at sort
`Type(max(0,PCUICPrimitive.76,MSetInterface.28))`.

**FINDING: bodies of constants are not elaborated.** `mvp_elab_gdecl` (`NestedMvpElab.v`) elaborates the
TYPE of a constant and leaves its BODY alone ("the checks of the gate read the types of constants only").
That comment is no longer true: `mvp_delta_head` reads the body. Measured in `rest2`:
- `prim_val : forall term : Type(P.345), Type(max(0,P.76,MSet.28))` has body `fun term => sigT prim_tag
  (fun t => prim_model term t)` with PLACEHOLDER lambda annotations (`Type0; Type0`, codomain `Type0`) and
  passes `term : Type(P.345)` at the parameter of `prim_model` of type `Type(P.117)` without a lift;
- `context : Type(max(0,BasicAst.191,790,791))` has body `list@{..} (context_decl t term)` without lifts,
  while the copy lead of `ctx_inst_nil` infers `list@{..} (context_decl (tUp[Type(max(0,Universes.2081)) >
  Type(790)] t) (tUp[big > Type(791)] term))` (same instance of `list` on both sides).
In the calculus with explicit lifts such a body is not well typed (`context_decl t term` puts
`t : Type(max(0,2081))` at a parameter of type `Type(790)`), so NO sound conversion step can relate the
inferred side to the δ-unfolded body: the item "lifts at inductive-argument positions under `cs_ind`" of the
previous plan is the wrong fix for the copy leads of `ctx_inst_nil/ass/def`. The fix is in the UNTRUSTED
elaborator: elaborate the bodies of constants (lifts and annotations, against the elaborated type). After
that, plain δ (`cs_delta_r`, already generated by `mvp_cong_gen`) should close the three `ctx_inst` leads,
and δ at the head of an application followed by the β step the three prim leads (that composite step, δ
under `tApp` then β, does not exist yet: `mvp_delta_head` only unfolds a bare `tConst`). Note also that
`mvp_env_okb` skips `ConstantDecl` entries: constants are typed by the hypothesis `wf Σ` of the theorems,
not by the gate, so an environment with unelaborated bodies cannot satisfy that hypothesis anyway.

**Step 1c classified** (probe `D6.v`, β fields per container constructor: per redex argument
`[nonprop sB; nonprop sB'; A == A'; mvp_wf 0 A; x is a variable whose doms entry is A]`):
- `ctx_inst_ass` field 6 = `(fun Γ _ _ => ..) #6 #2 #3`: arguments 2 and 3 pass; argument 1 (domain
  `context`, variable `#6` whose `doms` entry is `context`) fails ONLY `mvp_wf 0 A`: the domain is a
  CONSTANT (`tConst context []`) and `mvp_wf` has no `tConst` case (it accepts `tRel`, `tSort`, `tProd`,
  `tInd`).
- `prim_array_hyps` fields 2 and 3 = `(fun Σ Γ _ _ => ..) #c #c x y`: the first two arguments fail only
  `mvp_wf 0` on the constant domains `global_env_ext`, `context`; the last two arguments are NOT variables
  (`array_type (tUp term) #1`, `tSort (..)`, `array_default ..`): `xok` is constantly false, so a
  non-variable argument of a β-field redex is refused.
So (c) splits in (c1) a closed constant as domain annotation of a β-field redex (semantic side: `mvp_wf_wfm`
gives `wfm (fun _ => true) 0 A`, and `wfm` does have a `tConst` case, so the natural fix is a wider
closedness test at the sites `mvp_beta_okb (mvp_wf 0) ..`: `NestedMvpTarget.v` `mvp_beta_fieldb`,
`ModelNestedTauCorr.v` l.286/323/359-373/455, `ModelNestedTauCert.v` l.116, `ModelNestedMvpCorr.v` l.388,
`ModelNestedIndexedRealization.v` l.97, `ModelGenericBlockRealization.v` l.1190, and the typing side in
`NestedMvpCtorTyping.v` l.2192-2290, 2975) and (c2) non-variable arguments of the redex (`xok`), which is a
new accepted shape.

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0) with the tests;
`Print Assumptions` of the nine public theorems and of `checked_model_x` (60 names each: 27 `Z.*` and the
primitive Int63 / Float / String axioms); no forbidden construct in the diff; `NestedEnvConsistency.v` not
in the diff.

### Gate gaps after E2, step 1b DONE (2026-11-10): a block parameter variable as key argument

**What was refused.** The first key argument of `primitive_typing_hyps` in `type_Prim` is the block
parameter `H : checker_flags` (`tRel 3` over two captures: `tRel (#|caps| + 1)`). No disjunct of
`mvp_arg_capb` accepted a variable that is a block parameter and not a capture.

**Check added (`NestedMvpTarget.v`).** `mvp_par_arg_okb ue D md caps ui a p`, the new LAST disjunct of
`mvp_arg_capb`, with `T := subst_instance ui p.(decl_type)`:
`mvp_extb` (the mode flag of step 1a) and `a = tRel j` with `#|caps| <= j`,
`nth_error md.(ind_params) (j - #|caps|) = Some d`, `d.(decl_type) == T` (SYNTACTIC equality with the type
of the container parameter at the key instance), `closedn 0 T`, `mvp_ufreeb ue T`, and `T` inferable by
`mvp_infer` in the empty context. All conditions are decidable. Restriction, documented: the type of the
container parameter must be closed (it may not depend on earlier container parameters), universe-free in
the sense of `mvp_ufreeb`, and literally the declared type of the block parameter; no conversion there.
Inversion `mvp_par_arg_okb_inv`. Previous text kept as `mvp_arg_e2s4_capb` with
`mvp_arg_capb_of_e2s4` (old -> new); `mvp_arg_capb_of_e2s2` goes through it; `mvp_arg_capb_none` keeps its
statement (at `mvp_orc_none` the flag is off, so the gate without inputs and `mvp_env_okb` are unchanged).

**Consumers extended.** Typing: `copy_arg_src` (`NestedMvpCtorTyping.v`) has a new first case, by
`type_Rel` in `md.(ind_params) ,,, Γc` (`nth_error_app_ge`, `copy_caps_len`, `lift_closed`). Semantics:
`ModelNestedTauSource.v` has a seventh form `tau_par_arg` in `tau_arg_g`
(`a = tRel (m + i)`, `nth_error mt.(ind_params) i = Some d`, no body, type equal to the container
parameter type at the instance, `tau_free tg 0` of that type); `tau_arg_mem` proves the membership from
`tau_cap_env_pars`, `tsat_nth` on the second component of `Bs_fit` (`firstn_all2` with `Bs_length`),
`interp_closed` and `interp_closedu_instance`; `tau_args_of_capb` maps the boolean to the form (witness
`nested_binder_decl (mvp_param_binder d)`, a `vass`, so no body test is needed; block-freeness by
`tau_free_of_check`). Proof-script notes: an SProp fact needs `assert`, not the ssreflect
`have h : T.`; `tau_lamn_arg` is no longer the last disjunct (`right; ..; right; left`).
`mvp_compile`, `mvp_keys`, `mvp_key_caps` do not read the gate: compiled targets are unchanged by
construction.

**Tests (`ModelNestedEnvTests.v`, end of the module).** Container
`nbox (n : nat) (A : Type0) := mk : A -> nbox n A` (`nbox_block`, `nbox_env`). With the six verdicts of
`lam_verdicts` (closed gate, capture gate at `mvp_orc_none`, at `mvp_orc_base up_orc`, at `up_orc`,
`mvp_env_okb`, `mvp_env_okb_x` at `up_orc`): `par_ctrl_unchanged` (closed key argument `nbox 0 (Tree n)`:
all true, as before), `par_accepted` (`Tree (n : nat) := leaf | node (h : nbox n (Tree n))` and the two
variants with two parameters: `(false, false, false, true, false, true)`), `par_rejected` (parameter of
another type, variable beyond the parameters: all false), `par_args_flag` (the key-argument check alone
at the three inputs: `[false]`, `[false]`, `[true]`, and `[true]` for the closed control without inputs).

**Measured on the real block** (probes `C1`, `D3` at the accepting oracle with the flag on): the per-key
vector (lead cv / index cv / args / container) of `primitive_typing_hyps` is now
`[false; true; true; false]` (was `[false; true; false; false]`); `ctx_inst` unchanged
`[false; true; true; false]`; no failing key argument for either key. The ten conjuncts are unchanged
`[false; true; true; false; false; false; true; false; false; false]` (the `copy` conjunct still fails on
the seven copy leads and on the β keys). False copy leads: the same seven.

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0) with the tests;
`Print Assumptions` of the nine public theorems and of `checked_model_x` (60 names each: 27 `Z.*` and the
primitive Int63 / Float / String axioms); no forbidden construct in the diff; `NestedEnvConsistency.v` not
in the diff.

### Gate gaps after E2, step 2a DONE (2026-11-10): the elaborator elaborates the bodies of constants

**Why.** Step 1a2 found that `mvp_elab_env` elaborates the TYPE of a constant and leaves its BODY alone
(`context := list (context_decl t term)` without lifts, `prim_val` with placeholder annotations). Such a
body is not well typed in the calculus with explicit lifts, so no sound conversion step can relate an
inferred type (with lifts) to the unfolded body.

**Added (`NestedMvpElab.v`, untrusted pass, no gate change).** `mvp_elab_body lk ty b` (the body
elaborated in the empty context by `mvp_elab_tm`, then coerced to the elaborated type by
`mvp_elab_coerce`), `mvp_elab_gdecl_b`, `mvp_elab_env_b` (the stage 4 pass with bodies; `mvp_elab_env` is
kept unchanged under its name), `mvp_gdecl_ups_b` / `mvp_env_ups_b` (the lifts of an environment, bodies
included: candidate pairs of the oracle), `mvp_gdecl_nobody` / `mvp_env_nobody` (projection used to compare
the two passes), and the pin facts `mvp_elab_gdecl_b_pin`, `mvp_elab_env_b_pin`, `mvp_elab_env_b_names`,
`mvp_elab_env_b_pinb` (the output is the input up to annotations and lifts). The trust story is the one of
stage 4: the pass is not trusted; the theorems are about the environment it outputs, and the pin relates
that environment to the source.

**Tests (`NestedMvpElabTests.v`).** `el_cb_lift` (a constant `Type1 := nat` gets `tUp Type0 Type1 nat`
with the new pass and is untouched by the old one; a body at the declared sort is unchanged; the lift is
pushed under the binder of a lambda body), `el_cb_facts` (pin, lifts counted with and without bodies,
idempotence, agreement of the two passes outside the bodies, and that they differ), `el_typing_bodies`
(the environment of the native typing block: pin true, same types as the stage 4 pass, 2515 lifts in the
types and 7808 with the bodies, none from a sort to itself, idempotent). Measured separately: 891
declarations, 768 constants with a body, 260 distinct pairs with the bodies (36 in the block), about 6 s
and 1.2 GB for one traversal.

**Measured on the real block over `mvp_elab_env_b`** (probe directory `k1/b` of the scratchpad: the same
probes with `rest2 := mvp_elab_env_b ..`; accepting oracle, flag on). Ten conjuncts unchanged
`[false; true; true; false; false; false; true; false; false; false]`. Per-key vectors (lead cv / index cv
/ args / container): `ctx_inst [true; true; true; false]` (lead was false), `primitive_typing_hyps
[false; true; true; false]`. False copy leads: `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps`,
`prim_array_hyps` (the three `ctx_inst_*` leads are TRUE: plain δ of `context` now closes them). Orig
leads false: `type_Ind`, `type_Construct`, `type_Proj`; result index false: `type_Proj`; late fields
false: `type_Proj` 16, 17 (unchanged). Why-lines of the three scalar prim leads: equal after "delta + beta
+ lifts under binders": see the new table row. `prim_array_hyps`: an inner `existT` argument is untyped
(`array_model (tUp term)` against `array_model (tUp (tUp term))`, stacked lifts at an argument position),
then the same as the scalar ones. β key of `ctx_inst`: unchanged (`mvp_beta_okb` false on field 6 of
`ctx_inst_ass`, class (c1); index side `[index free; no beta; blead ok] = F F F`, `mvp_blead_okb` being a
syntactic lead check without conversion oracle).

**What the prim leads need next (design, not implemented).** The trace language of `mvp_conv_trb`
(`cs_delta_l`, `cs_delta_r`, `cs_ind`, `cs_app`) lacks: (i) δ of the head constant of an application
followed by β (`conv_App` with `conv_delta` on the function, at the product type of the constant, then
`conv_beta`, then `conv_Trans`); (ii) a congruence under a lambda (`conv_Lambda`), needed because the
difference sits in the body of the family argument of `sigT`; (iii) `tUp s1 s2 (tUp s0 s1 A)` against
`tUp s0 s2 A` (`conv_up_up`), at an argument of an inductive (`cs_ind` already recurses into arguments
with equal instances: nothing here relates distinct instances). Each is a new constructor of `mvp_cstep`
checked by `mvp_conv_stepb`, with a case in `mvp_conv_trb_sound` and in the untrusted generator
`mvp_cong_gen`; the checker stays syntactic and fuel-free (the trace is the recursion argument).

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0) with the tests;
`Print Assumptions` of the nine public theorems and of `checked_model_x` (60 names each: 27 `Z.*` and the
primitive Int63 / Float / String axioms); no forbidden construct in the diff; `NestedEnvConsistency.v` not
in the diff; no gate definition touched (only `NestedMvpElab.v` and its tests).

### Gate gaps after E2, step 1c (index side) DONE (2026-11-10): the lead check of an indexed β key uses the conversion oracle

**Why.** Step 1c classified the β keys in three parts: (c1) a closed constant as domain annotation of a
β-field redex, (c2) non-variable redex arguments, (c-idx) the index side. For a container with indices and
a β-field, `mvp_beta_idx_okb` demanded `mvp_blead_okb`: the lead of every specialised constructor compared
SYNTACTICALLY (`mvp_lead_ctorb_at_app`, closed inference without conversion). The copy leads got the
trace-checked comparison in E1 (`mvp_copy_lead_cvb`); the β keys had not. On the real block the key
`ctx_inst` failed there (`[index free; no beta; blead ok] = F F F`).

**Added (`NestedMvpTarget.v`, Section `BetaChecks`).**
- `mvp_blead_cvb k cmd`: the same statement as `mvp_blead_okb` with
  `mvp_lead_ctorb_at_g (mvp_lead_cvic (mvp_copy_cv Σ) Σ)` in place of `mvp_lead_ctorb_at_app` (the lead of
  each specialised constructor, inferred with the conversion oracle of the copies).
- `mvp_beta_idx_okb fd k cmd := index free || no β-field || match fd with Some _ => mvp_blead_okb k cmd ||
  mvp_extb && mvp_blead_cvb k cmd | None => false end`. The previous text is kept as
  `mvp_beta_idx_okb_e2`, with `mvp_beta_idx_okb_of_e2` (old -> new) and `mvp_beta_idx_okb_none_e2` (equal
  at `mvp_orc_none`, where the flag is off). The new disjunct lives in capture mode only (`Some _`) and
  behind `mvp_extb`: `mvp_env_okb` and every `_none` statement are unchanged.
- Soundness (`NestedMvpCtorTyping.v`, the two G7c-2b consumers): both disjuncts are brought to
  `mvp_lead_ctorb_at_g (mvp_lead_cvic ..)` (the syntactic one through `mvp_lead_ctorb_at_cv_of_app`), then
  `mvp_lead_ctorb_at_g_spec` as before. Nothing on the semantic side changes: the consumers only use the
  typing consequence of the lead check.
- Compiled targets: `mvp_compile` takes no external input, so the targets of previously accepted blocks
  are literally the same terms.

**Restriction (decidable).** None new: the disjunct is a boolean (`forallb` over the constructors of the
container, each a trace-checked inference).

**Tests (`ModelNestedEnvTests.v`).** Container `pallc ix` (= `pall` with index binder `ix`), block
`ptree_idx_in pallc_name` (a β-redex field through an indexed container). `bidx_env_ok`,
`bidx_ctrl_unchanged` (`pall` and `pallc` with the syntactic binder `nat` keep
`(false, true, true, true, true, true)`), `bidx_accepted` (index binder `cva_natalias`, a constant
unfolding to `nat`: `(false, false, false, true, false, true)`, i.e. accepted by the capture gate with the
flag on and by `mvp_env_okb_x`, refused by everything else), `bidx_rejected` (index binder `list nat`: all
false), `bidx_parts_flag` (the index side alone at no inputs / flag off / flag on / closed mode:
`[true; true; true; false]` for `pall`, `[false; false; true; false]` for the alias, all false for the
neighbour).

**Measured on the real block** (probe `k1/b/E3.v`, accepting oracle, flag on, over `mvp_elab_env_b`):
`[index free; no beta; blead; blead cv; idx okb; beta key; container at]` is
`ctx_inst [F; F; F; T; T; F; F]` and `primitive_typing_hyps [F; F; F; F; F; F; F]`. So the index side of
`ctx_inst` is now TRUE; its β key is still false by (c1) alone (field 6 of `ctx_inst_ass`). For
`primitive_typing_hyps` the index side fails like its copy leads (step 2b). Ten conjuncts unchanged
`[false; true; true; false; false; false; true; false; false; false]`.

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0; `NestedMvpTarget.v`
and everything after it recompiled); `Print Assumptions` of the nine public theorems and of
`checked_model_x` (60 names each: 27 `Z.*` and the primitive Int63 / Float / String axioms); no forbidden
construct in the diff; `NestedEnvConsistency.v` not in the diff.

### Gate gaps after E2, step 1c (c1) DONE (2026-11-10): a closed constant as domain annotation of a β-field redex

**Gap.** Field 6 of `ctx_inst_ass` is, after the substitution of the key argument, the redex
`(fun (Σ : global_env_ext) (Γ : context) (t T : term) => typing ..) Σ Γ t T`. Its first two domain
annotations are the constants `global_env_ext` and `context`. The test of a domain annotation was
`mvp_wf 0` (`NestedMvpCompile.v`: `tRel` below the bound, `tSort`, `tProd`, `tInd`), which has no `tConst`
case, so `mvp_beta_okb` refused the field. Nothing else failed in this field (probe `D6.v`).

**Why it is harmless.** `mvp_wf k` is only a functor-free sufficient condition for
`wfm (fun _ => true) k` (`ModelInterp.v`), and `wfm P k (tConst c _) = P c`. The semantic side
(`ModelNestedTauCorr.v`) uses the test only through `-> wfm (fun _ => true) 0 _` (then `interp_closed`), and
the typing side (`copy_beta_args_all`, `copy_beta_clam_typed` in `NestedMvpCtorTyping.v`) does not use it at
all. That the constant is declared and is a type is checked elsewhere (the inference of the key argument
and of the copy fields): an undeclared constant is refused, see the tests.

**What was added.**
- `NestedMvpTarget.v`, section `BetaChecks`: `mvp_wfc k t` (= `mvp_wf` plus `tConst _ _ => true`),
  `mvp_wfc_of_wf`; `mvp_beta_aok fd := match fd with Some _ => if mvp_extb then mvp_wfc 0 else mvp_wf 0
  | None => mvp_wf 0 end` with `mvp_beta_aok_of_wf` and `mvp_beta_aok_wfc`. `mvp_beta_fieldb` now calls
  `mvp_beta_okb (mvp_beta_aok fd) ..`; the previous text is kept as `mvp_beta_fieldb_e2`, with
  `mvp_beta_fieldb_of_e2` (old -> new, through the new monotonicity lemmas `mvp_beta_argsb_aok_mono`,
  `mvp_beta_okb_aok_mono`) and `mvp_beta_fieldb_none_e2` (equal at `mvp_orc_none`). So the wider test lives
  in capture mode (`Some _`) and behind the flag only: closed mode, `mvp_env_okb` and every `_none`
  statement are unchanged.
- `ModelNestedTauCorr.v`: `mvp_wfc_wfm : mvp_wfc k t -> wfm (fun _ => true) k t` (same proof as
  `GR.mvp_wf_wfm`); `tau_ifield_certb`, `tau_fd_inv`, `tau_spec_beta` are stated with `mvp_wfc 0` instead
  of `mvp_wf 0` (weaker hypothesis, same conclusions). `ModelNestedTauCert.v`: `tau_copy_ifield_certb`
  likewise, obtained from `mvp_beta_fieldb_some` and `mvp_beta_okb_aok_mono` with `mvp_beta_aok_wfc`.
- `NestedMvpCtorTyping.v`: `copy_beta_args_all` and `copy_beta_clam_typed` are generalised over the test
  (implicit argument `aok`), their proofs unchanged.
- Statement changes of INTERNAL lemmas (none public): `mvp_beta_fieldb_some` concludes
  `mvp_beta_okb (mvp_beta_aok fd) ..`; `mvp_beta_fieldb_eq1` and `mvp_beta_fieldsb_eq1` (equality with the
  pre-G7c-3 single-argument check) are now stated at `fd = None` only, which is the only case their one
  caller `mvp_beta_fieldsb_closed1` uses. `mvp_beta_fieldb_some_old`, `mvp_beta_fieldb_of_s2` and the
  closed-gate files (`ModelNestedMvpCorr.v`, `ModelNestedIndexedRealization.v`,
  `ModelGenericBlockRealization.v`) keep their statements.
- Compiled targets: `mvp_compile` takes no external input, so the targets of previously accepted blocks are
  literally the same terms.

**Restriction (decidable).** None new. `mvp_wfc` accepts a constant with any universe instance as domain
annotation; the domain must still be syntactically the domain of the lambda and each redex argument a
variable bound by an earlier field whose type is syntactically that domain.

**Tests (`ModelNestedEnvTests.v`).** Container `pboxc D (P : D -> Type0) := pb (n : D) (p : P n)` and
`Tree := leaf | node (b : pboxc D (fun _ : D => Tree))` (`ptreec_block D`). `bdom_ctrl_unchanged` (`pbox`
and `D := nat` keep `(false, true, true, true, true, true)`, container check `[true; true; true]` at no
inputs / flag off / flag on), `bdom_accepted` (`D := cva_natalias`, a constant with body, and
`D := cva_natax`, a constant without body: `(false, false, false, true, false, true)` and
`[false; false; true]`), `bdom_rejected` (an undeclared constant, and a domain that is itself a β-redex:
all false).

**Measured on the real block** (over `mvp_elab_env_b`, accepting oracle, flag on; `C1.v` recompiled, then
`E3.v`): per-key vector (lead / indices / args / container-at) `ctx_inst [true; true; true; true]`,
`primitive_typing_hyps [false; true; true; false]`; `E3`
`[index free; no beta; blead; blead cv; idx okb; beta key; container at]` =
`ctx_inst [F; F; F; T; T; T; T]`, `primitive_typing_hyps` all F. THE KEY `ctx_inst` NOW PASSES ITS WHOLE
CONTAINER CHECK. Ten conjuncts unchanged
`[false; true; true; false; false; false; true; false; false; false]` (at no inputs and at the accepting
oracle): the copy conjunct needs both keys.

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0; `NestedMvpTarget.v`
and everything after it recompiled, then the tests file alone); `Print Assumptions` of the nine public
theorems and of `checked_model_x` (60 names each: 27 `Z.*` and the primitive Int63 / Float / String
axioms); no forbidden construct in the diff; `NestedEnvConsistency.v` not in the diff.

**(c2), classified, NOT done: the redex arguments of `prim_array_hyps` fields 2 and 3.** After the
substitution of the key these fields are `(fun Σ Γ t T => typing ..) Σ Γ x1 x2` where `Σ`, `Γ` are
parameter variables (accepted since (c1), their domains are the constants above) but `x1`, `x2` are OPEN
NON-VARIABLE terms over the earlier fields: `array_default term a` and `array_type term a` in field 3,
`array_type term a` and `tSort (.. array_universe term a ..)` in field 2 (`a` the field of type
`array_model term`). `mvp_beta_argb` accepts a variable whose field type is syntactically the domain, or
a term accepted by the hook `xok`. That hook is instantiated by `fun _ _ => false` at every call site of
the development (the `mvp_xokb` named in the comment of `NestedMvpCompile.v` was never written), and its
semantic obligation in `GR.interp_mvp_beta`
(`hxok : forall γ x A, xok x A -> interp g v γ x ∈ interp g v γ A`) is quantified over EVERY valuation, so
it can only be discharged for closed terms. Accepting an open argument needs (1) `interp_mvp_beta`
restated over the valuations that satisfy the field telescope (a `tsat`-style hypothesis), and (2) a
membership proof `interp g v γ x ∈ interp g v γ A` for the open argument under such a valuation, i.e.
typing soundness of `interp` for the fragment used here (a declared constant with a body, interpreted by
`g_const` / `const_val`, applied to a type and to a field variable) AT THE POINT WHERE THE COPY IS BUILT,
where only the model of the earlier declarations is available. The closed fragment has such statements
(`ModelGlobal.v`, membership of `g_const` in its declared type); the open one, under a telescope of the
copy, is not there. This is a new semantic layer, not a small gate gap; it is left for a decision (see
the resume paragraph). Inferred from reading, not from an attempt.

### Gate gaps after E2, step 2b DONE (2026-11-10): a structural comparison with one δβ step, lambda congruence and the stacked lift

**Gap.** The copy leads of `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps`, `prim_array_hyps` (key
`primitive_typing_hyps`). Inferred result index type
`sigT prim_tag (fun t : prim_tag => prim_model (tUp[big > P.117] term) t)`; declared one
`prim_val (tUp[big > 345] term)` where `prim_val` is a constant whose declared type is literally the product
annotated on the application node and whose body is
`fun term => sigT prim_tag (fun t => prim_model (tUp[345 > P.117] #1) t)`. Relating the two needs: δ of the
head constant of an application followed by β (expected side); congruence under `sigT` and `prim_model`
(same universe instance on both sides); congruence under a lambda; and `conv_up_up`
(`tUp s' s'' (tUp s s' A)` against `tUp s s'' A`). None of the five oracles of `mvp_cv_ext` did any of the
last three, and the trace checker `mvp_conv_trb` has no step for them.

**Design taken (differs from the plan of the step 2a section).** The plan was three new trace steps. What
was written instead is a TRACE-FREE comparison, a fixpoint on the INFERRED type, so no generator, no fuel
and no change of `mvp_cstep`, of `mvp_conv_trb`, of the table `mvp_tbl` or of their soundness proofs (they
are untouched). Reason: the trace checker re-types every unchanged component with `mvp_check_app`, a new
step type would have needed a second generator and a second table format; the structural fixpoint needs
neither and its soundness has the same statement as `mvp_conv_trb_sound`.

**What was added (`NestedMvpConv.v`).**
- `mvp_cv_ext_s4` = the previous `mvp_cv_ext` (five disjuncts), kept by name; `mvp_cv_ext_of_s4` (old -> new),
  `mvp_cv_ext_s4_sound`.
- `mvp_xconv_args chk cvt args args' Δ` (Section `XArgs`): the arguments of an inductive along its
  telescope; an equal argument is CHECKED at the telescope type, a different one is compared at that
  type; a let entry is refused.
- `mvp_dbeta_head Γ Ty B`: `B = tApp na sA sB A Bc (tConst c u) a`,
  `mvp_delta_head (tProd na sA sB A Bc) (tConst c u) = Some (tLambda na' sA' sB' A' B' t)` with equal
  binder, sorts, domain and codomain, `a` checked at `A`, `Bc {0 := a} == Ty`; result `t {0 := a}`.
  `mvp_dbeta_red` = that reduct, or `B` itself.
- `mvp_xcv T Γ Ty B` (structural on `T`): `T == B`, or `T == mvp_dbeta_red Γ Ty B`, or, against that
  reduct: two `tInd` of the same inductive AT THE SAME UNIVERSE INSTANCE (instance admitted by `oki`,
  `Ty` its sort, arguments by `mvp_xconv_args`); two lambdas (binders of equal relevance, equal sorts,
  equal domain and codomain both checked, DISTINCT bodies compared under the binder, `Ty` the product of
  the lambda up to the name of its top binder, codomain checked under that name); the stacked lift
  `tUp s s'' A` against `tUp s' s'' (tUp s s' A)` (both lifts accepted by `mvp_upb`, `A` checked at
  `tSort s`, `Ty = tSort s''`).
- `mvp_cv_xcv Γ s T B := mvp_extb && mvp_xcv T Γ (tSort s) B`, sixth disjunct of `mvp_cv_ext`.
- Soundness: `mvp_dbeta_head_sound` (`conv_delta`, `conv_boundary_delta`, `inversion_tLambda`, `conv_App`,
  `conv_beta`, `conv_Trans`, `substitution0`), `mvp_xconv_args_sound`,
  `mvp_xcv_sound : mvp_xcv T Γ Ty B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  (T = B) + convSpec0 typing Σ Γ T B Ty` (`conv_Ind`; `conv_Lambda` then `conv_Conv` through `conv_Prod`
  and `type_Prod`; `conv_up_up` + `conv_Sym`), `mvp_cv_xcv_sound : mvp_cv_sound mvp_cv_xcv`;
  `mvp_cv_ext_sound` goes through `mvp_cv_ext_s4_sound`. `mvp_cv_ext_none` keeps its statement (the new
  disjunct is false when the flag is off), so the gate at `mvp_orc_none` and every `_none` lemma are
  unchanged; no other file of the directory needed a change.

**Restrictions (all decidable, syntactic equalities and calls of the existing checker).**
- one δβ step per node, and only on the EXPECTED side (never on the inferred type);
- the declared type of the constant, instantiated, is literally the product annotated on the application
  node; the body is a lambda with the same binder (NAME included), sorts, domain and codomain;
- inductive congruence at ONE universe instance (`u == u'`): nothing here relates two instances of an
  inductive, class (c) is untouched;
- lambda congruence only with syntactically equal domain and codomain, and with distinct bodies (equal
  bodies under binders of different names are left to the alpha oracle of step 1a);
- the comparison type of a lambda is its product up to the NAME of the top binder only;
- the stacked lift only in the direction inferred `tUp s s'' A`, expected `tUp s' s'' (tUp s s' A)`.

**Tests (`ModelNestedEnvTests.v`).** `xfam : nat -> Type0 := fun _ : nat => list nat`; block `T` with one
index of type `xfam 0`, constructors of index `nil`. `xcv_env_ok`; `xcv_ctrl_unchanged` (index type
`list nat`: all six verdicts true, as before); `xcv_accepted`
(`(false, false, false, true, false, true)`: capture with the flag on and `mvp_env_okb_x` only);
`xcv_rejected` (index `0`; constant without body; body lambda with another binder name; argument not typed:
all false); `xcv_oracle` (`pbox (fun x => list nat)` against `pbox (fun x => xfam x)`: on / flag off /
other binder name of equal relevance / irrelevant binder / other domain / equal bodies under other names /
closed argument = `(true, false, true, false, false, false, true)`); `xcv_stacked_lift` (on / no lift
oracle / other base / wrong middle sort / other comparison type = `(true, false, false, false, false)`).
Previous targets: `mvp_compile` has no external-input argument, no compiled target depends on this step.

**Measured on the real block** (`mvp_elab_env_b`, accepting oracle, flag on; scratch probes `C1.v`, `F1.v`):
per-key vector (lead / indices / args / container-at) `ctx_inst [true; true; true; true]`,
`primitive_typing_hyps [true; true; true; false]`: THE LEAD OF THE KEY `primitive_typing_hyps` IS NOW TRUE.
Per copy lead `[oracle; xcv; dbeta fires; dbeta annot; dbeta arg+cod]`: `prim_int_hyps`, `prim_float_hyps`,
`prim_string_hyps`, `prim_array_hyps` all `[true; true; true; true; true]` (so `prim_array_hyps`, expected
to need a separate stage for its stacked lifts, is covered by the same comparison); with the flag off none
is accepted. The only failing part of that key is its container check, i.e. the (c2) β key of
`prim_array_hyps` fields 2, 3. Ten conjuncts unchanged
`[false; true; true; false; false; false; true; false; false; false]` (at no inputs and at the accepting
oracle).

**Verified at this step.** Whole `setmodel` directory rebuilt (`make -k -j16`, exit 0; `NestedMvpConv.v` and
everything after it recompiled, then the tests file alone); `Print Assumptions` of the nine public theorems
and of `checked_model_x` (60 names each: 27 `Z.*` and the primitive Int63 / Float / String axioms); no
forbidden construct in the diff; `NestedEnvConsistency.v` not in the diff.

### Gate gaps after E2, item 3 first sub-item (`lift_typing` fields): MEASURED, design written, STOPPED FOR A DECISION (2026-11-10)

Nothing was coded for this sub-item. This section is the design asked before coding, the measurement that
fixes the first failing subterm, and the options of the decision it needs.

**Measured (real block over `mvp_elab_env_b`; scratch probe `k1/b/G1.v`, fields and constant bodies
printed).**
- `type_Rel` field 4 (the same in Sort, Const, Ind, Construct, Fix, CoFix, Prim):
  `All_local_env (fun Γ0 : context => lift_typing0 (fun t T : term => tUp (typing Σ Γ0 t T))) Γ`.
  The key argument is a 1-binder lambda whose body is the CONSTANT `lift_typing0` applied to a 2-binder
  lambda with lifted body `typing`. First failing subterm: that application (the earlier row of the table
  said "an application mentioning the block"; it is now identified).
- `type_Prod` field 7 (the same in Lambda, LetIn, App):
  `(fun Σ Γ => lift_typing0 (fun t T => tUp (typing ..))) Σ Γ (Judge None A (Some s1) (Some (binder_relevance na)))`:
  a β-redex whose head lambda has the same body, applied to two variables and to a CONSTRUCTOR term.
- `type_Fix` fields 8, 9 (and CoFix): `All (on_def_type (fun Γ => lift_typing0 ..) Γ) mfix`,
  `All (on_def_body (fun Γ => lift_typing0 ..) (fix_context mfix) Γ) mfix`; field 11:
  `All (on_obligation (fun Γ t T => tUp (typing ..)) Γ) (guard_obligations ..)`: the key argument is a
  constant (`on_def_type`, `on_def_body`, `on_obligation`) partially applied.
- Bodies in the elaborated environment: `lift_typing0 := fun typing => lift_sorting typing (fun T s =>
  tUp (typing T (tSort s)))`; `lift_sorting := fun checking sorting j => tUp (prod (option_default term
  Type (fun tm => checking tm (j_typ j)) (j_term j) unit) (sigT t (fun s => prod (sorting (j_typ j) s)
  (Box (..)))))`; `option_default := fun A B f o b => match o with Some x => f x | None => b end` (a `tCase`
  whose return type is the variable `B`); `j_term`, `j_typ` are `tCase` on `judgment_`;
  `on_def_type := fun P Γ d => P Γ (Judge None (dtype d) (Some (dsort d)) ..)`,
  `on_def_body := fun P types Γ d => P (Γ ,,, types) (Judge (Some (dbody d)) (lift .. (dtype d)) None ..)`.

**What the shape needs (inferred from these terms, not from an attempt).** In every one of these fields
the block is reached only THROUGH CONSTANTS, so the strictly positive structure is visible only after
δ (of `lift_typing0`, `lift_sorting`, `option_default`, `j_term`, `j_typ`, `on_def_*`, `j_vass*`), β, and ι on
a `Judge ..` constructor. After that normalization:
- a β-field `lift_typing typing Σ Γ (Judge None A (Some s) r)` is
  `prod unit (sigT t (fun s => prod (typing Σ Γ A (tSort s)) (Box ..)))`;
- with `Judge (Some b) ..`, `prod (typing Σ Γ b A) (sigT ..)`;
- the key of `All_local_env` itself does NOT normalize to a positive shape (`option_default .. (j_term j)
  unit` is a stuck match on the bound `j`), but it never has to: the copy of `All_local_env` at that key
  has the fields `key Γ (j_vass_s na t s)` and `key Γ (Judge (Some b) t (Some s) ..)` (constructors
  `localenv_cons_abs`, `localenv_cons_def`, read in `common/theories/EnvironmentTyping.v`), which normalize
  as the two lines above.
  So the normalization is needed on FIELDS (of the block and of the copies), never under a key lambda.
So the sub-item is three pieces:
 (N) a normalization pass on fields, with its justification (the decision below);
 (K) a key argument that is itself a container occurrence (`prod A (sigT ..)`: the second argument of
     `prod` is `sigT ..` mentioning the block), i.e. the coordinator's "container inside a container" at a
     block field, which becomes a PREREQUISITE of this sub-item and not a later one;
 (L) a 1-binder key lambda whose body is a container occurrence (`fun s => prod (typing ..) (Box ..)`), not
     the block under lifts.
(K) and (L) are gate widenings of the usual kind (capture mode, behind the flag, `old || new`); no
decision is foreseen for them. (N) needs one.

**Decision needed for (N): where the normalization lives.**
- Option N-A, in the UNTRUSTED elaborator: `mvp_elab_block` / `mvp_elab_env_b` normalize (δβι, fixed list
  or fixed strategy) every field that reaches the block through a constant. No new trusted code and no new
  semantic layer. BUT the block that the gate accepts and that the consistency theorems speak about is
  then no longer the declared `typing` block in explicit-lift syntax: it is a block with UNFOLDED premises
  (`prod unit (sigT ..)` in place of `lift_typing typing Σ Γ j`), convertible field by field to the
  declared one but a different declaration. This changes what "the gate accepts the quoted typing block"
  means (scope), and the equivalence between the two blocks would be outside the checked statement.
- Option N-B, in the GATE, with a semantic justification: the gate computes the normal form `F'` of a field
  `F` by a fixed, fuel-free strategy (a structural pass with a bounded list of head steps certified one by
  one, as the oracle steps of 1a2 / 2b), accepts `F` when `F'` is accepted, and the model of the DECLARED
  block is obtained by transport along `interp g v γ F = interp g v γ F'`. Same trust as today, declared
  block kept. That equality is not free: `interp` reads an application by the set-theoretic `app` of a
  `lam` over `interp A`, so each β step needs `interp a ∈ interp A` for the argument, each δ step needs the
  constant reading of the prefix model, and each ι step the constructor / branch reading (`case_sel_ctor`).
  For the arguments at hand (field variables, and the open constructor term `Judge None A (Some s) ..`)
  this is THE SAME missing layer as (c2) of step 1c: membership of an open, block-free term under a
  valuation satisfying the field telescope. Candidate source: `model_sound` / `realized_sound_in`
  (`ModelSound.v`, `ModelRealizedEnvironment.v`) for the prefix environment, applied on the sub-telescope
  of the block-free fields, with typing of the argument obtained from `mvp_check_app_sound`; the gate
  restriction would be decidable (the argument and its domain mention only block-free earlier fields).
  This is the largest single piece of this line of work so far; (c2) would come out of it as a corollary.
- Not retained: treating `lift_sorting` as a "defined container" positive in its predicate arguments. It
  needs monotonicity of `interp` through the stuck match, a new fragment of the model, for no gain over
  N-B.
The same alternative (elaborator rewrite against gate + semantic layer) will come back for the let-in
fields of `type_Case` (ζ in the elaborator against let entries in the model telescopes; every telescope
check of the gate asks `is_assumption` today): inferred from reading, not measured further.

**Why stop here.** N-A and N-B differ in scope (which block is modelled) and in cost (N-B is a semantic
layer of its own); the coordinator asked to stop at a green commit in that case. Every remaining
sub-item of item 3 that was looked at depends on (N): the 8 `All_local_env` fields, the 4 β-redex fields,
the 5 `All` fields of Fix / CoFix (their key is `on_def_* (..)`, a constant), and the 2 `case_*` fields
(one key argument is `fun Σ Γ => All_local_env (lift_typing ..) Γ`). Independent of (N): `convSpec0`, and
the container inside the copy `prim_array_hyps` (whose key is blocked by (c2) anyway).

### Item 3, decision N-B TAKEN; step 0 (scratch de-risk) DONE; design note for (N) by N-B (2026-11-10)

**Decision (coordinator).** Option N-B. Rule for this and every similar choice (including the let-in fields of
`type_Case`): the untrusted elaborator may only insert lifts, as its proved pin says; anything that changes the
declared block up to conversion is done in the gate and justified semantically.

**Step 0, what was run (scratch only, nothing in the repository).** Three probes under the scratchpad `k1/b/`
(run with `./run.sh File.v`; `N0.v`, `N1.v`, `N2.v` import the probes `C1 D5 G1`):

- `N0.v`: a fueled deep δβι normalizer of fields (`whd`, `nf`), the normalized block `md2n`, and the COMMITTED gate
  on it. Result: 19 of the 20 refused fields change (all but `type_Conv` 8), NONE passes `mvp_field_okb`, the ten
  conjuncts on the normalized block are unchanged `[F;T;T;F;F;F;T;F;F;F]` (oracle all-true, flag on).
- `N1.v` (15 s): an emulation of the upstream positivity closure, which is LAZY and WEAK-HEAD
  (`PCUICPositivityReduction.positivity_step`: β, ζ, δ, ι on a relevant constructor, head congruences; no step
  under a binder or inside an argument; `cpa_up` reads through a lift, `cpa_nested` reads a container through its
  constructor fields INSTANTIATED at the arguments). With a visited stack (container, parameters, depth) ALL 20
  refused fields are positive in that sense. The only blockers it reports are let-ins: `type_Case` fields 10, 11
  (let-in fields of the block) and, inside the container `convSpec0` of `type_Conv` 8, the let-in fields
  `conv_Case` 14-17, `conv_iota_rel` 12-13, `conv_iota_irrel` 11, 12, 25, 27, 28. Nothing negative, nothing stuck.
- `N2.v` (14 s): per refused field, the shape after head normalization, classified with the committed recogniser
  `mvp_key_arg`. Notation: `whd:` needs head δβι; `Un:` n lifts to read through; `K<c>[..]` an occurrence of the
  container `c` with the classification of its parameter arguments; `Ln(..)` an n-binder lambda; `free`
  block-free; `ok` accepted today; `BLOCK` a direct occurrence of the block; `STUCK` head normal and not a type
  former.

| fields | shape after head normalization |
|---|---|
| `type_Rel` 4, `type_Sort` 3, `type_Const` 5, `type_Ind` 7, `type_Construct` 9, `type_Fix` 5, `type_CoFix` 5, `type_Prim` 5 (8 fields) | `K<All_local_env>[L1(whd:L1(U1:K<prod>[whd:STUCK(match on the bound j);K<sigT>[free;L1(K<prod>[whd:U1:BLOCK;free])]]))]` |
| `type_Prod` 7, `type_Lambda` 8, `type_App` 9 | `whd:U1:K<prod>[whd:K<unit>[];K<sigT>[free;L1(K<prod>[whd:U1:BLOCK;free])]]` |
| `type_LetIn` 9 | `whd:U1:K<prod>[whd:U1:BLOCK;K<sigT>[free;L1(K<prod>[whd:U1:BLOCK;free])]]` |
| `type_Case` 15, 16 | `K<case_side_conditions / case_branch_typing>[free;L2(U1:K<All_local_env>[the key of line 1]);ok;free x9]` |
| `type_Fix` 8, `type_CoFix` 8 | `K<All>[free;whd:L1(whd:U1:K<prod>[whd:K<unit>[];K<sigT>[free;L1(K<prod>[whd:U1:BLOCK;free])]])]` |
| `type_Fix` 9, `type_CoFix` 9 | `K<All>[free;whd:L1(whd:U1:K<prod>[whd:U1:BLOCK;K<sigT>[..as above..]])]` |
| `type_Fix` 11 | `K<All>[free;whd:L1(K<prod>[whd:U1:BLOCK;whd:U1:BLOCK])]` |
| `type_Conv` 8 | `K<convSpec0>[free;free;ok;free;free]`: every key argument is accepted; the refusal is `mvp_icontainer` (let-in constructor fields, nonuniform parameters) |
| `type_Case` 10, 11 | let-in fields of the block |

**Step 0, conclusion: the complete list of pieces.** (N) δβι at the head of a field, under lifts, in key
arguments, and under a key lambda whose body is a redex (`on_def_type P Γ` is a δ-redex that becomes a 1-binder
lambda whose body reduces completely because its `Judge ..` is explicit); (K) a key argument that is a container
occurrence, which needs COPIES OF COPIES (today a container occurrence inside a copy is refused: line
`copies_valid`, `prim_array_hyps`); (L) a key lambda whose body is a (lifted) container occurrence; let-ins;
`convSpec0`; class (c). And two pieces that were NOT in the list:

- **(U)** a lift AROUND a container occurrence: the body of `lift_sorting` is `tUp (prod ..)`, so after
  normalization the field is `tUp s s' (tInd prod ..)`; `mvp_iocc` asks for a `tInd`. Present in all 4 β-redex
  fields, all `All` fields of Fix / CoFix except field 11, and inside every `All_local_env` key.
- **(G)** an OPAQUE key: the key of `All_local_env` is `fun Γ0 j => tUp (prod (option_default .. (j_term j) unit)
  (sigT ..))`, whose first `prod` argument is a match on the BOUND `j`. It has no positive normal form. Upstream
  accepts it because the instantiated constructor fields `key Γ (j_vass_s ..)` / `key Γ (Judge (Some b) ..)`
  reduce to positive shapes. Today's `lam_occ_arg` asks a key lambda to end in a direct occurrence of the block.
  So the 8 `All_local_env` fields and the 2 `type_Case` fields need: a key lambda accepted without reading its
  body, the copy fields normalized AFTER instantiation, and the container-at layer for such a key. The sentence
  "the key need not normalize" of the section above is true for upstream positivity, not for today's recogniser.

Consequence for the order: **(N) alone flips no line of the classified table.** The first lines that can become
true are the 4 β-redex fields, and they need (N) + (U) + (K) + (L) + the closure of copies. The 8 `All_local_env`
fields need (G) in addition.

**Design note: (N) by N-B.**

*Normal form.* A structural, positive-directed pass `mvp_nf` over a field: head-normalize; under `tUp`, in the
codomain of a product with block-free domain, in the parameter arguments of a container occurrence, and in the
body of a key lambda, recurse; a block-free subterm is never touched; a subterm whose head normal form is not one
of these formers is LEFT UNCHANGED (this is what keeps (G) keys intact). Head steps: β (`tApp` of a `tLambda`),
δ (a `tConst` with a body in the prefix), ι (`tCase` on a `tConstruct`), ζ only when the let-in work starts.
Fuel-free as in steps 1a2 / 2b: the pass is structural on the term and takes a bounded LIST of certified head
steps per position (a trace computed by an untrusted fueled function outside the gate, or by a fixed bound; each
element of the trace is re-checked by the step function, so a wrong trace only refuses).

*Certificate per step, and the decidable restriction.* The fork has no general subject reduction for head steps:
`Conversion/PCUICComputationalNormalSound.elementary_whred_sound` assumes `DeepNormalizationIn`,
`DeepTypeCtorInjStatement`, `DeclarativeNeutralInjectivity`, which the public theorems do not have. So each step
is restricted until its typed premises follow by plain inversion:
  - β: `tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a` with the annotations of the application
    SYNTACTICALLY equal to those of the lambda (`sA = sA'`, `sB = sB'`, `A = A'`, `B = B'`; decidable). Then
    `PCUICConversionBoundary.conv_boundary_beta` and the rule `conv_beta` apply with premises read off the
    inversion of the two nodes, no injectivity of products.
  - δ: `tConst c u` with `cst_body = Some b` in the prefix: `conv_boundary_delta`, rule `conv_delta`.
  - ι: `tCase ci p (tConstruct ind k u args) brs` with the inductive relevant, the instance of the constructor
    syntactically equal to `puinst p`, the parameters syntactically equal to `pparams p` (decidable), rule
    `conv_iota_rel`; typed premises from `PCUICBranchInstantiation` / `iota_reduct_typing_*`.
  A redex that fails its check is left unreduced: the gate refuses later if the shape is not accepted.

*Semantic lemma, and where membership comes from.* The hub is TYPED CONVERSION WITH BOUNDARY in the arities
environment `Σs = arities_env (Σ0, univs) kn md` (well formed by `wf_arities_env`, as `mvp_wf_source`):
`Σs ;;; Γ |- F : T -> mvp_nf F = F' -> convSpec0 typing Σs Γ F F' T × Σs ;;; Γ |- F' : T`. Both things N-B
needs follow from it: the typing of the normal forms (needed because the compiled target of the normalized block
must be TYPED: the note of the previous section missed this), and, through
`ModelRealizedEnvironment.realized_sound_in` (`Pcm`: `interp g v γ t ≡ interp g v γ u` under `sat_ctx`), the
equality of interpretations. Membership of the open block-free redex arguments is the `Pty` half of the same
soundness theorem applied to the premise `a : A` of the inversion, so no separate layer and no new hypothesis:
`realized_sound_in Σ g φ Σ0` asks `wf` only of a prefix with the same universes.

*Architecture of the gate arm.* `md'` := `md` with every field replaced by its normal form (constructor types
rebuilt). Gate: `old || (mvp_extb && nf-certificates-ok md && old-capture-gate md')`. Model: the capture step is
run on `md'` as a BLACK BOX (the 20 files of the chain are not edited), giving
`realized_env_model (kn : md' :: rest) gs`; then `env_model_cons_ind` for the DECLARED `md` with the same `gs`,
its `new_ind_model` obtained by transport. Parts:
  (i) the normalizer, the step checks, typed conversion with boundary per step and along the pass;
  (ii) `on_inductive md'` from `on_inductive md`: `on_ctype`, `on_cargs`, `on_cindices` by context conversion
       along the telescope (later fields and indices live under the normalized earlier fields);
  (iii) positivity of `md'`. The gate chain never uses source positivity (the target's `wf` comes from
       `nested_compiled_target_environment_unstaged`: body checks + `nested_mvp_itargetb`), but its lemmas take
       the whole `on_inductive`. Re-deriving production positivity of `md'` from `md` needs stability of
       `comparison_positive_argument` under reduction at arbitrary positions (heavy). Planned instead: make the
       SOURCE side of `NestedMvpBodyCheck.v` (one section, `mvp_pst` fixed at line 412) and of
       `nested_tau_cons_checked` generic in the positivity criterion (`NestedMvpCtorTyping.v` already is), and
       run it for `md'` at the trivial criterion, with `wf` of the prefix moved by
       `PCUICPositivityDefault.wf_production_transfer`. The target stays at the production criterion.
  (iv) transport of the 18 fields of `new_ind_model` from `md'` to `md`: the semantic ones (`ind_sem`,
       `ctor_sem`, `branch_sem`, `tsat`, `tsmall`, `cindices`) are congruent under telescope-wise equality of
       interpretations (these are one-step unfoldings in `gs`, so equality in the final model suffices); the
       syntactic ones (`ni_closed`, `ni_idxcl`, `ni_recarg`) are re-proved for `md` from its typing;
       `ni_rec` needs `rec_step md P -> rec_step md' P` (a field recognised as recursive in `md` stays so in
       `md'`; to check on the definition of `rec_step`);
  (v) the arm in `mvp_nested_cap_okb` and in `genv_checked`, old -> new, targets unchanged, tests.
Rejected alternative: normalizing inside `mvp_compile` (no `md'`, no positivity question) would force every
lemma that relates source fields to target fields syntactically (`NestedMvpCtorTyping.v`, `NestedMvpBodyCheck.v`,
the Tau files) to be redone up to conversion.


### Item 3, N-B part (i) FIRST STAGE DONE (2026-11-10): certified reduction steps, typed conversion, model reading

**What exists now (three new files, NOT wired to the gate: no verdict of any gate changes).**
- `theories/NestedMvpNorm.v`. A reduction CERTIFICATE `mvp_nc` and its replay
  `mvp_nred lk c t : option term`, structural on the certificate (no fuel; the certificate is produced by an
  untrusted strategy, as the conversion traces of `NestedMvpConv.v`). Constructors: `nc_id`; head steps
  `nc_beta`, `nc_delta`, `nc_iota`, `nc_zeta`; `nc_seq c1 c2`; congruences `nc_fun`, `nc_arg` (application),
  `nc_up` (under a lift), `nc_lam` (lambda body), `nc_cod` (product codomain), `nc_ind n c` (the `n`-th
  argument of an inductive node), `nc_scrut` (scrutinee of a match). Decidable checks of the head steps:
  - β (`mvp_nbeta`): `tApp na sA sB A B (tLambda na' sA' _ A' B' b) a` with EQUAL relevance of `na`, `na'`
    (names free: they differ at almost every redex of the real block), `sA == sA'`, `A == A'`, `B == B'`.
    The upstream rule `conv_beta` lets the lambda's own annotations differ, but then needs the lambda body
    typed at the node's codomain, which inversion gives only when the annotations agree.
  - δ (`mvp_ndelta`): `tConst k u` whose declaration in `lk` has a body; reduct `subst_instance u body`.
  - ι (`mvp_niota`): `tCase ci p (tConstruct i k u args) brs` with `i == ci_ind`, the inductive RELEVANT,
    `u == puinst p`, `#|args| == ci_npar + context_assumptions (bcontext br)`, and
    `cstr_node_type ci_ind mdecl cdecl (puinst p) args == tInd ci_ind (puinst p) (pparams p ++ pindices p)`
    (so the constructor's parameters are syntactically the predicate's); reduct `iota_red ci_npar p args br`.
  - ζ: `tLetIn na sB b B t T` gives `t {0 := b}`.
  Soundness, generic in the positivity criterion (`{pc} {pst} {gcc}`, `wf Σ`, `lk` = `lookup_env Σ`):
  `mvp_nred_sound : Σ ;;; Γ |- t : Ty -> mvp_nred lk c t = Some t' -> convSpec0 typing Σ Γ t t' Ty` and
  `mvp_nred_typed` (the reduct is typed at `Ty`, by upstream `conv_typing`). Every premise comes from the
  TYPING of the redex by the upstream inversion lemmas (`PCUICAlphaAdmissible.inversion_t*`,
  `inversion_tUp`), the conclusion is moved to `Ty` by `conv_retarget`; ι is upstream
  `PCUICComputationalNormalSound.ComputationalSoundness.iota_step_comparison_sound`, the scrutinee congruence
  is `case_scrutinee_comparison_sound` (same module). No hypothesis beyond `wf Σ` and the typing of `t`.
- `theories/ModelNestedNorm.v` (functor over `IZFU` / `ChoiceOp`, includes `ModelRealizedEnvironment`):
  `mvp_nred_model : realized_env_model Σ g -> wf Σ -> (Σ, φ) ;;; Γ |- t : Ty ->
  mvp_nred (lookup_env Σ) c t = Some t' -> Pcm (Σ, φ) g Γ t t' Ty` and `mvp_nred_interp`
  (`interp g v γ t ≡ interp g v γ t'` under `satisfies` and `sat_ctx`). This is the "semantic layer" of the
  brief: membership of open block-free redex arguments and equality of the readings both come from
  `realized_sound_in` applied to the typed conversion. NO hypothesis the public theorems lack was needed.
  Caveat for the successor: as stated it takes `wf Σ` of the environment the term is typed in; for the block
  under construction the term is typed in the arities environment and must first be moved to the completed
  environment (`PCUICCompletion.typing_complete` / `completion_all`), or the lemma restated with
  `realized_sound_in Σ g φ Σ0` (which needs `wf` only of a prefix `Σ0` with the same universes) once the
  conversion is available in `(kn : md :: rest)`.
- `theories/NestedMvpNormTests.v`: verdict tests of the replay (β accepted with different binder names; β
  refused on another domain, on another relevance; a certificate that does not match the term refused;
  congruences; ζ; δ accepted on a constant with a body, refused on an unknown constant and on an axiom).

**Measured on the real block with the COMMITTED checker** (scratch probes `k1/b/N4.v`, `N4b.v`, `N4c.v`:
an untrusted generator of head certificates, replayed by `mvp_nred`, walking under lifts, container
arguments, lambda bodies and products; "steps" = certified head steps):

| fields | certified steps | first refused step |
|---|---|---|
| the 8 `All_local_env` fields (`type_Rel` 4, `type_Sort` 3, `type_Const` 5, `type_Ind` 7, `type_Construct` 9, `type_Fix` 5, `type_CoFix` 5, `type_Prim` 5) | 19 each | none (the key body ends stuck on its bound `j`, piece (G)) |
| `type_Case` 15, 16 | 19 each | none (same key under `case_side_conditions` / `case_branch_typing`) |
| `type_Fix` 11 | 9 | none |
| `type_Prod` 7, `type_Lambda` 8, `type_LetIn` 9, `type_App` 9 | 23 each | ι on `Some term x` (resp. `None`): constructor instance differs from `puinst`, constructor parameter `term` against predicate parameter `tUp term` |
| `type_Fix` 8, 9, `type_CoFix` 8, 9 | 9, 10, 9, 10 | β: node codomain `Type@{EnvironmentTyping.470}` (resp. `476`), lambda codomain `Type@{EnvironmentTyping.501}`, domain `judgment` |
| `type_Conv` 8 | 0 | nothing to reduce (blocked by `convSpec0` itself) |

So 11 of the 20 refused fields normalize completely with certified steps; the other two groups stop on
ELABORATION defects of the quoted data, not on the checker:
- (E-ι) `Judge None A (Some s1) ..` is built with `Some term x : option term`, while `lift_sorting` reads it
  through `option_default (tUp term) ..` whose match has parameter `tUp term`: the constructor node carries
  the container parameter WITHOUT the lift (and another instance). A typed elaboration must produce
  `Some (tUp term) x'`; this is the constructor-side face of class (c) (container instance / lifted
  parameter), so it is NOT attempted here (decision needed: is rebuilding a constructor node at the lifted
  parameter "inserting lifts" in the sense of the rule, or class (c)?).
- (E-β) the key `fun Γ => lift_typing0 ..` is passed to `on_def_type` / `on_def_body` at
  `context -> judgment -> Type@{470}` while its lambda is annotated at `Type@{501}`: codomain cumulativity
  of a function-typed argument, which needs an explicit η-expanded lift from the elaborator (new elaborator
  restriction, call it R-El5); the β check is right to refuse.
- (R-El4, found on the way) `mvp_elab_tm` does not descend into `tCase` (nor `tProj`, `tFix`, `tCoFix`): the
  application nodes inside match branches of constant bodies keep the placeholder annotations of the native
  translation (`option_default`: `f x` annotated `Sort => Sort`). Hidden today behind (E-ι); it will refuse
  the β step inside the `Some` branch. R-El3 ("constant bodies are not elaborated") is stale for
  `mvp_elab_env_b`: bodies are elaborated, except under these four nodes.

**Still to do for (N) (unchanged plan, parts (ii)-(v) of the design note above).** (i) is not finished
either: the PASS (the function producing `md'` from per-field certificates and the lemma
`on_inductive md -> on_inductive md'`) is not written. Nothing here flips a line of the classified table:
the ten conjuncts on the real block are `[F;T;T;F;F;F;T;F;F;F]`, 28 false field-level lines.
Verification of this stage: per-file builds of the three new files, whole-directory `make -k -j16` exit 0
(it only confirmed up-to-date files: no existing file depends on the new ones), `Print Assumptions`
(`mvp_nred_sound`, `mvp_nred_typed`: 33 primitive Int63 / Float / String axioms only; `mvp_nred_model`,
`mvp_nred_interp`: the same plus 26 `Z.*`; the ten public theorems: unchanged, 27 `Z.*` + 33 primitive),
no forbidden construct in the three files, no existing `.v` file modified (`_RocqProject.in` +3 lines).
After the commit, `fullchain_g7.sh nb1` (utils, common, pcuic, template, export, safechecker, setmodel,
pipeline): all eight exit 0, every one only confirming up-to-date files (nothing outside `setmodel` was
touched); `tools/test-universe-state.py` PASS, `tools/test-nested-universe-sharing.py` PASS,
`tools/test-nested-positivity.py` fails only at its last check ("expected 15 PCUIC typing constructors,
found 18", upstream-stale; the 18 constructor checks before it pass).


### Item 3, run 6 stage A (2026-11-10): rulings recorded, probe on the real `All_local_env` copy fields, (G) design, pipeline design

**Rulings of the coordinator (in force).** (1) The refused ι on `Some term x` against `option (tUp term)` with
an instance different from `puinst` is class (c) seen from the constructor side: OUT OF SCOPE (separate
upstream work on cumulative inductive types); no workaround in the gate or in the elaborator. (2) The refused
β on a key lambda passed at another universe (η-expanded lift of a function-typed argument), (E-β): NOT
decided, the user is asked; implement nothing on either side, measurements only. (3) The elaborator may
descend into `tCase`, `tProj`, `tFix`, `tCoFix` (lift insertion only; extend `mvp_elab_tm_pin` and the block /
environment pins; `mvp_elab_env` untouched, extend the `_b` line). (4) Design (G) before writing the pass.
(5) Positivity of the normalized block at a trivial criterion through `wf_production_transfer`, after making
the source side of `NestedMvpBodyCheck.v` / `ModelNestedEnv.v` generic in the criterion, provided no public
statement changes and every restated internal lemma is listed here. The measure of progress is now a
SYNTHETIC environment (`mini_typing`, milestones M1 β-redex field of the `type_Prod` shape, M2
`All_local_env (fun Γ j => lift_typing mini_typing .. Γ j) Γ`, M3 `All (on_def_type ..) l`), because rulings
1 and 2 keep real fields blocked whatever the gate does.

**Probe on the REAL block: the copy fields of `All_local_env` at the real key (checked, scratch
`k1/b/N5.v` .. `N5e.v`, committed checker `mvp_nred`).** The occurrence is
`All_local_env (fun Γ0 : context => lift_typing0 (fun t T => tUp (typing Σ Γ0 t T))) Γ`; the container has one
parameter `P : context -> judgment -> Type@{EnvironmentTyping.1242}`. Instantiating its constructor fields
at the key:

| copy field | shape | certified steps | first refusal |
|---|---|---|---|
| `localenv_cons_abs` 4, `localenv_cons_def` 5 | the recursive occurrence `All_local_env key Γ` | 19 (as the source field) | none (stuck on the bound `j` of the key body) |
| `localenv_cons_abs` 5 | `key Γ (Judge None t (Some s) ..)` | 6 | β refused: application node codomain `Type@{EnvironmentTyping.1242}` (the parameter universe of the container), lambda `fun j : judgment => ..` codomain `Type@{EnvironmentTyping.501}` (the universe of `lift_sorting`), binder names `_` / `j` = (E-β), ruling 2 |
| `localenv_cons_def` 6 | `key Γ (Judge (Some b) t ..)` | 6 | the same β = (E-β), ruling 2 |

With a SCRATCH forced β (unsound, measurement only, to see what is behind): 21 certified steps, then ι
refused on `None term` (`cons_abs`) and on `Some term b` (`cons_def`): instance different from `puinst`,
constructor parameter `term` against `pparams` `tUp term` = class (c), ruling 1. The other copy fields are
block-free. CONCLUSION (checked): the 8 `All_local_env` fields of the real block (and `type_Case` 15, 16
through the same key) are behind BOTH ruling 2 (first) and ruling 1 (second), whatever the gate does; (G)
alone cannot flip them. Classified table: unchanged (28 false field-level lines), with this column added:

| real fields | pieces of the gate | blocked by a ruling |
|---|---|---|
| 8 `All_local_env` fields, `type_Case` 15 / 16 | (N) + (G) + (U) + (K) + (L) | copy fields: (E-β) ruling 2, then class (c) ruling 1 |
| `type_Prod` 7, `type_Lambda` 8, `type_LetIn` 9, `type_App` 9 | (N) + (U) + (K) + (L) | class (c) ruling 1 (ι on `Some term x`, after 23 steps) |
| `type_Fix` / `type_CoFix` 8, 9 | (N) + (U) + (K) + (L) | (E-β) ruling 2 |
| `type_Fix` 11 | (N) + (K) + (L) (9 steps, none refused) | none known |
| `type_Case` 10, 11 | let-in fields (gate side, not measured in this run) | not measured |
| `type_Conv` 8 | `convSpec0` container (let-in constructor fields, nonuniform DATA parameters) | none known |

Ten conjuncts on the real block: unchanged `[F;T;T;F;F;F;T;F;F;F]` (no gate change in this stage).

**Facts read in the sources (checked by reading, not re-derive).**
- Constructor arguments, indices and types are typed in `arities_env Σ kn md` (`common/theories/Environment.v`,
  `arities_decl` keeps the parameters, the universes and `map arities_body` of the bodies), in a context that
  holds the parameters alone; a reference to the block is a `tInd` node. So a block `md'` that differs from
  `md` only in the types of constructor arguments has the SAME `arities_env`: the fields of `md` and `md'`
  are typed in one environment. `wf (arities_env ..)` is `PCUICTyping.wf_arities_env`;
  `NestedStagedTyping.nested_arities_extends` gives `extends`.
- `typing` and `convSpec0` do not depend on the positivity criterion; `wf` / `on_global_env` do
  (`PositivityCriterion` is the class `{ positive_constructor : .. -> Type }`, `PositivityStable` its laws;
  `PCUICPositivityDefault.wf_production_transfer` moves `wf` from the production criterion to any criterion
  accepting what it accepts; `PCUICAbstractPositivityTests.rejecting_positivity` is the model for writing a
  constant criterion).
- `realized_sound_in Σ g φ Σ0` asks `wf Σ0` of ANY environment with the universes of `Σ` (not of `Σ`): the
  soundness of a typed conversion derived in `rest + md'` needs the model of `rest + md'` and `wf rest` only.
- Context conversion is `pcuic/theories/Typing/PCUICContextConversionTyp.v` (`conv_ctx Σ Γ' Γ`, `cc_snoc_all`,
  `wfl_cc`, `ctx_inst_cc`; context declarations carry their sort).
- The semantics of a block reads the constructor arguments only through `interp g v γ d.(decl_type)` along the
  telescope (`tsat`, `tenv`, `tset`, `tsmall`, `ctor_fits`, `ind_carrier`, `ind_sem`, `cindices`,
  `branch_sem`), EXCEPT: `rec_ih` / `rec_step` and `ni_recarg` recognise recursive arguments syntactically
  (`FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s')`, `ind'` in the block), and
  `ind_closed` (`ni_closed`, decidable `ModelNestedNewInd.ind_closedb`), `ni_idxcl`, `ni_proj_rec`.
- `genv_checked` (`ModelNestedEnv.v`) does not read the oracle; `checked_model` and `checked_model_x`
  (`NestedEnvConsistency.v`) state the model as `genv_checked Σ.1.(declarations)`.

**Design of the (N) pipeline (decisions D1 .. D6; to implement in this order).**
- D1, certificates: a new field `mvp_ncs : list (term × mvp_nc)` of the class `mvp_orc`, a table keyed by the
  field type (first entry whose key is the type, `nc_id` when none): no positional bookkeeping, and the same
  table serves the fields of compiled copies. `mvp_orc_none` and `mvp_orc_memo` carry `[]` (so the `_u`
  gate and its public theorems are untouched); a `_n` instance, gate `mvp_env_okb_n` and `_n` corollaries of
  the `_x` theorems carry a table for the full chain.
- D2, the pass `md ↦ md'`: only `decl_type` of the ASSUMPTION constructor arguments is replaced by the replayed
  reduct (`mvp_nred` at the lookup of `rest`); names, relevances, sorts, bodies, indices, parameters, arities
  untouched; `cstr_type` rebuilt by the `cstr_eq` formula. Total function returning `option`.
- D3, the gate arm: in the per-block disjunction of `mvp_env_okb_x`,
  `old md || (mvp_extb && mvp_norm_okb rest kn md && mvp_nested_cap_okb rest kn md')`; the interpretation uses
  `md1 := if old md then md else md'`, so every block accepted before keeps its compiled target and its
  model. CONSEQUENCE TO REPORT: the interpretation then reads the table, so `genv_checked` gets an implicit
  `{orc}`; the TEXT of every public statement is unchanged, but the elaborated statement of
  `checked_model_x` mentions the oracle (at `mvp_orc_none` it is the previous `genv_checked`, by
  computation). Not a narrowing and not a change of trust; the coordinator must know.
- D4, `mvp_norm_okb` (decidable, each a documented restriction): the replay succeeds on every field; every
  CHANGED field has a `decompose_prods` head that is not the block in `md` (then `rec_ih md ⊆ rec_ih md'`
  and `ni_recarg` is inherited; an unchanged field is syntactically the same); no projections; `ind_closedb`
  of `md` unless derived from typing.
- D5, typing (parts (ii), (iii)): `on_inductive md` (production criterion) gives `on_inductive md'` at the
  TRIVIAL criterion (`positive_constructor := unit`, stable trivially) by `mvp_nred_sound` on each field in
  `arities_env` and context conversion along the telescope; `wf rest` at the trivial criterion by
  `wf_production_transfer`; `nested_tau_cons_checked` and the source side of `NestedMvpBodyCheck.v`
  (`mvp_pst`, line 412) made generic in `{pc} {pst}`.
- D6, semantic transport (part (iv)), GENERIC IN THE BLOCK so that it also serves compiled targets: from
  `realized_env_model (rest + (kn, md')) g'`, the certificates and the typing of the fields of `md`, the 18
  fields of `new_ind_model (rest + (kn, md)) g' kn`, by equality of the telescopes
  (`mvp_nred_sound` in `arities_env`, weakened to `rest + md'`, read in `g'` by `realized_sound_in` with
  `Σ0 := rest`); then `env_model_cons_ind`.

**(G) design note (ruling 4): the opaque key.** A key is OPAQUE when it is a lambda telescope whose body does
not end in an occurrence of the block but is stuck on its bound variables (the real one:
`fun Γ0 j => tUp (prod (option_default .. (j_term j) ..) (sigT ..))`, stuck on the match on `j`). Nothing can
be normalized further in the SOURCE field `All_local_env key Γ`: the positive shapes only appear in the
fields of the COPY, after instantiation at the key (`key Γ (Judge ..)` reduces to
`tUp (prod unit (sigT t (fun s => prod (tUp (typing ..)) ..)))`). So the answer to the question of the
previous handoff is: normalization acts on BOTH sides, the source fields first, then the fields of each
copy after instantiation; and a normalized copy field contains NEW container occurrences (`prod`, `sigT`
at keys that mention the block), which need copies of their own. (G) and (K) (a key argument that is
itself a container occurrence, i.e. copies of copies) are therefore the same construction: ITERATE
"normalize, then compile ONE level". Design:
1. One level: `mvp_compile` accepts an opaque key (telescope of closed block-free domains, any body typed
   in the block); the copy fields `P x̄` become β-redexes `key x̄`, left as they are (no `mvp_beta` on them).
2. The compiled target `mt` is NOT required to be a plain block: it is normalized (`mt ↦ mt'`, transport
   D6 at the name `tg`) and `mt'` is itself gated as a SOURCE block with several bodies (originals and
   copies), whose normalized fields may be nested again (level 2), and so on.
3. Termination without fuel: the untrusted generator supplies a certificate TREE
   (`plan := plain | nested (table) (plan of the target)`), the gate recurses structurally on it.
4. Semantics: `nested_tau_cons_checked` is generalized over how the model of the target is obtained (today
   `G.realized_cons_block`, the plain block step): from ANY `realized_env_model ((tg, mt) :: rest) gt` it
   yields the model of the source by the existing τ transfer. The model of `mt` comes from the model of
   `mt'` by D6, the model of `mt'` from the next level.
5. (U) and (L) are widenings of the one-level recognisers (`mvp_iocc` through a lift; a 1-binder key lambda
   whose body is a lifted container occurrence is an opaque key of the next level).
Since the real copy fields are blocked by rulings 2 and 1 (probe above), (G) is validated on the synthetic
environment only (M2).

**Staging.** M0 (not in the coordinator's list, added as the first observable step) = the (N) pipeline D1 ..
D6 end to end on a synthetic field whose normal form is accepted by today's gate. M1 needs (U) + (K) + (L)
on top of M0; M2 needs (G) (the iteration); M3 needs (K) + (L) with `All`.

### Item 3, run 6 stage B DONE (2026-11-10): D6, the block-level semantic transport

New file `theories/ModelNestedNormBlock.v` (in `_RocqProject.in` after `ModelTypedOccurrences.v`; a LEAF for
now, functor `ModelNestedNormBlock (Z) (C)` that `Include`s `ModelNestedTauCert`, so `ModelNestedEnv` can
switch its `Include` to it when the gate arm is written). Nothing else changed; not wired to the gate.

- Top level (no functor), the SYNTACTIC relation between a declared block `md` and its normalized copy
  `md'`: `nb_nonrec kn ty` (no `FixShape.decompose_prods ty sProp` head is a `tInd` of the block `kn`: the
  only syntactic reading the model makes of a field is the recognition of recursive arguments in `rec_ih`
  and `ni_recarg`); `nb_arg kn d d'` (equal `decl_body`, and `d' = d` or `nb_nonrec kn d.(decl_type)`);
  records `nb_ctor` (same `cstr_indices`, `Forall2 nb_arg` on `cstr_args`), `nb_body` (same sort, indices,
  `ind_kelim`, relevance; `ind_projs = []`; `Forall2 nb_ctor`), `nb_block kn md md'` (same params, npars,
  universes; `Forall2 nb_body`).
- In the functor: `teqv g v T T' γ : SProp` (two telescopes whose assumption types denote the same sets at
  every environment the values of `T` reach), with `tenv_bodies`, `teqv_tsat_fwd` / `_bwd`, `teqv_tsmall`,
  `teqv_tset`; `tele_ceqv g w Γ T T'` (the field-by-field form a typed conversion gives: the types at
  position `q` are equal at every `γ` with `sat_ctx g w γ (context of position q of T)`), `tele_ceqv_teqv`
  (assumption telescopes), `sat_ass_ctx`.
- `Section Transport`: the 18 fields `nb_ni_*`, `nb_new_ind_model : new_ind_model Σc g kn`, and
  `Theorem nb_env_model_cons : realized_env_model ((kn, md) :: rest) g` from
  `realized_env_model ((kn, md') :: rest) g`, `wf rest`, `fresh_global kn rest`, `realized_env_model rest g0`,
  `genv_agree (fun c => negb (kn == c)) g g0`, `on_udecl`, `md` MONOMORPHIC, `nb_block kn md md'`,
  `closedu_mindb md`, `closedu_mindb md'`, `ind_closed (declared_name ..) md b` for every body, and the
  semantic hypothesis `heq` (`teqv` of every pair of constructor telescopes at `penv g w md pv`, for `w`
  satisfying the constraints and `pv` fitting the parameters). `Theorem nb_env_model_cons_tele` is the same
  with `heq` replaced by `tele_ceqv g w md.(ind_params) (ctel c) (ctel c')`, for blocks whose parameters
  and constructor arguments are all assumptions.
- Why these restrictions (all decidable, all already asked by the capture gate or cheap to add to
  `norm_ok`): MONOMORPHIC because `ni_rec` gives no consistent instance (same reason as in
  `ModelNestedTauNewInd.v`); `closedu` of BOTH blocks because `ni_sub` is at an arbitrary instance and is
  moved to the empty one with `closedu_ind_agree2`; no projections; changed fields are not recursive
  arguments of the block.
- `Print Assumptions nb_env_model_cons` / `_tele`: 15 `Z.*` parameters and primitive axioms only.

What remains before the arm (unchanged order): the DERIVATION of `tele_ceqv` from typed certificates (route
checked by reading, recorded in `notes/run6-design.txt` "D6 NOTES 3": the gate replays `mvp_nred` with the
lookup of `Σa = (kn, arities_decl md) :: rest` directly; `mvp_nred_sound` in `(Σa, φ)` (wf by
`wf_arities_env`); `PCUICWeakeningEnvTyp.weakening_env_convSpec0_lookup` to
`(kn, arities) :: (kn, md') :: rest` along `lookup_agree`; `PCUICCompletion.conv_complete` to
`(kn, md') :: rest` (needs `wf` of it at SOME criterion, hence D5); `realized_sound_in .. Σr` to `Pcm`,
whose second component is the wanted equality); D5; the pass; the arm.

Verification recorded after stage B (2026-11-10, commit `8d566031b`). Whole `setmodel` build
(`make -k -j16`): exit 0, with `ModelNestedNormBlock.v` compiled. `Print Assumptions` of the public
theorems: the 27 `Z.*` parameters and the primitive Int63 / Float / String axioms, unchanged; of
`nb_env_model_cons` and `nb_env_model_cons_tele`: 15 `Z.*` parameters and primitive axioms. Full chain
(`fullchain_g7.sh`): utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0,
but this run only CONFIRMED UP-TO-DATE files (nothing outside `setmodel/` changed, and `setmodel` had just
been built). Tool tests: `test-universe-state.py` 0, `test-nested-universe-sharing.py` 0,
`test-nested-positivity.py` 1 at its last check only ("expected 15 PCUIC typing constructors, found 18",
upstream-stale). D5 facts read after the commit, for the successor: a trivial criterion
`{| positive_constructor _ _ _ _ _ := unit |}` has an immediate `PositivityStable` instance (both laws
of the class, `positive_constructor_weaken` and `positive_constructor_complete`, conclude
`positive_constructor`); `accepts_production_positivity` of it is immediate, so
`wf_production_transfer` moves `wf rest`. Context conversion lives in
`pcuic/theories/Typing/PCUICContextConversionTyp.v`: `conv_ctx` (line 33), `conv_ctx_refl` (94),
`cc_snoc_all` (171), `context_conversion_typing` (929), `context_conversion_convSpec0` (939),
`context_conversion_wf_local` (1051), `ctx_inst_conv_ctx` (1072); their exact statements were not read
yet. Milestones: M1, M2, M3 NOT reached; no gate change in this run; the synthetic environment is not
written yet.

### Item 3, run 7 stage A DONE (2026-11-10): steps (1) to (5), the normalizing gate `mvp_env_okb_n`, M0

The six remaining steps of run 6: (1) D5, (2) `tele_ceqv` from typed certificates, (3) ruling 5, (4) the gate
arm and the `_n` theorems, (5) the synthetic environment and M0 are DONE. (6) (U), (K), (L), (G) is not started.
**M0 passes in the repository gate.** M1, M2, M3 not reached.

**New file `theories/NestedMvpNormPass.v`** (top level, no functor, 559 lines; in `_RocqProject.in` after
`NestedMvpNormTests.v`).
- Trivial criterion (D5): `mvp_triv_pc : PositivityCriterion := {| positive_constructor _ _ _ _ _ := unit |}`,
  `mvp_triv_pst : @PositivityStable mvp_triv_pc`, `mvp_triv_accepts : accepts_production_positivity mvp_triv_pc`.
- The pass (D2), `Section Pass` over `lk : kername -> option global_decl`, `ncs : list (term × mvp_nc)`, `kn`:
  `mvp_ncert t` (first entry of `ncs` whose key `== t`, else `nc_id`); `mvp_nonrecb t` (the head of
  `(FixShape.decompose_prods t sProp)` is not a `tInd` of `kn`); `mvp_norm_decl d` (REFUSES let-in fields;
  `t' := mvp_nred lk (mvp_ncert d.type) d.type`, refuses when the replay fails; requires
  `(t' == d.type) || mvp_nonrecb d.type`; result `vass d.name d.sort t'`); `mvp_ctor_type md i b args idx` (the
  `cstr_eq` formula); `mvp_norm_ctor`, `mvp_norm_body` (requires `ind_projs = []`), `mvp_norm_block md : option
  mutual_inductive_body` (requires `forallb is_assumption md.(ind_params)` and `pcuic_inductive_variance_ok kn md'`,
  the latter because `onVariance` is a boolean on the whole block). Option maps `mvp_omap`, `mvp_omapi` with
  `mvp_omap_All2`, `mvp_omap_Forall2`, `mvp_omapi_nth`, `mvp_omapi_nth_rev`, `mvp_omapi_map`, `mvp_omapi_Forall2`.
  Inversions `mvp_norm_decl_inv`, `mvp_norm_body_inv`, `mvp_norm_block_inv`; `mvp_norm_arities :
  arities_decl md' = arities_decl md`.
- `Section Conv` (generic criterion): `nconv_ctx Σ Γ Δ Δ'` (per position a GUARDED conversion: typing of the
  declared type in the DECLARED prefix gives `convSpec0 .. A A' (tSort s)`), `mvp_norm_args_nconv` (from the pass
  equation, by `mvp_nred_sound`), `nconv_ctx_refl`, `nconv_it_mkProd` (congruence of `it_mkProd_or_LetIn` by
  `conv_Prod`), `nconv_wf` (`wf_local (Γ,,,Δ) -> wf_local (Γ,,,Δ') × conv_ctx Σ (Γ,,,Δ') (Γ,,,Δ)`), `nconv_sorts`.
- `Section OnInd`: `mvp_norm_on_constructor` (`on_ctype` by `nconv_it_mkProd` twice + `conv_typing`; `on_cargs`
  by `nconv_sorts`; `on_cindices` by `context_conversion_typing`; positivity is `tt`), `mvp_norm_cover`,
  `mvp_norm_on_body`, `Theorem mvp_norm_on_inductive : wf (arities_env Σ kn md).1 -> (lk = lookup of the arities
  environment) -> on_inductive(production) Σ kn md -> mvp_norm_block lk ncs kn md = Some md' ->
  on_inductive (pc := mvp_triv_pc) (lift_typing typing) Σ kn md'`.
- `tconv_ctx Σ Γ Δ Δ'` (unguarded per-position `convSpec0` in the declared prefix), `nconv_tconv`, `tconv_ctx_map`.
  `mvp_norm_lk rest kn md := lookup_global ((kn, InductiveDecl (arities_decl md)) :: rest)`: THE lookup the gate
  replays certificates with (a certificate may unfold constants of `rest` and see the ARITIES of the block, never
  its constructors). `Section Block`: `mvp_norm_wf_arities`, `mvp_norm_oi` (`on_inductive md'` at the trivial
  criterion in `rest`), `mvp_norm_wf` (`wf (positivity_criterion := mvp_triv_pc)` of `(kn, md') :: rest`),
  `mvp_norm_conv_up` (`weakening_env_convSpec0_lookup` + `PCUICCompletion.conv_complete` at the trivial
  criterion), `Theorem mvp_norm_fields : tconv_ctx (Σn, φ) md.(ind_params) c.(cstr_args) c'.(cstr_args)` for
  matching constructors.

**`theories/ModelNestedNormBlock.v`** (extended). Top level: `mvp_nonrecb_nb`, `mvp_norm_nb_block :
mvp_norm_block .. = Some md' -> nb_block kn md md'`, `mvp_norm_args_assumptions`. In the functor:
`tele_ceqv_snoc`, `tconv_ctx_length`, `tconv_tele_ceqv : (convSpec0 -> Pcm in (Σ, φ)) -> satisfies w .. ->
tconv_ctx (Σ, φ) Γ Δ Δ' -> tele_ceqv g w Γ (rev Δ) (rev Δ')` (step (2); the `Pcm` reading is the second
component of `realized_sound_in` at the model of the NORMALIZED environment, with `Σ0 := rest`).

**Ruling 5 (step (3)).** RESTATED internal lemmas, all in `Section Env` of `theories/NestedMvpBodyCheck.v`: the
section now has `Context {pc : PositivityCriterion} {mvp_pst : PositivityStable}` (before: a local instance at
the production criterion) and `(wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
(acc : accepts_production_positivity pc)` in place of `(wfΣ0 : wf Σ0)` (now `Let wfΣ0 :=
wf_production_transfer acc Σ0 wfp`); the source `onI` is at `pc`. Every lemma of the section therefore gained
the parameter `pc` (checked with `Check @..`): `mvp_original_indices_eq`, `mvp_original_arity_wf`,
`mvp_params_wf_ext`, `mvp_original_arity_check`, `mvp_copy_arity_wf`, `mvp_copy_arity_check`,
`mvp_arities_check`, `mvp_params_typed_ext`, `mvp_target_arities_wf` (conclusion now PINNED at the production
criterion), `mvp_original_body_check`, `mvp_copy_body_check`, `mvp_bodies_check`, `mvp_params_valid`,
`mvp_params_typed` (14 lemmas; `mvp_params_wf_ext`, `mvp_params_typed_ext`, `mvp_params_typed` gained only `pc`,
the others also `acc`, most also `mvp_pst`). NEW next to them: `mvp_target_arities_wf_pc` (the same at `pc`) and
`Theorem mvp_compiled_target_environment_gen` (source `on_inductive` at any criterion that accepts the production
one; the TARGET environment is well formed at the PRODUCTION criterion). UNCHANGED statements, new proofs:
`mvp_compiled_target_environment` (the `_gen` theorem at the production criterion, `acc := fun .. h => h`),
`mvp_compiled_target_model`. In `theories/ModelNestedEnv.v`, `Section WithOrc2`, NEW lemmas next to the old ones
(old statements literally unchanged, old proofs now call them): `mvp_occurrences_okb_bounded`,
`nested_target_step_cap_gen`, `Theorem nested_tau_cons_checked_gen {pc} {pst}` (source `on_inductive` at `pc`,
hypotheses `wf(production) rest`, `accepts_production_positivity pc`, and the scope closedness
`mvp_closedb (declared_name ..) md` as a HYPOTHESIS, because `G.ind_closed_typed` is production-only; the
generic `_typed` lemmas of `ModelTypedOccurrences.v` are used at `wf_production_transfer acc _ wfr`).
`nested_tau_cons_checked` is the `_gen` theorem at the production criterion with `mvp_closedb_typed`. No public
statement changed. Proof pitfall: under a binder `{pc}`, `wf X` resolves to `pc`; pin production with
`(positivity_criterion := pcuic_positivity_criterion)`.

**The gate (step (4)), end of the functor of `theories/ModelNestedEnv.v`.** The functor now
`Include`s `ModelNestedNormBlock.ModelNestedNormBlock Z C` (which includes `ModelNestedTauCert`).
- DEVIATION from D1, to keep ruling D3 (b) literal: the certificate table is NOT a field of the class `mvp_orc`
  (that would touch its six explicit records and the existing definitions); it is an explicit argument
  `ncs : list (term × mvp_nc)` of the new gate, of the new interpretation and of the `_n` theorems. Same trust:
  untrusted input, every entry replayed by `mvp_nred`.
- `Section AtNone3`: `genv_block_step g rest kn md` (the block step of `genv_checked`, named) and
  `genv_checked_block` (by `reflexivity`); `nested_tau_step_agree`.
- `Section Normalizing` (`{orc}`, `ncs`): `genv_norm_step g rest kn md'` (`nested_tau_step` at the compiled
  target and caps of `md'`); `mvp_block_okb_x rest kn md` (the four alternatives of `mvp_env_okb_x`);
  `mvp_nested_norm_okb rest kn md := match mvp_norm_block (mvp_norm_lk rest kn md) ncs kn md with Some md' =>
  negb (is_nil md.(ind_bodies)) && closedu_mindb md && mvp_closedb (declared_name (.. (kn, md') :: rest ..)) md'
  && mvp_nested_cap_okb (orc := orc) rest kn md' | None => false end`;
  `Fixpoint mvp_env_okb_n` (per block `(mvp_block_okb_x rest kn md || mvp_nested_norm_okb rest kn md) && ..`);
  `mvp_env_okb_n_of_x : mvp_env_okb_x decls -> mvp_env_okb_n decls` (same oracle, any table), `mvp_env_okb_n_of`;
  `Fixpoint genv_checked_n` (per block: the step of `genv_checked` when `mvp_block_okb_x` holds, else
  `genv_norm_step` at the normalized block); `genv_checked_n_x : mvp_env_okb_x decls -> genv_checked_n decls =
  genv_checked decls` (previous interpretations and compiled targets unchanged);
  `Theorem nested_norm_cons_checked` (one block: `mvp_norm_oi`, `nested_tau_cons_checked_gen` at
  `mvp_triv_pc`, then `nb_env_model_cons_tele` with `tconv_tele_ceqv` and `mvp_norm_fields`);
  `Theorem nested_env_model_n` (the `_x` proof with the extra case). After the section: `mvp_env_okb_nu Σ pairs
  tbl ncs` (the `_u` oracle), `mvp_env_okb_nu_of_u`, `genv_checked_nu_u`.
- DECIDABLE RESTRICTIONS of the normalizing arm (each a boolean of `mvp_nested_norm_okb` or of the pass):
  (i) every certificate replays (`mvp_nred` at `mvp_norm_lk`); (ii) no let-in constructor argument in the block
  (the pass refuses the whole block: `type_Case` 10/11 and `type_Conv` 8's container are not concerned, the
  restriction is on the fields of the block being normalized, and the real `typing` block has none); (iii) a
  CHANGED field is not a recursive argument of the declared block (`mvp_nonrecb`); (iv) no projections; (v)
  parameters are assumptions; (vi) `pcuic_inductive_variance_ok kn md'`; (vii) at least one body; (viii)
  `closedu_mindb md`; (ix) scope closedness of `md'` (`mvp_closedb`, a typed FACT for the declared block, a
  CHECK for the normalized one); (x) the normalized block passes the CAP gate `mvp_nested_cap_okb` (so it is
  monomorphic, and a normal form that only the plain or the closed gate accept is not taken by this arm: the
  cap gate does accept plain blocks, measured on `nn_wrap nat`). The arm is only tried after the four old
  alternatives.
- `theories/NestedEnvConsistency.v` (existing statements untouched; the import line gained `NestedMvpNorm`):
  core `checked_model_n`, `checked_consistency_gen_n`, `checked_empty_inductive_n`, `checked_consistency_gen_nu`,
  `checked_empty_inductive_nu`; public, in `NestedEnvConsistency (Z : IZFU)`: `checked_model_n`,
  `checked_sprop_consistency_n`, `checked_prop_consistency_n`, `checked_empty_inductive_n` (hypotheses of the
  `_x` theorems with `mvp_env_okb_n ncs ..` and the extra argument `ncs`), and
  `checked_{sprop_consistency,prop_consistency,empty_inductive}_nu` (gate `mvp_env_okb_nu Σ.1 pairs tbl ncs`).

**M0 (step (5)), `theories/ModelNestedEnvTests.v`.** Synthetic environment `nn_env`: the constant
`nn_wrap : Type0 -> Type0 := fun X => list X` over `nmc_ln_env` (`list`, `nat`); block `nn_block nn_field`
= `ListTree := lnode : nn_wrap ListTree -> ListTree`; table `nn_ncs = [(nn_field, nc_seq (nc_fun nc_delta)
nc_beta)]`. Verdict tuple `nn_verdicts ncs env md` = (`mvp_block_okb_x`, `mvp_nested_norm_okb`,
`mvp_env_okb_x`, `mvp_env_okb_n`). Examples: `nn_env_ok`; `nn_pass` (the pass returns literally
`nmc_listtree_block`); `nn_m0_accepted` = `(false, true, false, true)`; refused neighbours, all
`(false, false, false, false)`: `nn_m0_no_cert`, `nn_m0_other_key`, `nn_m0_bad_cert` (`nc_beta` on a constant
head), `nn_m0_partial_cert` (δ only, the β-redex stays), `nn_m0_opaque` (constant without body); previous paths:
`nn_m0_direct`, `nn_m0_plain` (all four `true`, with and without table), `nn_m0_direct_same`
(`genv_checked_n = genv_checked` by `genv_checked_n_x`), `nn_m0_target` (same compiled target). As everywhere
in that file the environment is hand-built syntax and the tests are BOOLEAN verdicts: `wf_ext nn_env` is not
proved, so `checked_model_n` is not instantiated on it.

**Verification of this stage.** Whole build `make -k -j16` exit 0 (about 55 s: the changed files had been
compiled one by one before). `Print Assumptions` (`k1/pa/PA10.v`, `pa10.sh`) on the 10 old public theorems
and the 7 new ones: 17 blocks, each exactly 27 `Z.*` + 33 primitive Int63 / Float / String names. Diff of
`setmodel/` has no `Admitted`, `admit`, `Axiom`, `Parameter`, fuel; the only removed line of
`NestedEnvConsistency.v` is its import line. NOT run at this stage: `fullchain_g7.sh`, the tool tests.

### Item 3, run 7 stage B (2026-11-10): measurements for step (6), survey for the (G) iteration (no code change)

**(K) and (L) measured on synthetic blocks** (scratch `r7/T1.v`, over `pbox_env` of `ModelNestedEnvTests.v`:
`pbox (P : nat -> Type0) : Type0 := pb (n : nat) (p : P n)`, `list`, `nat`; block `T := node : F -> T`, i.e.
`nn_block F`). Conjuncts of `mvp_nested_cap_okb` listed in order (`mvp_source_shapeb`, `mvp_block_okb`, params
assumptions, `mvp_fields_okb`, `mvp_copies_validb`, `mvp_order_capb`, `mvp_copy_sorts_okb`, `mvp_copy_capb`,
`mvp_deps_capb`, `mvp_indexed_capb`, `mvp_indices_okb`, `mvp_nested_transfer_okb`, `closedu_mindb md`,
`closedu_mindb mt`, `no_projsb`; `tau_block_okb` not measured separately):
| `F` | piece | result |
|---|---|---|
| `pbox (fun _ => T)` | today's shape | all true, accepted |
| `list (list T)` | (K) | only `mvp_fields_okb` false |
| `pbox (fun _ => list T)` | (L) | only `mvp_fields_okb` false |
| `list (pbox (fun _ => list T))` | (K) + (L), the M1 normal form up to names | only `mvp_fields_okb` false |
| `list (pbox (fun _ => T))` | (K) over a λ-key container | only `mvp_fields_okb` false |
The other conjuncts being true says little: the compiler does not see an occurrence it does not recognise. So
(K) and (L) both start at the recogniser `mvp_field_okb` / `mvp_iocc` (`NestedMvpIContainer.v:196`,
`NestedMvpTarget.v:921`), and, as the (G) design says, their copies contain container occurrences again
(copies of copies): M1, M2, M3 all need the ITERATION, none is a local widening.

**Survey for step 4 of the (G) design (the τ transfer generic in how the target model is obtained).** Read, not
changed. The dependence on the plain interpretation of the target is thin:
- `block_step g0 tg mt` enters the τ files only as `Let gt := block_step g0 tg mt` (sections `Central` and
  `CopyCert` of `ModelNestedTauCorr.v`, `KeyFit` and `TContainer` of `ModelNestedTauSource.v`, `NewInd` of
  `ModelNestedTauNewInd.v`), through `block_step_ok` (for `genv_ok gt`), and in four lemmas proved by unfolding:
  `nested_tau_step_rename_on`, `tau_target_genv_agree` (`ModelNestedTauGenv.v`), `gs_g0_agree`,
  `gs_gt_rename_on` (`ModelNestedTauNewInd.v`). No `ind_of` / `ctor_of` lemma is used elsewhere in these files.
- The core lemmas (`tau_img_intro`, `tau_img_elim`, `tau_copy_realization`, `tau_source_realization`,
  `sfields_fwd`, sections of `ModelNestedTau.v`, `ModelNestedTauCopy.v`) are ALREADY stated for an arbitrary
  `g` with `realized_env_model Σ g` and `wf Σ`.
- `iblock_shape md sel` (`ModelNestedBlockRealization.v:163`) asks only: parameter count, assumption parameters,
  non-propositional bodies, no let-in arguments. It does not ask the fields to be plain.
- `nested_tau_step g kn tg mt caps nb` (`ModelNestedTauGenv.v:121`) reads `tau_ind gt tg mt caps` with
  `gt := block_step g tg mt` and takes constructors / branches from `nested_step g kn tg mt nb`
  (`ModelNestedGenv.v:73`, also over `block_step`).
So step 4 is: definitions `nested_step_at gt`, `nested_tau_step_at gt` with the existing ones as their instances
at `block_step` (definitionally, so that `genv_checked` and every existing statement stay literally the same);
in the five sections a variable `gt` with `genv_ok gt`, `realized_env_model Σt gt`, `g_const gt = g_const g0`
and agreement with `g0` off `tg`, in place of the `Let`; `tau_env_model_cons` restated at `nested_tau_step_at gt`.
OPEN POINT found by the survey: these sections ask `wft : wf Σt` at the PRODUCTION criterion (`NewInd` line 118,
`TContainer` line 477, `ModelNestedTauCopy.v` lines 80 and 383, `ModelNestedTau.v` line 434). An intermediate
target of the iteration is either shown well formed at production (it is a nested block, so its positivity is
not the one `mvp_compiled_target_environment_gen` proves today) or these `wf` hypotheses are made generic in
the criterion as ruling 5 did for the source side; which one is cheaper was not measured.
The remaining steps of the (G) design are unchanged: 1 (the one-level compiler accepts an opaque key and leaves
the copy fields as β-redexes), 2 (the target is normalized by the pass of stage A at the name `tg`, then gated
as a source block), 3 (certificate tree), 5 ((U), (L) as widenings of the one-level recognisers).

**Verification of run 7 (at the tree of commit `4f595104b`, run once, 2026-11-10).** `fullchain_g7.sh r7a`:
`make -k -j16` in `utils`, `common`, `pcuic`, `template`, `export`, `safechecker`, `setmodel`, `pipeline`, all
status 0. This run only CONFIRMED UP-TO-DATE files (every directory answered within the same minute; the
`setmodel` files changed in stage A had been compiled before, one by one and then by `mkall.sh`, exit 0).
`tools/test-universe-state.py` status 0; `tools/test-nested-universe-sharing.py` status 0;
`tools/test-nested-positivity.py` status 1, at its last check only (`PASS typing constructor 0..17`, then
`expected 15 PCUIC typing constructors, found 18`: upstream-stale, not ours). `Print Assumptions` (`pa10.sh`,
run in stage A on the same sources): the ten older public theorems and the seven `_n` / `_nu` theorems each show
27 `Z.*` parameters plus the 33 primitive Int63 / Float / String axioms. NOT run: the ten conjuncts of the real
`PCUICTyping.typing` block under `mvp_env_okb_n` (with an empty table the new arm replays `nc_id` everywhere, so
it is EXPECTED to add nothing over the cap gate, which already refuses; not checked).

### Item 3, run 7 stage C DONE (2026-11-10): the τ transfer no longer asks `wf` of the target environment

This closes the OPEN POINT of the stage B survey, by a third route (neither a production positivity proof for
intermediate targets nor a criterion-generic `wf Σt`): every use of `wf Σt` in the τ transfer was
`realized_sound_in Σ g φ Σ modeled wf eq_refl` or `instance_valuation_satisfies Σ Σ ..`, and both accept ANY
well-formed `Σ0` with `Σ0.(universes) = Σ.(universes)`. So the sections now take
`{Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))` in place of
`(wellformed : wf Σ)`, and the two sections over the compiled target (`TContainer`, `NewInd`) DROP `wft : wf Σt`
and use `wfr eq_refl` (the environment `rest`, production). No public statement changes; the gates and the
interpretations are untouched. RESTATED internal lemmas (one more implicit `Σ0` and one more argument `heq0`
right after the `wf` argument; callers pass `eq_refl`):
- `ModelGenericBlockRealization.v` (module `GR`): `block_family_small`, `block_family_small_selected`, the
  lemmas of `Section ParsFit` that use well-formedness (`mvp_target_arg_small`, `mvp_itarget_arg_small`,
  `mvp_closed_arg_mem`, `mvp_typed_arg_mem`, `mvp_lam_arg_mem`, `mvp_target_args_tsat`,
  `mvp_container_pars_fit`), `mvp_copy_pars_fit`. One caller adapted: `ModelNestedSourceTransfer.v:356`.
- `ModelNestedTau.v`, `Section Img`: `tau_img_spec`, `tau_img_identity`.
- `ModelNestedTauCopy.v`, sections `TCopy` and `TSource`: the lemmas that use well-formedness
  (`tau_img_intro`, `tau_img_elim`, `tau_copy_realization`, `tau_source_realization`, `sfields_fwd` and their
  helpers).
- `ModelNestedTauSource.v`: `Section Small` (`tau_img_small` and the lemmas after it), `Section KeyFit`
  (`tau_key_pars_fit` and its helpers), `Section TContainer` (no `wft` any more: `tau_ind_sem_transfer`,
  `tau_sctors_corr` and the lemmas before them).
- `ModelNestedTauNewInd.v`, `Section NewInd`: no `wft` any more, in every lemma of the section, including
  `tau_env_model_cons` (caller adapted in `ModelNestedEnv.v`, `nested_tau_cons_checked_gen`).
Which lemma of a section actually lost or gained the argument was not listed one by one (use `About`).
Verified: whole `setmodel` build exit 0 (`mkall.sh`, real recompilation from `ModelGenericBlockRealization.v`
down); `pa10.sh`: 17 public theorems, each 27 `Z.*` + 33 primitives; no forbidden construct in the diff.
NEXT in step 4 of (G): abstract `gt` (`nested_tau_step_at g gt`, `tau_target_genv_at gt` in
`ModelNestedTauGenv.v`; sections `Central`, `CopyCert`, `KeyFit`, `TContainer`, `NewInd` over a variable `gt`
with `genv_ok gt`, and in `NewInd` `genv_agree (fun c => negb (tg == c)) g0 gt`), see the stage B survey.

### Item 3, run 7 stage D (2026-11-10): generic-target definitions in `ModelNestedTauGenv.v` (ADDITIVE, sections not yet switched)

Added at the end of `Module TauGenv` (nothing existing changed, nothing uses them yet):
`tau_target_genv_at gt tg mt caps`, `nested_tau_step_at g gt kn tg mt caps nb` (constructors and branches read
from `gt` directly, no `nested_step`), `tau_target_genv_at_eq` / `nested_tau_step_at_eq` (the old definitions
are the instances at `gt := block_step g tg mt`, by `reflexivity`),
`genv_target_of tg g gt := (forall c u v, g.(g_const) c u v ≡ gt.(g_const) c u v) ∧ genv_agree (fun c => negb (tg == c)) g gt`
(what the transfer asks of `gt` besides being a model: `genv_rename_on` needs ALL constants equal, not only
those off `tg`), `block_step_target_of`, `tau_target_genv_at_ok`, `nested_tau_step_at_ok` (needs `genv_ok g`
and `genv_ok gt`), `nested_tau_step_at_rename_on` (under `genv_target_of tg g gt`),
`tau_target_genv_at_agree`, `nested_tau_step_at_agree`. Verified: whole build exit 0, `pa10.sh` unchanged.

(DONE in run 8 stage A, commit `8c70c8afe`; the recipe below is what was applied.)
REMAINING for step 4 (started, then REVERTED when context ran out; the tree is green): switch the sections.
Recipe, checked on `ModelNestedTauCorr.v` up to its first failure (work-in-progress copy in the scratchpad,
`r7/c/ModelNestedTauCorr.v.wip`, may be lost):
- `ModelNestedTauCorr.v`, sections `Central` and `CopyCert`: `Context (g0 : genv) (hg0 : genv_ok g0)` becomes
  `Context (gt : genv) (hgt : genv_ok gt)` (same argument positions); delete `Let gt := block_step g0 tg mt.`;
  `g' := tau_target_genv_at gt tg mt caps`; `tau_target_genv_agree g0 ..` becomes `tau_target_genv_at_agree gt ..`;
  `block_step_ok g0 tg mt hg0` becomes `hgt` (lines 166, 351); internal calls `tau_free_interp g0`,
  `tau_field_interp g0 hg0` take `gt`, `gt hgt`; every `unfold .. tau_target_genv` becomes
  `tau_target_genv_at` (line 152 was the first failure, only for that reason).
- `ModelNestedTauSource.v`: `KeyFit` (lines 169-186: `block_step g0 tg mt` written out in three hypotheses and
  the `Let`), `TContainer` (474-476: `gt`, `g'`, `gs := nested_tau_step_at g0 gt ..`; four uses of
  `nested_tau_step_rename_on g0 kn tg mt caps _` become `nested_tau_step_at_rename_on g0 gt .. htg` with a new
  section hypothesis `htg : genv_target_of tg g0 gt`; `unfold g' at 1, tau_target_genv` at 764).
- `ModelNestedTauNewInd.v`, `NewInd`: `gt` and `hgt` become section variables, `htg : genv_target_of tg g0 gt`
  replaces the proof of `g0_gt_agree` (line 165) and feeds `gs_gt_rename_on` (553); `hgs` by
  `nested_tau_step_at_ok`; the unfoldings `rw /gs /nested_tau_step /nested_step` (155, 163, 352, 718, 788)
  become `/nested_tau_step_at`. `tau_env_model_cons` then concludes at `nested_tau_step_at g0 gt ..`; its caller
  `nested_tau_cons_checked_gen` (`ModelNestedEnv.v`) passes `(block_step g tg mt) (block_step_ok ..)
  (block_step_target_of ..)` and its statement stays the same up to `nested_tau_step_at_eq` (conversion).
Then steps 1 to 3 of the (G) design.

### Item 3, run 8 stage A DONE (2026-11-10): step 4 of (G) finished (τ transfer over a variable target interpretation); the (G) iteration as designed is BLOCKED at `tau_block_okb` (measured); no gate change

Commit `8c70c8afe`. No gate, no public statement, no test changed. MK, ML, M1, M2, M3: NONE reached.

**Step 4 of (G), done.** The sections `Central`, `CopyCert` (`ModelNestedTauCorr.v`), `KeyFit`, `TContainer`
(`ModelNestedTauSource.v`) and `NewInd` (`ModelNestedTauNewInd.v`) no longer fix the interpretation of the
compiled target to `block_step g0 tg mt`. They take a variable `gt` with `hgt : genv_ok gt` and (in
`TContainer`, `NewInd`) `tgof : genv_target_of tg g0 gt`; `g' := tau_target_genv_at gt tg mt caps`,
`gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|`. `tau_env_model_cons` concludes
`realized_env_model ((kn, InductiveDecl md) :: rest) (nested_tau_step_at g0 gt ..)` from ANY
`modeled : realized_env_model ((tg, InductiveDecl mt) :: rest) gt`. Its only caller,
`nested_tau_cons_checked_gen` (`ModelNestedEnv.v`), passes `gt := block_step g tg (mvp_compile ..)`,
`block_step_ok ..`, `block_step_target_of ..`; its statement is literally unchanged (the conclusion at
`nested_tau_step` is convertible, `nested_tau_step_at_eq`).

Restated internal lemmas (all inside the functor modules, none public; `NestedEnvConsistency.v` untouched):
- `ModelNestedTauCorr.v`, `Central` and `CopyCert`: every lemma takes `(gt : genv) (hgt : genv_ok gt)` in the
  argument positions of the former `(g0 : genv) (hg0 : genv_ok g0)`: `tau_free_interp`, `tau_free_interp_map`,
  `tau_abstract_agree`, `tau_penv`, `tau_rec_interp`, `tau_field_interp`; `tau_cap_env` (now
  `tau_cap_env gt mt v ut m Bs cs`: it LOST its `tg` argument, which was only used through `block_step`),
  `tau_spec`, `tau_ienv_rel`, `tau_mix`, `tau_fd_inv`, `tau_mix_rel`, `tau_ienv_shift`, `tau_ifixed_corr`,
  `tau_spec_beta`, `tau_idx_corr`, `tau_ifield_corr_of_cert`, `tau_ienv_rel_scons`, `tau_fd_inv_scons`,
  `tau_ifields_corr_of_cert`, `tau_fields_fixed_eq`, `tau_fields_fixed_refl`, `tau_ifields_cert_indices`,
  `tau_cap_indices_interp`, `tau_ictor_corr_of_cert`, `tau_ictors_corr_of_cert`, `tau_icopies_corr`.
- `ModelNestedTauSource.v`, `KeyFit` (17 lemmas, `tau_direct_arg` .. `tau_key_pars_fit`): `gt`, `hgt` in place of
  `g0`, `hg0`; the hypotheses `modeled`, `Bs_fit`, `cs_fit` read `gt`. `TContainer` (19 lemmas,
  `tau_lookup_rest` .. `tau_ind_sem_transfer`): context `(g0 : genv) (hg0 : genv_ok g0) (gt : genv)
  (hgt : genv_ok gt) (caps ..)`, new hypothesis `(tgof : genv_target_of tg g0 gt)` BEFORE `modeled`
  (`htg` was already a local name there, hence `tgof`). The realized-soundness facts stay on `g0`.
- `ModelNestedTauNewInd.v`, `NewInd` (49 lemmas): context `(g0 gt : genv)`; hypotheses `(hg0 : genv_ok g0)
  (hgt : genv_ok gt) (tgof : genv_target_of tg g0 gt)` after `modeled`; `hgs` by `nested_tau_step_at_ok`;
  `gs_g0_agree` by `nested_tau_step_at_agree`; `g0_gt_agree` from `tgof`; NEW lemma `g0_gt_const`
  (`g0.(g_const) c u v ≡ gt.(g_const) c u v`, the first component of `tgof`); `gs_gt_rename_on` re-proved from
  `tgof`. Argument order of `tau_env_model_cons`:
  `univs retro rest kn md g0 gt caps modeled hg0 hgt tgof wfr modeled0 fkn sht mono ..` (rest unchanged).

**Finding: step 4 is necessary but NOT sufficient; the outside-in iteration "normalize, compile ONE level,
gate the compiled target as a source block" cannot be closed with the present τ.** The stage B survey looked at
`block_step` only. The real dependence on a PLAIN target is `blk : tau_block_okb tg mt = true`, a conjunct of
`mvp_nested_cap_okb` and a hypothesis of `TContainer`, `NewInd`, `tau_env_model_cons`:
- `tau_field_okb` (`ModelNestedTauCorr.v:61`) asks of every target field classified `ik_fixed` (anything that
  is neither a direct recursive occurrence nor a Π into the block, `classify_ifield`,
  `ModelNestedIndexedRealization.v:45`) that it be `tau_free tg`, i.e. not mention the target block at all;
- this is semantic, not an artefact: on an `ik_fixed` field τ is the IDENTITY (`tau_field`,
  `ModelNestedTau.v:74-90`: `a ∈ interp .. t ∧ a' ≡ a`). A target field `list T` or a β-redex `key x̄` holds
  values of the block, which τ must translate (it strips the captured parameters of the copies), so τ would have
  to act THROUGH the container. No such action (a relational / functorial action of a container on τ) exists.
MEASURED (scratch `r7/T2.v`, over `pbox_env`): the intermediate target a one-level compile of
`T := node : list (list T) -> T` would produce, `T := lnode : L -> T; L := nil | cons : list T -> L -> L`
(built from the compiled target of `nmc_listtree_block` by wrapping the head field of `cons`):
`tau_block_okb tg mt1 = false` with `tau_nopib tg mt1 xpredT = true` (so the failing conjunct is
`tau_fields_okb`), against `tau_block_okb = true` on the plain target; and `mvp_nested_cap_okb pbox_env tg mt1
= true`, `mvp_fields_okb .. = true`: the intermediate target IS acceptable as a source block (step 2 of (G) is
fine on this instance); what fails is the transfer from its model back to the declared block.
MEASURED (scratch `r7/T3.v`): the hand un-nested MUTUAL source block
`T := lnode : list L1 -> T; L1 := lnil | lcons : T -> L1 -> L1` (and the variant with a second field `L1`) is
accepted TODAY: all fifteen conjuncts and `mvp_nested_cap_okb` true, `mvp_env_okb_x = mvp_env_okb_n [] = true`;
its compiled target is the plain three-body block `[lnode : #2]; [lnil; lcons : #0 -> #1 -> #1];
[nil; cons : #1 -> #2 -> #2]`, exactly the flat target wanted for `list (list T)`.
NOT measured, by reading and reasoning only: (a) inside-out order has the same obstruction (after un-nesting
the inner occurrence the remaining field `list L1` is `ik_fixed` and mentions the target); (b) when a level has
NO capture (`caps ≡ 0`) τ is the identity (`tau_identity`, `tau_img_identity`) and the `tau_free` requirement is
incidental, but `interp g' t ≡ interp gt t` on fields mentioning `tg` still needs a congruence lemma that does
not exist; (c) the real block needs captures below the first level: `All_local_env (lift_typing typing Σ) Γ`
is capture-free at level 1 (`Σ` is a parameter), but the normalized field of the copy,
`prod unit (sigT (fun s => prod (typing Σ Γ t (tSort s)) ..))`, has key arguments mentioning the copy's own
fields `Γ`, `t`.

**Options (a decision is needed; each changes scope, none is settled by the rulings in force).**
- (O1) Give τ a relational action on container occurrences (for a strictly positive container `C` and a
  relation `R` on the block values, the lifting `C R` on `interp (C K)`), replacing the identity clause on
  `ik_fixed` fields that mention `tg`. Keeps the one-level iteration and the certificate tree of the (G)
  design; a new semantic development on top of `ModelNestedTau*.v` (τ is today a FUNCTION defined by recursion
  on the target's own constructors; a container's values are not built from them).
- (O2) FLAT multi-level compile: one compile along the certificate tree to the plain final target, one τ with
  composite captures. The generic core already has the needed case `(ik_fixed, ik_rec)` (source container
  occurrence against a target copy body: `interp g wc Ec tc ≡ timg j ..`, `ModelNestedTauCopy.v:119`). A key
  argument that is itself a container occurrence then behaves like a `nested_arg` key pointing at an EARLIER
  COPY instead of a source body: `tau_key_pars_fit` gets one more case, proved by induction on the order of the
  copies (inner first). Cost is on the syntactic side: `mvp_key_arg` (`NestedMvpIContainer.v:196`), the compile
  (`NestedMvpCompile.v`, `mvp_key`, `mvp_keys`, `mvp_copy_field_m`, `mvp_copies`) and its typing
  (`NestedMvpTarget.v`, `NestedMvpCtorTyping.v`, about 9000 lines tied to the three present key classes). The
  measurement on the un-nested block above shows the flat target is what the present compile already emits when
  the inner copy is a declared body.
- (O3) Capture-free intermediate levels only (τ = identity there, plus the congruence lemma of (b)). Reaches the
  synthetic MK / ML; by (c) it is NOT on the path to the real block.
- (O4) Source-level un-nesting as a pre-pass, in the style of the normalizing arm: replace an inner container
  occurrence at an accepted key by a new body of the declared block (the measured accepted shape), and transport
  the model back (`ModelNestedNormBlock.v` style, plus "a declared copy is the container at its key"). Only for
  inner occurrences closed over the block parameters: a captured occurrence would need an indexed or
  non-uniformly parameterized new body. Same scope limit as (O3).
Recommendation of the run that found this (opinion): (O2); (O1) is the alternative if the certificate tree and
the opaque-key story of run 6 must be kept as designed. In both, M2 / M3 (opaque key `fun x̄ => stuck`) still
need the copy fields `key x̄` to be normalized BEFORE they are classified, i.e. normalization interleaved with
the enumeration of the copies, not a pass after the compile.

Verified at `8c70c8afe`: whole `setmodel` build exit 0 (`mkall.sh`); `pa10.sh`: 17 public theorems, each 27
`Z.*` parameters plus the 33 primitive Int63 / Float / String names, nothing else; the diff has no
`Admitted` / `admit` / `Axiom` / `Parameter` / fuel; `NestedEnvConsistency.v` and every gate definition
untouched (the diff is 4 files, 76 insertions, 81 deletions, proofs and section contexts only).

### Item 3, run 8 stage B (2026-11-10): the real block under the normalizing arm (measurements, no code change)

Scratch `k1/b/N6.v` (needs `k1/b/C1.vo` recompiled first, 3 minutes; then 14 s, 1.7 GB), on the elaborated
real block `md2` (one body, 18 constructors, parameters all assumptions, no projections), EMPTY certificate table:
- `mvp_norm_block (mvp_norm_lk rest2 kn2 md2) [] kn2 md2 = None`: the pass REFUSES the real block. So the
  sentence "EXPECTED, not checked: with an empty table the pass returns the block itself" of the previous
  RESUME HERE is FALSE for the real block; under `mvp_env_okb_n` (any table) the real block can only be
  accepted through the `mvp_block_okb_x` alternative, never through the normalizing arm as it stands.
- The only cause is restriction (ii), no let-in constructor argument: `mvp_norm_ctor` succeeds on 17
  constructors and fails on `type_Case` alone (18 arguments, 2 of them let-ins, exactly those 2 refused by
  `mvp_norm_decl`). The two let-ins are at positions 10 and 11 (from 0, declaration order); their bodies are
  applications, their types `context` (a constant) and `term`; the block occurs in neither body nor type
  (`no_ind_occ kn2`). So lifting (ii) for BLOCK-FREE let-in fields (keep the declaration unchanged, `nc_id`,
  body and type untouched) is required before any certificate can matter on the real block. Not done in this
  run: `mvp_norm_decl` returns `None` on a body by design, and the transport `tconv_tele_ceqv` /
  `nb_env_model_cons_tele` (`ModelNestedNormBlock.v`) is stated for telescopes of assumptions; whether the
  D6 transport and `mvp_norm_on_inductive` go through with unchanged let-in declarations was not examined.
- Ten conjuncts on the real block (`k1/b/E4.v`, rerun at this commit): unchanged
  `[F;T;T;F;F;F;T;F;F;F]` at both oracles; per-key vectors unchanged (`ctx_inst` all true,
  `primitive_typing_hyps` `[T;T;T;F]`).
Not measured in this run: `type_Fix` 11, `type_Conv` 8 (`convSpec0`).

### Item 3, run 9 stage 0 (2026-11-10): design of O2, the flat multi-level compile (design only, no code change)

Decision of the coordinator: O2. A key argument that is itself a container occurrence is compiled to a
REFERENCE TO AN EARLIER COPY; there is one τ and the compiled target is the plain final block.
Facts read in the code that fix the design (checked by reading, not by a build):
- `tau_direct_arg` (`ModelNestedTauSource.v:192`) is stated over the bodies of the TARGET `mt`, any index `j`:
  `a = tInd (mkInd tg j) inst (container_args npars m)`, `nth_error mt.(ind_bodies) j = Some body`, the
  parameter type is `tSort body.(ind_sort)`. So `tau_key_pars_fit` already covers a key argument that is a
  target body of index `j >= #originals` (a copy). Same for the lambda classes (`tau_lam_arg`, `tau_lamn_arg`).
- `tfield_corr` (`ModelNestedTauCopy.v:115`) has the case `(ik_fixed, ik_rec j it)`:
  `interp g wc Ec tc ≡ timg j ..`, and `tau_ifield_certb` (`ModelNestedTauCorr.v:289`) accepts a fixed
  container field when the target field is LITERALLY `tau_spec q tc` (the field substituted by the key
  arguments). Hence, if the key argument stored in the key is the target reference to the earlier copy,
  the copy certificate of the outer key needs no new case.
- `nfv_valid_recursive` (`NestedMutualSyntax.v`) asks `i < originals`; a reference to a copy must be an
  `nfv_container` view (`nested_field_target` = `tInd (mkInd owner (originals + copy)) u (captures ++ indices)`).
- the copy-constructor typing (`copy_fields_typed`, `NestedMvpCtorTyping.v:2973`) substitutes the key
  arguments into the container's constructor; with a key argument that is a target `tInd` the substituted
  field is literally the target field (as for the direct class today), so neither the lead (`mvp_blead`) nor
  the β machinery is touched.
REJECTED variant (A1): store the renamed source term (`list T_tg`) as key argument and recognise it in the
copy field by a lookup among the keys. It keeps the enumeration of keys non circular, but the copy field then
differs from the substituted container field up to nothing in the target (`list T_tg` and its copy are not
convertible there), so `copy_fields_typed` needs a new field class beside β, `tau_ifield_certb` a third
disjunct with a table of earlier keys, and `tau_key_pars_fit` a new argument class.

CHOSEN (A2). Notation: `o := #|md.(ind_bodies)|`, `np := mvp_npars`.
(1) Recogniser (`NestedMvpIContainer.v`). New key class `mvp_inner_occ Σ kn a` ("inner occurrence"):
  `a = tInd ind u args`, `inductive_mind ind != kn`, the head is an `mvp_icontainer` of `Σ` whose body `ind` has
  no index, `#|args| = ind_npars`, `negb (no_ind_occ kn a)`, and every argument is a key argument of the classes
  admitted at that stage. `mvp_key_arg Σ kn a := nested_arg kn a || lam_occ_arg kn a || rel_occ_arg a ||
  mvp_inner_occ Σ kn a` (it gains the argument `Σ`). The class is disjoint from the three present ones at the
  head (`direct_occ` has head `kn`; a block-free term is refused by `negb no_ind_occ`; not a lambda, not a
  `tRel`). Frozen: `mvp_key_arg_r9 kn a` (today's three classes), `mvp_iocc_r9`, with `mvp_iocc_of_r9`,
  `mvp_iocc_eq_r9` (equal when no argument is an inner occurrence), `mvp_iocc_not_r9`.
  Termination, no fuel: stage 1 admits only `nested_arg` arguments inside an inner occurrence (depth 2, no
  recursion). From stage 3 `mvp_inner_occ` is a `Fixpoint` on the term, the recursive call going through
  `forallb` over `args` (structural); the compile is by recursion on a level `n` bounded by the nesting depth
  of the field (`mvp_depth a`, a structural function of the term), see (2).
(2) Compile (`NestedMvpCompile.v`, Section Compile). Keys are ordered INNER FIRST and the base of a key is its
  position, as today (`mvp_base_in`):
  - `mvp_occurrence0` := today's `mvp_occurrence`, kept literally (key arguments `rename ∘ abstract`).
  - `mvp_inner_keys` := `mvp_dedup` of the keys `mvp_occurrence0 g q a` of all inner occurrences `a` among
    the key arguments of the fields (field order, argument order). They are old-style keys.
  - `mvp_arg_c q a` := if `mvp_inner_occ a` and `mvp_occurrence0 g q a = Some (ind', k')` then
    `tInd (mkInd target (o + mvp_base_in mvp_inner_keys k' + inductive_ind ind')) mvp_instance
     (mvp_params_at np 0)` (capture-free inner key: the reference lives at the depth of the key, parameters
    only) else today's `rename (abstract cs q a)`.
  - `mvp_occurrence` := today's definition with `mvp_arg_c` in place of `rename ∘ abstract`.
  - `mvp_keys := mvp_dedup (mvp_inner_keys ++ <today's concat over fields, with the new mvp_occurrence>)`.
    When no key argument is an inner occurrence, `mvp_inner_keys = []` and `mvp_arg_c` is today's function, so
    `mvp_keys` is today's list. `mvp_dedup` keeps first occurrences, so `mvp_base k' = mvp_base_in
    mvp_inner_keys k'` for `k'` among the inner keys (lemma `mvp_base_inner`, the only fact the references need).
  - `mvp_copy_field_m`, case `mk_fixed`: the view `nfv_recursive i args` with `o <= i` computed by
    `mvp_view_of_term` becomes `nfv_container (mkInd k'.1.1 (i - o - mvp_base k')) k'.1.2 k'.2 args []
    (i - o)` where `k'` is the key whose copies contain `i - o` (`mvp_key_at`). For a previously accepted block
    this view never occurs: `nested_field_validb` refuses `nfv_recursive i` with `o <= i`.
  - `mvp_copies`, `mvp_copies_of`, `mvp_compile`: unchanged text.
  General depth (stage 3): `mvp_inner_keys := L_0 ++ L_1 ++ .. ++ L_{d-1}`, `L_n` the keys of the inner
  occurrences of nesting level exactly `n`, compiled with the bases in `L_0 ++ .. ++ L_{n-1}`; recursion on
  `n < d`, `d := max mvp_depth` over the key arguments of the block. No fuel: `d` is read off the terms and an
  occurrence of level `n` has all its inner occurrences of level `< n`.
  Frozen compiler: `mvp_compile_r9` (literal copy of today's Section Compile from `mvp_occurrence` on, as
  `mvp_compile_s2` was made), theorem `mvp_compile_eq_r9 : mvp_has_inner Σ kn md = false ->
  mvp_copies_validb .. -> mvp_compile = mvp_compile_r9`.
(3) Gate. `mvp_direct_arg_mb` (and at later stages the lambda classes) looks the body `j` up in `md.(ind_bodies)`.
  New disjunct of `mvp_arg_capb` (eleventh): `mvp_copyref_arg_mb`: `a = tInd (mkInd target (o + c)) inst
  (mvp_params_at np m)`, `c` is the copy `b` of a key `k'` with `mvp_base k' + b = c`, `mvp_base k' < mvp_base k`
  (the ORDER: strictly earlier key), `k'` capture-free and index-free, and the parameter type at `ui` is
  `tSort (mvp_key_sort k' ..)`. The previous `mvp_arg_capb` is frozen as `mvp_arg_r9_capb` with `_of_`.
  `mvp_field_okb` uses the widened `mvp_iocc`; the previous gate conjuncts are kept under suffixed names and the
  cap gate becomes `old || new` through the `_of_` lemmas, as for G7c-3 / E1 / E2.
(4) Typing of the target (`NestedMvpTarget.v`, `NestedMvpCtorTyping.v`). Reused as they are: everything about
  originals and about copies whose key has no copy reference. To generalize: (a) `Section Keys`
  (`mvp_keys_inv`, `mvp_field_keys_ok`: a key is read off a field OR off a key argument of a field),
  `mvp_key_consistent`, `mvp_key_levels`; (b) `copy_arg_src` / `copy_args_all`: one more argument class, typed
  by the arity of the copy (`mvp_type_ind` for a copy body: lemma to add, the copy is declared in the target
  with sort `mvp_key_sort`); (c) the field of a copy that is a copy reference: view `nfv_container`, typed by
  the same lemma; (d) `orig_occ_typed` and `tau_container_field_transfer` read `k.2` through `mvp_arg_c`.
(5) τ. `tau_args_of_capb` maps the new disjunct to `tau_direct_arg` at `j = o + c` (no new `tau_arg_g`
  class). The copy certificate `tau_compile_icopies_certb` needs no new case (the copy field is literally
  `tau_spec`). NEW, by induction on the position of the key in `mvp_keys` (inner first):
  `tau_container_field_transfer` for a source occurrence `C (C' T)`: the source argument `interp gs (C' T)`
  must be `≡ interp g' (tInd tg (o + c)) = timg (o + c)`, which is the copy realization of the inner key `k'`
  (`tau_copy_realization` for `k'`, already proved when the outer key is reached because `mvp_base k' <
  mvp_base k`). `tau_block_okb tg mt` holds on the final plain target (measured on the hand block, `r7/T3.v`).
Stages, each one building and committed:
- stage 1 (definitions + invariance): (1), (2) at depth 2, frozen `_r9` recogniser and compiler, invariance
  theorems, repairs of the lemmas of `Section Keys`. The gate still REFUSES MK (no disjunct of `mvp_arg_capb`
  accepts a copy reference); measurement: the compiled target of MK equals the target of `r7/T3.v`.
- stage 2 (MK accepted): (3), (4), (5) for an index-free, capture-free inner key with `nested_arg` arguments.
- stage 3 (ML): the lambda classes with a copy reference in the body (`mvp_lam_arg_mb` at `j >= o`); inner
  occurrences under one closed binder (`mvp_lower`); general depth (levels).
- stage 4: captures below the first level (the inner key has captures; the reference carries
  `mvp_cap_args`); stage 5: normalization interleaved with the enumeration (M2, M3, M1).

### Item 3, run 9 stage 1 DONE (2026-11-10): recogniser, flat compile and invariance; the gate still refuses MK

Whole `setmodel` builds (exit 0); `Print Assumptions` of the 17 public theorems unchanged (27 `Z.*` + 33
primitive names); `NestedEnvConsistency.v` untouched; no forbidden construct in the diff.

**What is in.**
- `NestedMvpIContainer.v`: the previous recogniser is kept as `mvp_iocc_r9` (lemmas `mvp_iocc_r9_of1`,
  `_not1`, `_eq1`, `_eq_s2`, `_of_s2`, `_not_s2`, `_spec`, `nested_occ_iocc_r9`, `mvp_iocc_r9_args`). New:
  `mvp_inner_occ Σ kn a` (the fourth key-argument class: `a = tInd ind _ args`, head not the block, container
  `mvp_icontainer`, NO indices, `#|args| = ind_npars`, all `args` are `nested_arg kn`, at least one mentions the
  block), `mvp_key_arg_x Σ kn a := mvp_key_arg kn a || mvp_inner_occ Σ kn a` (`mvp_key_arg` with its three
  classes is literally unchanged), the new `mvp_iocc` (same text with `mvp_key_arg_x`), and
  `mvp_iocc_of_r9`, `mvp_iocc_eq_r9` (equal when no argument is an inner occurrence), `mvp_iocc_not_r9`,
  `mvp_inner_occ_iocc_r9`, `mvp_inner_occ_occ`, `mvp_inner_occ_not_key`. Depth is exactly 2 at this stage
  (an inner occurrence has `nested_arg` arguments); there is no recursion, hence no fuel.
- `NestedMvpCompile.v`: `mvp_occurrence0` (previous key arguments), `mvp_inner_key`, `mvp_occ_inner`,
  `mvp_field_inner`, `mvp_ctor_inner`, `mvp_inner_keys` (dedup of the old-style keys of the inner occurrences),
  `mvp_arg_c g q cs a` (an inner occurrence becomes the reference
  `tInd (mkInd target (#|bodies| + (mvp_base_in mvp_inner_keys k' + b))) mvp_instance (mvp_params_at npars #|cs|)`
  to its copy, any other argument is the previous `mvp_arg_old`), `mvp_occurrence` (key arguments through
  `mvp_arg_c`), `mvp_keys := mvp_dedup (mvp_inner_keys ++ <previous enumeration>)` (inner first, so an inner
  key has the same base in `mvp_keys` as in `mvp_inner_keys`; that lemma, `mvp_base_inner`, is NOT proved yet),
  `mvp_key_at`, `mvp_view_cc` / `mvp_view_c` (in the `mk_fixed` case of `mvp_copy_field_m` a view
  `nfv_recursive i args` with `#|bodies| <= i` becomes `nfv_container .. [] args (i - #|bodies|)`; only when
  `mvp_inner_keys` is not empty, so the compile of a block without inner keys is literally the previous one),
  `mvp_view_c_target`, `mvp_view_c_target_o`, `mvp_view_c_nil`. `mvp_occurrence`, `mvp_field_keys`,
  `mvp_fields_simpleb` and what depends on them take the block `md` as one more argument.
- Frozen previous compiler `mvp_compile_r9` (31 definitions suffixed `_r9`, recogniser `mvp_iocc_r9`, no inner
  keys, no view change) and `Section R9Invariance`: `Theorem mvp_compile_eq_r9 : mvp_src_iocc_eq_r9 ->
  mvp_compile = mvp_compile_r9`, where `mvp_src_iocc_eq_r9` says the two recognisers agree on every field of
  the block. This is the "compiled targets of previously accepted blocks unchanged" statement.
- Downstream: `NestedMvpTarget.v` Section Keys (`mvp_keys_ok`, `mvp_keys_inv` for inner keys),
  `mvp_key_consistent` (typing of an inner key from the typing of the argument, `ctx_inst_in_typed`), the
  `mk_fixed` view in `copy_fields_typed`, `ModelNestedMvpCorr.v`, `ModelNestedTauCert.v`.
- Gate UNCHANGED: `mvp_arg_capb` has its ten disjuncts; none accepts a copy reference
  (`mvp_arg_okb_copyref`, `mvp_arg_capb_copyref`: `mvp_check` fails on an inductive that is not declared), so
  a key built by `mvp_arg_c` that passes the checks is the previous key (`mvp_args_okb_arg_c`,
  `mvp_args_capb_arg_c`). The two transfer proofs (`container_field_transfer`,
  `tau_container_field_transfer`) start with that step (`ekc`) and are otherwise unchanged. THESE FOUR LEMMAS
  AND THE TWO `ekc` STEPS ARE STAGE-1 SCAFFOLDING: stage 2 adds the eleventh disjunct, which makes
  `mvp_arg_capb_copyref` false; the closed-gate pair (`mvp_arg_okb_copyref`, `mvp_args_okb_arg_c`) stays.

**Measured** (tests `r9_*` at the end of `ModelNestedEnvTests.v`, probe `r9/K2.v`), over `pbox_env`, for
`K := T := lnode : list (list T) -> T`: `mvp_iocc` true (`mvp_iocc_r9` false), `mvp_fields_okb` true, keys
`[(list, [], [#0]); (list, [], [#1])]`, target `[lnode : #2]; [nil; cons : #0 -> #1 -> #1]; [nil; cons : #1 ->
#2 -> #2]`, EQUAL (boolean equality of `r9_shape`: parameters, universes, and for every body indices, sort,
type, elimination, relevance, constructor arguments, indices, types, arities; names of bodies and
constructors excluded; `eqb` because the two normal forms differ in the proof fields of universe sets) to the
target of the hand un-nested block `r9_hand` of `r7/T3.v`; `mvp_copies_validb` and `tau_block_okb` true on it;
every conjunct of `mvp_nested_cap_okb` true EXCEPT `mvp_copy_capb` (the second key fails `mvp_args_capb`), so
`r9_verdicts r9_K = (false, false, false)`. `list T`, `r9_hand`, `nmc_listtree_block` compile as with
`mvp_compile_r9` and stay accepted.

**Restated internal lemmas** (no public statement touched):
- `mvp_iocc_spec`, `mvp_iocc_split`, `mvp_iocc_split_at`: the conjunct on the key arguments is
  `forallb (mvp_key_arg_x Σ kn)` (was `mvp_key_arg kn`); no user reads it.
- `mvp_occurrence_capfree`: key arguments case on `mvp_inner_occ`.
- `mvp_keys_inv`: the field's type is the occurrence OR an `tInd` one of whose arguments is the occurrence.
- `mvp_copy_field_ref`, `mvp_copy_body_ref`, `mvp_copies_ref`, `mvp_compile_ref_eq`,
  `mvp_compile_g7e1_unchanged`, `mvp_compile_closed_unchanged` (invariance against the older reference
  compiler `mvp_compile_ref`): new first hypothesis `mvp_inner_keys Σ kn target md = []`.
- `mvp_occurrences_okb_bounded`, `mvp_occurrences_okb_typed` (closed route): new hypothesis
  `mvp_copy_okb rest kn tg md` (the certificate bounds the heads of key arguments below the originals, false
  for a copy reference; the closed gate refuses those). The tau route no longer uses the certificate: it needs
  only the container half, `mvp_keys_container_ok` + `mvp_icontainer_ok_of_count` (new, `ModelNestedEnv.v`);
  `mvp_occ_key_certb` is the per-occurrence step.
- Lemmas of Section Compile / Keys gained the implicit or explicit argument `md` (`{md}` in
  `mvp_occurrence_some`, `mvp_depsb_*`, `mvp_field_keys_complete`, `mvp_occurrence_none`,
  `mvp_occ_sorts_nth`, `mvp_fields_caps_closedb_nth` / `_free`, `mvp_field_keys_inv`; explicit in
  `mvp_fixedb`, `mvp_depsgb`, `mvp_deps_oldb`, `mvp_occ_sorts_okb`, `mvp_fields_caps_closedb`).

**New restriction, decidable**: an inner occurrence is index-free, fully applied to its parameters only, with
`nested_arg` arguments (closed block-free terms or direct occurrences), i.e. capture-free and of depth 2.

### Item 3, run 9 stage 2 DONE (2026-11-11): MK accepted by the repository gate

Verified at this stage: whole `setmodel` build exit 0; `Print Assumptions` of the 17 public theorems unchanged
(60 names: 27 `Z.*` + 33 primitive); `NestedEnvConsistency.v` untouched; no `Admitted`/`admit`/`Axiom`/`Parameter`/
fuel in the diff. `fullchain_g7.sh` NOT run at this stage.

**Result.** `T := node : list (list T) -> T` (`r9_K`) passes `mvp_nested_cap_okb`, `mvp_env_okb_x`,
`mvp_env_okb_n []` and (same capture-mode arm) `mvp_env_okb`; its compiled target is the one of the hand
un-nested block (`r9_K_target_hand`, stage 1). The closed-mode block gate `mvp_nested_okb` still refuses it
(no copy-reference class there, on purpose: `mvp_arg_okb` is unchanged).

**What is in.**
- `NestedMvpTarget.v`, Section CopyChecks (now also over `kn`): the former ten-disjunct key-argument check is
  frozen as `mvp_arg_r9_capb`; new class `mvp_copyref_arg_mb m ui a p`: `a = tInd (mkInd target j) u pars` with
  `#|bodies| <= j`, `u = mvp_instance md`, `pars = mvp_params_at #|params| m`, the body `j` of
  `mvp_compile D kn target md` exists, has NO indices, and its sort is the sort of the container parameter
  (`subst_instance ui p.(decl_type) == tSort b.(ind_sort)`). `mvp_arg_capb := mvp_arg_r9_capb || mvp_copyref_arg_mb`.
  Lemmas `mvp_copyref_arg_mb_inv`, `mvp_arg_capb_of_r9`, `mvp_arg_r9_capb_copyref`; frozen `mvp_args_r9_capb`
  with `mvp_args_capb_of_r9` (previous implies current). The gate names (`mvp_copy_capb`, `mvp_nested_cap_okb`,
  `mvp_env_okb*`) are kept; their acceptance grows only through this disjunct. No frozen copy of the whole
  block gate was made (the compiler it is stated over is `mvp_compile`, equal to `mvp_compile_r9` on the
  blocks without inner occurrence by `mvp_compile_eq_r9`).
- `NestedMvpIContainer.v`: `mvp_inner_occ_inv`, `mvp_inner_occ_arg` (an argument of an inner occurrence is no
  inner occurrence: depth 2).
- `NestedMvpBodyCheck.v`: `mvp_filter_filter`, `mvp_filter_true`, `mvp_base_in_dedup_app`, `mvp_dedup_nodup_id`,
  `mvp_base_inner` (the base of an inner key in `mvp_keys` is its base in `mvp_inner_keys`: the index the
  compiler writes is the index of the copy).
- `NestedMvpTarget.v`: `mvp_field_inner_nth`, `mvp_inner_keys_complete` (the key of an inner occurrence of a
  constructor field is in `mvp_inner_keys`).
- `NestedMvpCtorTyping.v`: the key arguments of a copy are now typed in the TARGET arities environment
  (a reference to a copy is not typable in the source): `ctx_inst_in_typed`, `copy_params_inst_wf`,
  `copy_params_inst_fixed`, `copy_map_context_fixed_in`, `copy_param_in`, `copy_param_fixed`,
  `copy_wf_local_sort`, `copy_param_sort_wf`, `copy_arg_tgt`, `copy_subslet_tgt`.
- `ModelNestedTauSource.v`: `tau_args_of_capb` has a case for the new class (a reference to a copy is a direct
  argument of the tau certificate, `tau_direct_arg`); the field transfer is split into
  `tau_container_field_transfer_core` (conclusion on the renamed field, with a hypothesis `hinner` giving the
  interpretation of each inner key argument) and `tau_container_field_transfer` (original conclusion), which
  discharges `hinner` by `tau_inner_copy_ref` (the gate class gives `mvp_key_caps k' = []` for the inner key,
  hence both sides are `tau_rec_interp` at the same copy index). Helpers `tau_firstn_in`, `tau_forallb2_in_l`,
  `tau_inner_occ_tInd`, `tau_src_occb_arg`.

**Tests** (`ModelNestedEnvTests.v`, end of file): `r9_K_accepted`; `r9_K_shared` (inner key also an outer key, both
orders, and twice); `r9_refused_neighbours` (`list (list (list T))`, `list (pbox (fun _ => T))`,
`pbox (fun _ => list T)`: all three verdicts false); `r9_prev_accepted` (`list (list nat)`, `pbox (fun _ => T)`:
accepted as before, target equal to the one of `mvp_compile_r9`). `r9_K_refused_stage1` removed (it stated the
stage 1 refusal). Test helpers `item6_key`, `par_args` got the new `kn` argument of `mvp_args_capb`.

**Restated internal lemmas** (no public statement changed): `mvp_arg_capb_none` (hypothesis now over
`mvp_arg_r9_capb`); `mvp_arg_capb_of_old` and the other `mvp_arg_capb_of_*`, `mvp_arg_okb_capb`,
`mvp_args_okb_capb`, `mvp_args_capb` and its users (gained `kn`); `copy_arg_src` (over `mvp_arg_r9_capb`);
`copy_lead_term`, `copy_lead`, `copy_lead_inst` (new first hypothesis `wf Σt.1`); `copy_args_inv`,
`copy_subslet_src` REMOVED (replaced by `copy_arg_tgt`, `copy_subslet_tgt`); stage 1 scaffolding
`mvp_args_capb_arg_c` DELETED and `mvp_arg_capb_copyref` RENAMED `mvp_arg_r9_capb_copyref`;
`tau_container_field_transfer` (hypotheses `cert`, `capscopies` now over ALL keys of the block, new last
hypothesis "inner keys of the field are in `mvp_inner_keys`"; its stage 1 `ekc` step is gone). The closed-gate
pair `mvp_arg_okb_copyref`, `mvp_args_okb_arg_c` and the `ekc` step of `container_field_transfer` stay.

**New restrictions, decidable**: the copy referenced by a key argument has no indices and its sort is
syntactically the sort of the container parameter; with stage 1: inner occurrence index-free, fully applied,
`nested_arg` arguments (depth 2), capture-free.

### Item 3, run 9 stage 3 DONE (2026-11-11): ML1 (`pbox (fun _ => list T)`) accepted by the repository gate

Verified at this stage: whole `setmodel` build exit 0; `Print Assumptions` of the 17 public theorems unchanged
(60 distinct names: the 27 `Z.*` parameters and the 33 primitive Int63/Float/String names);
`NestedEnvConsistency.v` untouched; no `Admitted`/`admit`/`Axiom`/`Parameter`/fuel in the diff.

**Result.** `T := lnode : pbox (fun _ : nat => list T) -> T` is accepted by `mvp_nested_cap_okb`,
`mvp_env_okb_x`, `mvp_env_okb_n []` and (through the capture arm) `mvp_env_okb`; the closed block gate
`mvp_nested_okb` still refuses it. Keys, inner first: `(list, [], [tgt#0])`, `(pbox, [], [fun _ : nat => tgt#1])`.
Compiled target: `ListTree := lnode : #2`, `list := nil | cons : #0 -> #1 -> #1`, `pbox := pb : nat -> #1 -> #2`;
it is equal (`r9_shape`, i.e. up to names) to the target of the hand un-nested block
`T := lnode : pbox (fun _ => L1) -> T with L1 := lnil | lcons : T -> L1 -> L1` (`r9_ML1_accepted`).

**What is in.**
- `NestedMvpIContainer.v`: `mvp_lam_inner_occ Σ kn a` (`a = tLambda _ _ _ A _ t`, `no_ind_occ kn A`, `closedn 0 A`,
  `mvp_inner_occ Σ kn t`: ONE lambda over a stage 2 inner occurrence), `mvp_inner_x := mvp_inner_occ || mvp_lam_inner_occ`,
  `mvp_key_arg_x := mvp_key_arg || mvp_inner_x` (was `mvp_key_arg || mvp_inner_occ`: an `old || new` extension);
  lemmas `mvp_lam_inner_occ_inv`, `mvp_lam_inner_occ_not`, `mvp_inner_x_occ`, `mvp_inner_x_not_key`.
- `NestedMvpCompile.v`: `mvp_inner_view q a : option (nat * term)` (`Some (0, a)` for a capture-free inner
  occurrence, `Some (1, t)` for a lambda over an inner occurrence `t` capture-free at depth `S q`), `mvp_rewrap`,
  `mvp_inner_key g q a` (key of the viewed occurrence, read at depth `n + q`), `mvp_arg_c g q cs a` (the lambda
  of the abstracted argument is kept, its body is replaced by the reference
  `tInd (target, #|bodies| + (mvp_base_in mvp_inner_keys k' + ind')) mvp_instance (mvp_params_at npars (n + #|cs|))`).
  Frozen stage 2 forms `mvp_inner_key_s2`, `mvp_arg_c_s2`, with `mvp_inner_key_eq_s2`, `mvp_arg_c_eq_s2`
  (equal when `mvp_lam_inner_occ Σ kn a = false`); `mvp_inner_view_0`, `_inv`, `_none`, `_x`, `_nolam`.
- `NestedMvpTarget.v`: gate class `mvp_lamcopyref_arg_mb m ui a p` (the lambda class `mvp_lam_arg_mb` with the
  body looked up in the COMPILED block at an index `>= #|bodies|`, index-free, sort equal to the codomain sort)
  with `mvp_lamcopyref_arg_mb_inv`; `mvp_arg_capb := mvp_arg_r9_capb || mvp_copyref_arg_mb || mvp_lamcopyref_arg_mb`;
  frozen `mvp_arg_s2_capb` with `mvp_arg_capb_of_s2` (old implies new); `mvp_arg_r9_capb_lamcopyref`,
  `mvp_arg_okb_lamcopyref` (the previous classes and the closed gate refuse a lambda over a copy reference);
  `mvp_rewrap_closed`, `mvp_inner_view_closed`.
  Section BetaChecks now has `kn` in its context: `mvp_beta_redcb d t s` (as `mvp_beta_redb`, the leaf being a
  COPY body of the compiled block: index `>= #|bodies|`, index-free, sort `s`, `mvp_ufreeb ue (tSort s)`),
  `mvp_beta_copyb caps q X s` (the field has no source head and its beta-reduct passes `mvp_beta_redcb`),
  frozen `mvp_beta_alt_r9` (the former `mvp_beta_alt`), `mvp_beta_alt := mvp_beta_alt_r9 || mvp_beta_copyb`,
  `mvp_beta_alt_of_r9`. This was the last refusing conjunct for ML1 (`mvp_beta_key_okb` of the `pbox` key:
  the reduct of `P n` is a reference to the copy of `list`). The closed mode keeps `mvp_beta_noalt`.
- `NestedMvpCtorTyping.v`: `copy_wf_local_prod_sort`, third case of `copy_arg_tgt` (the lambda over a copy
  reference typed directly in the target arities environment), `mvp_beta_redc_typed`, the copy-leaf case in the
  beta branch of the copy field typing proof, `mvp_lambda_body_typed` (a typed lambda has a typed body; by
  induction on the derivation, no well-formedness hypothesis) used in the new lambda case of `mvp_key_consistent`.
- `ModelNestedTauSource.v`: `tau_args_of_capb` maps the new class to `tau_lam_arg`; `tau_abstract_lam`,
  `tau_src_occb_lam`, `tau_interp_lam_ext`, `tau_inner_view_occ`, `tau_inner_ref_interp` (an inner occurrence
  read at any depth equals the reference to its copy), the `n = 1` case of `tau_container_field_transfer`
  (`lam_ext`, the domain by the abstraction principle, the body by `tau_inner_ref_interp` one binder deeper).
- `ModelNestedEnv.v`: the inner-key branch of the proof of `mvp_occurrences_okb` handles the two views.
  `ModelNestedTauCert.v`: one call gained `kn`.
- Tests (`ModelNestedEnvTests.v`): `r9_ML1_keys`, `r9_ML1_accepted` (verdicts, hand block accepted, targets equal,
  hand target unchanged against `mvp_compile_r9`, closed gate refuses), `r9_ML1_shared` (inner key shared with an
  outer key in both orders, next to `K`, block-free body accepted with unchanged target), `r9_ML1_refused`
  (`list (pbox (fun _ => list T))` = ML2, `pbox (fun _ => list (list T))`, `pbox (fun _ => pbox (fun _ => T))`,
  two lambdas); `r9_refused_neighbours` lost its ML1 line; helper `item6_key` passes `nm_source` to `mvp_beta_alt`.

**Targets of previously accepted blocks.** Blocks accepted before run 9: `mvp_compile_eq_r9` (unchanged, still
proved). Blocks first accepted at stage 2 (MK family): the two compiler functions that changed are proved equal
to their frozen stage 2 forms on every key argument that is not a lambda over an inner occurrence
(`mvp_inner_key_eq_s2`, `mvp_arg_c_eq_s2`), and the stage 2 recogniser refuses such an argument; there is NO
whole-compile theorem against a frozen stage 2 compiler (it would need a third copy of the compile chain). The
tests `r9_K_keys`, `r9_K_target_hand` still pin the MK target. To state if wanted: `mvp_compile = mvp_compile_s2`
under "no key argument of the block satisfies `mvp_lam_inner_occ`".

**Restated internal lemmas (stage 3).** `mvp_key_args_x_eq`, `mvp_iocc_eq_r9` (hypothesis over `mvp_inner_x`);
`mvp_arg_c_old` (hypothesis `mvp_inner_x Σ kn a = false`); `mvp_occurrence_capfree` (`if mvp_inner_x ..`);
`mvp_occ_inner_inv`, `mvp_field_inner_inv`, `mvp_inner_keys_inv` (return the view `n`, `t'` and the occurrence
at depth `n + q`); `mvp_keys_inv` (the inner alternative: the argument is the occurrence or a lambda over it);
`mvp_inner_keys_complete` (hypotheses over `mvp_inner_view`); `tau_container_field_transfer_core` (`hinner` over
`mvp_inner_view`, and it receives the abstraction principle
`forall X, (forall i, i < q -> noccur_between i 1 X) -> interp g' w Es X ≡ interp g' w Ecap (mvp_abstract occ q X)`);
`tau_inner_copy_ref` and `tau_container_field_transfer` (inner-keys hypothesis over `mvp_inner_view`);
every statement mentioning `mvp_beta_alt` gained `kn` (`mvp_beta_alt_up`, `mvp_beta_fieldb_e2_of_s2`,
`mvp_beta_fieldb_of_s2`, `mvp_beta_key_okb_up`, the `hbeta`/`hbk` hypotheses of the copy field typing lemmas). Proof-only changes: `mvp_arg_c_closed`, `mvp_args_okb_arg_c`, `mvp_occurrence_eq0`,
`mvp_occ_inner_nil`, `mvp_keys_ok`, `mvp_key_consistent` (statement unchanged).

**New restrictions, all decidable.** (1) exactly one lambda over the inner occurrence; (2) its domain block-free
and closed (`no_ind_occ kn A && closedn 0 A`, as for `lam_occ_arg`); (3) the inner occurrence under the lambda is
a stage 2 inner occurrence (index-free container, fully applied, `nested_arg` arguments) and capture-free at
depth `S q` (so it does not mention the bound variable or a field variable); (4) gate class: the referenced copy
body is index-free and its sort is the codomain sort of the lambda and of the container parameter; (5) the
beta alternative: the reduct is a telescope of closed checked domains ending in a copy reference whose sort
passes `mvp_ufreeb`.

**ML2 is not in: where it stops.** `T := node : list (pbox (fun _ => list T)) -> T` is refused at recognition:
`mvp_inner_occ` asks `forallb (nested_arg kn) args`, and the argument `fun _ => list T` of the inner `pbox` is
neither a direct occurrence nor block-free. Accepting it is NOT one more class: the key of the middle container
then contains a reference to the copy of the innermost one, so the inner keys are no longer equal to their
uncompiled form (`mvp_occurrence_eq0` is what stages 2 and 3 rest on: inner keys are compiled by
`mvp_occurrence0`, which inserts no reference, and `mvp_base_inner` says that their base in `mvp_inner_keys` is
their base in `mvp_keys`). With three levels the enumeration of keys and the compilation of key arguments
become mutually dependent. Three ways to cut the knot, none started:
- (D1) append-only state-passing enumeration, structural on the term: visit fields in order, depth first; an
  occurrence first visits its key arguments (threading the list of keys found so far), compiles its key with
  the references to the copies already in the list, and is appended if absent. Inner keys come first by
  construction, bases never move (the list only grows at the end), no measure. `mvp_keys` becomes the final
  state; `mvp_keys_complete`, `mvp_keys_inv`, `mvp_base_inner` are replaced by invariants of the traversal.
- (D2) levels indexed by the height of the occurrence: `keys_at (S h) := dedup (keys_at h ++ keys of the
  occurrences of height <= h compiled against keys_at h)`, `mvp_keys := keys_at (S (max height))`. Closest to
  the present definitions (stage 2 is `h = 1`), but it recurses on a number computed from the block: it is a
  measure, not a budget that can run out, yet it has to be cleared against the "no fuel" rule.
- (D3) two passes: enumerate UNCOMPILED keys (recursive `mvp_occurrence0`, inner first, dedup), then compile
  each key by replacing inner occurrences by references to their base in that list. No mutual dependency, but
  it needs injectivity of the compile map on the enumerated keys to keep `NoDup (mvp_keys ..)`.
In all three the tau side needs `tau_inner_ref_interp` by induction on the depth (it already takes the depth
and the environments as arguments; what is missing is the hypothesis `mvp_occurrence0 = mvp_occurrence` for the
viewed occurrence), and `copy_arg_tgt`/`tau_args_of_capb` are unchanged (the gate classes read compiled keys).

### Item 3, run 9 stage 4: design of D1 (general-depth key enumeration), 2026-11-11

Coordinator decision: D1 (append-only, state-passing traversal, structural on the term, no measure). D2 is
not allowed; D3 only on a precisely stated obstruction recorded here. Stage-2-to-3 whole-compile theorem: yes, as
the by-product of the `_s3` freeze of step (b), no further frozen chain.

**Definitions (NestedMvpCompile.v, Section Compile).**
- `mvp_add k acc := if existsb (eqb k) acc then acc else acc ++ [k]` (append if absent).
- `mvp_occ_k K g q t` (Fixpoint, structural on `t`): the compiled key of the occurrence `t` at depth `q`
  AGAINST a key list `K`. Same shape as today's `mvp_occurrence`, but a key argument with an inner view
  `(n, t')` is compiled to the reference `o + (mvp_base_in K k' + ind')` where `(ind', k')` is the recursive
  `mvp_occ_k K g (n + q) t'` (today: `mvp_occurrence0`, which inserts no reference). The recursive call is on
  an argument of `t` or on the body of a lambda argument (nested recursion through `map` over the arguments;
  `firstn` is applied to the mapped list, not to the arguments, so the guard sees subterms). Non-recursive
  companion `mvp_arg_k K g q cs a` with the unfolding lemma `mvp_occ_k_eq` (today's shape, via `mvp_inner_view`).
- `mvp_visit acc g q t` (Fixpoint, structural on `t`): if `t` is an occurrence (`mvp_iocc && g <=? q`), fold
  over its arguments, visiting the inner view `(n, t')` of each one at depth `n + q`; then `mvp_add` the key
  `mvp_occ_k acc' g q t` computed against the state `acc'` reached after the arguments. The fold runs over all
  arguments; an index argument is block-free and has no inner view (lemma), so only key arguments act.
  `mvp_visit_args` is the fold alone (the arguments of a field occurrence, not its own key).
- Two phases over the fields of all constructors, in the order of today's definitions:
  `mvp_inner_keys := fold of mvp_visit_args from []` (phase 1, every inner key at every depth, innermost first),
  `mvp_keys := fold of (add (mvp_occ_k acc g i field)) from mvp_inner_keys` (phase 2, the field keys).
  The two phases keep today's order exactly at depth <= 2 (all inner keys of all constructors, then the field
  keys), so the targets of stage 2/3 blocks do not move. Bases never move: every step only appends.
- `mvp_arg_c g q cs a` and `mvp_occurrence g q t` keep their text, with `mvp_occ_k mvp_keys` in place of
  `mvp_occurrence0` and `mvp_base_in mvp_keys` (= `mvp_base`) in place of `mvp_base_in mvp_inner_keys`.
  Lemma `mvp_occ_k_keys : mvp_occ_k mvp_keys g q t = mvp_occurrence g q t`.

**Invariants (proved by induction on the term, `term_forall_list_ind`).**
- Reachability `mvp_reach g q t q' t'` (inductive Prop): reflexive, and a step from an occurrence `t`
  (`mvp_iocc && g <=? q`) to the inner view `(n, t')` of one of its key arguments at depth `n + q`.
  `mvp_reach_s` is the strict version (at least one step).
- (P) prefix: `mvp_visit acc g q t = acc ++ ext`, same for `mvp_visit_args` and the phase-2 step.
- (B) base stability: `In k K -> mvp_base_in (K ++ E) k = mvp_base_in K k` (first match; no NoDup needed).
- (C) coverage: `mvp_covered K g q t := forall q' t', mvp_reach_s g q t q' t' -> exists ind k,
  mvp_occ_k K g q' t' = Some (ind, k) /\ In k K`.
- (S) stability: `mvp_covered K g q t -> (forall k, In k K -> mvp_base_in K' k = mvp_base_in K k) ->
  mvp_occ_k K g q t = mvp_occ_k K' g q t`; corollary: coverage is preserved by extension.
- (V) visit: after `R := mvp_visit acc g q t`, `mvp_covered R g q t` and (occurrence) the key `mvp_occ_k R g q t`
  is in `R`; after `mvp_visit_args`, coverage.
- (N) `NoDup acc -> NoDup (mvp_visit acc ..)` (by `mvp_add`); hence `NoDup mvp_inner_keys`, `NoDup mvp_keys`.
- Characterisation `mvp_keys_eq : mvp_keys = mvp_dedup (mvp_inner_keys ++ concat (.. mvp_ctor_keys ..))`,
  i.e. today's defining equation, from (S) (each field key computed during phase 2 against the current state
  equals `mvp_occurrence` against the final list) and `fold of mvp_add from acc = mvp_dedup (acc ++ l)` for a
  NoDup `acc`. Every existing proof that unfolded `mvp_keys` rewrites with `mvp_keys_eq` instead.
- Inner-first order: a reference produced in a key points at a key that was in the state when the key was
  computed, hence strictly earlier (by (P)); `NoDup` follows from (N) as above.

**What replaces each removed lemma.**
- `mvp_keys_inv` (key = field occurrence or depth-1 inner occurrence): a key is `mvp_occurrence g q' t'` for a
  `t'` reachable (`mvp_reach`) from a field occurrence of a constructor (field position `i`, `g = mvp_first_occ`).
- `mvp_keys_complete`: unchanged statement (field occurrence keys), proof through `mvp_keys_eq`; new
  `mvp_keys_complete_reach`: the key of every reachable occurrence is in `mvp_keys`.
- `mvp_inner_keys_inv` / `mvp_inner_keys_complete`: the same with `mvp_reach_s` and `mvp_occurrence` (the
  compiled key) in place of the depth-1 view and `mvp_occurrence0`.
- `mvp_base_inner`: no longer needed by the compile (references use `mvp_base` directly); kept as the (B)
  instance for the `_s3` equality.
- `mvp_occurrence_eq0` / `mvp_inner_occ_arg`: replaced by the recursive reading; the tau lemma
  `tau_inner_ref_interp` becomes an induction on the inner occurrence, its inner case being the inner case of
  `tau_container_field_transfer` one level down.

**Staging.** 4a: D1 compile with the present (non-recursive) recogniser: same keys and targets as stage 3,
every downstream proof ported (green, acceptance unchanged). 4b: recursive `mvp_inner_occ` (today's kept as
`mvp_inner_occ_s3`, old -> new), tau induction, ML2 and neighbours. 4c: `_s3` freeze and
`mvp_compile = mvp_compile_s3` under "every inner occurrence of the source has `nested_arg` arguments".

**Revision during implementation (stage 4a, as built).** Phase 2 is NOT a fold: `mvp_keys` keeps its text
`mvp_dedup (mvp_inner_keys ++ concat (.. mvp_ctor_keys ..))`, and the references inside keys are taken against
`mvp_inner_keys` (phase 1 result), not `mvp_keys`: `mvp_arg_c` uses `mvp_occ_k mvp_inner_keys` and
`mvp_base_in mvp_inner_keys`, so `mvp_occurrence_k : mvp_occurrence = mvp_occ_k mvp_inner_keys`. No circularity
(phase 1 does not read `mvp_keys`), `mvp_keys_eq` is not needed (definitional), `mvp_base_inner` keeps its
statement (proof now uses `mvp_inner_keys_nodup` from (N)), and downstream unfoldings of `mvp_keys` are untouched.
`mvp_visit_arg` is defined in the inline (non-`mvp_inner_view`) form so that `mvp_visit_eq` is by conversion;
the view form is the lemma `mvp_visit_arg_view`. Proved in NestedMvpCompile.v: `mvp_occ_k_eq`,
`mvp_occurrence_k`, `mvp_occ_ind` (term induction through key arguments and lambda bodies), `mvp_step`,
`mvp_reach` (+ `_trans`, `_inv`), `mvp_closed_keys`, `mvp_covered`, `mvp_base_in_app` (B), `mvp_occ_k_stable` (S),
`mvp_closed_ext`/`mvp_covered_ext`, `mvp_add_*`, `mvp_fold_app` (P), `mvp_visit_spec` (V+N), `mvp_visit_args_spec`,
`mvp_fields_visit_spec`, `mvp_inner_keys_spec`, `mvp_inner_keys_nodup`, `mvp_inner_keys_complete0`,
`mvp_inner_keys_inv0` (reach form), `mvp_step_inner_s3`/`mvp_reach_inner_s3` (collapse while the recogniser is
s3), `mvp_occ_k_r9`, and the 4a equalities `mvp_inner_keys_eq_s3 : mvp_inner_keys = mvp_inner_keys_s3`,
`mvp_arg_c_eq_s3`, `mvp_occurrence_eq_s3` (old definitions kept as `mvp_inner_keys_s3`, `mvp_arg_c_s3`).
Restated (NestedMvpTarget.v): `mvp_inner_keys_complete` takes `mvp_occurrence .. (n+i) t'` instead of
`mvp_occurrence0` (proof via `mvp_inner_keys_complete0`); `mvp_inner_keys_inv`, `mvp_keys_inv` keep their old
statements, proved from the reach form plus the s3 collapse (to be generalised in 4b); the old occurrence0
inverse is kept as `mvp_inner_keys_s3_inv`; new `mvp_step_closed`, `mvp_reach_closed`, `mvp_inner_keys_ok`.

### Item 3, run 9 stage 4 DONE (D1, general depth), 2026-11-11

Commits: `01f6eb5a5` (design note), `a3e009324` (4a: traversal, recogniser unchanged), `004232bbd` (key
inverse in reach form), `8f79a3ec6` (tau inner reference by induction), `c9fa06d7d` (4b: recursive
recogniser, ML2 / three-level tests).

**Accepted now** (`ModelNestedEnvTests.v`, all `vm_compute`): ML2 `list (pbox (fun _ => list T))`
(`r9_ML2_keys`, `r9_ML2_accepted`: verdicts (true,true,true), hand block T, L1 (list T), P (pb : nat -> L1),
L2 (list P) accepted, target equal to the hand block under `r9_shape`, `mvp_copies_validb`, `tau_block_okb`,
closed gate `mvp_nested_okb` still false), `list (list (list T))` (`r9_D3_accepted`, keys list T / list L1 /
list L2, hand block T, L1, L2, L3), `pbox (fun _ => list (list T))` (`r9_PL2_accepted`, hand block T, L1, L2,
P). Sharing at depth: `r9_deep_shared` (a deep key shared with a shallower field in either order; the keys
of `list (list T)` + `list (list (list T))` equal those of `list (list (list T))`). Refused neighbours
(`r9_s4_refused`): `list (pbox (fun _ => T))`, `pbox (fun _ => pbox (fun _ => T))`, two lambdas,
`list (pbox (fun _ => pbox (fun _ => T)))`. Previous targets (`r9_s4_prev`): on MK, ML1 and a mixed
stage 3 block the traversal gives exactly `mvp_inner_keys_s3`; the MK / ML1 hand-block equalities and an
r9 block's `mvp_compile = mvp_compile_r9` still hold. The old tests `r9_refused_neighbours` and
`r9_ML1_refused` were removed: three of their refused cases are now accepted (on purpose), the others moved
to `r9_s4_refused`.

**Recogniser (NestedMvpIContainer.v).** `mvp_inner_occ` is a Fixpoint: the arguments of an inner occurrence
are `nested_arg`, an inner occurrence, or one lambda (closed, block-free domain) over an inner occurrence
(the argument test is inline and convertible with `nested_arg || mvp_inner_x`). Frozen: `mvp_inner_occ_s3`,
`mvp_lam_inner_occ_s3`, `mvp_inner_x_s3`, `mvp_key_arg_x_s3`, `mvp_iocc_s3`, with old-implies-new lemmas
`mvp_inner_occ_of_s3`, `mvp_lam_inner_occ_of_s3`, `mvp_inner_x_of_s3`, `mvp_key_arg_x_of_s3`,
`mvp_iocc_of_s3`. `mvp_inner_occ_inv` restated (arguments `nested_arg || mvp_inner_x`); the old statement is
`mvp_inner_occ_s3_inv`. `mvp_inner_occ_arg` (the depth-2 fact, false now) deleted; new
`mvp_inner_occ_iocc`. Decidable restrictions kept: inner occurrences index-free containers with exactly
npars arguments, capture-free (see below), at most one lambda per level.

**Compile (NestedMvpCompile.v).** As in the "Revision during implementation" paragraph: `mvp_occ_k K`,
`mvp_visit`, `mvp_visit_arg` (inline; view lemma `mvp_visit_arg_view`), `mvp_visit_args`, `mvp_fields_visit`,
`mvp_ctor_visit`, `mvp_inner_keys` (fold, append-only, starts from `[]`), `mvp_arg_c` references
`mvp_occ_k mvp_inner_keys` / `mvp_base_in mvp_inner_keys`, `mvp_occurrence_k`. Invariants proved:
`mvp_visit_spec` (extension + closure + NoDup), `mvp_inner_keys_spec`, `mvp_inner_keys_nodup`,
`mvp_inner_keys_complete0`, `mvp_inner_keys_inv0` (reach form), `mvp_occ_k_stable`, `mvp_closed_ext`,
`mvp_base_in_app`, `mvp_reach_pres`. Bases never move: inner keys are a prefix of `mvp_keys`
(`mvp_base_inner`, same statement, NoDup now from `mvp_inner_keys_nodup`). No measure, no height.

**Stage 3 -> 4 whole-compile statement** (decision 2, by-product of the D1 step (b), no third frozen chain):
`mvp_src_s3` ("every inner view below a field is an `mvp_inner_occ_s3`"), `Theorem mvp_inner_keys_eq_s3 :
mvp_src_s3 -> mvp_inner_keys = mvp_inner_keys_s3`, `mvp_arg_c_eq_s3`, `mvp_occurrence_eq_s3`; together with
`mvp_iocc_of_s3` and the unchanged text of `mvp_keys` / copies this gives the stage 3 compile on stage 3
blocks. It is stated componentwise, not as one `mvp_compile = mvp_compile_s3` equation (there is no
`mvp_compile_s3` definition by decision 2). The K1 and R9 invariance theorems are unchanged.

**Removed / restated lemmas.** Removed: `mvp_keys_inv` and the 13-component `mvp_inner_keys_inv` (Target;
false at depth > 2), `mvp_inner_occ_arg`. Replaced by `mvp_keys_inv_reach` (a key is the occurrence at a
`mvp_reach` descendant of a field) and `mvp_inner_keys_inv0`. Restated: `mvp_inner_keys_complete` (hypothesis
on `mvp_occurrence`, not `mvp_occurrence0`), `tau_inner_copy_ref` (same), `tau_inner_ref_interp` (now
`forall t, tau_ref_stmt cert capscopies t`, by induction `mvp_occ_ind`, conclusion boxed in `Box` because `≡`
is SProp; coverage hypothesis over `mvp_step`/`mvp_reach`), `tau_container_field_transfer` (its `hinn` is
the reach-form coverage). Consumers ported: `mvp_key_consistent` (CtorTyping, via `mvp_reach_typed`),
`mvp_occurrences_okb_bounded` (ModelNestedEnv, via `mvp_reach_pres`). Public statements unchanged.

**Verified.** Whole setmodel build `MKALL_EXIT=0` at `c9fa06d7d` (fresh rebuild of the changed files and
dependents); `Print Assumptions` of the 17 public theorems: 60 names, 27 `Z.*` + 33 primitive; no
Admitted/admit/Axiom/Parameter in the diffs.

### Item 3, run 11 stage 3: M1 measured, design note for normalization interleaved with copies, 2026-11-11

**RESUME HERE (run 18: M3b DONE; real block re-measured; let-in (ii) DEFERRED, 2026-11-11).**
Commit `360d31930` (M3b stage 2) plus the docs commit of this run.
- M3b stage 2 (`360d31930`), all `old || new`, old forms frozen by name:
  - Hole arm open in parameters and captures. NestedMvpTarget: `mvp_hole_pctx caps := params ,,, nested_binders_context caps`,
    `mvp_hole_arg_p_at` / `mvp_hole_arg_p_mb` (+ `_inv`): round trip of `mvp_habs`, `closedu` of `a0` (no `closedn`),
    no indices, `mvp_sort_free`, `closedn 0`/`closedu 0`/inferred type, assumption + closedu + `mvp_wfctx_l` context,
    `mvp_check_x` under `pctx ,, hole`. `mvp_hole_x_mb := mvp_hole_arg_mb || mvp_hole_arg_p_mb`;
    `mvp_arg_capb := r14 || mvp_hole_x_mb`; frozen `mvp_arg_r17_capb`, lemma `mvp_arg_capb_of_r17`.
  - Table replay with block parameters: `mvp_tbl_dpred_at` / `mvp_tbl_dpredb` (+ `_inv`), replay under
    `params ,,, mvp_dctx (mvp_dpre Dl) ,, hole` with `H := mvp_hole_ref #|Dl| j`; `mvp_nokdb := redb || dredb || dpredb`;
    frozen `mvp_nokdb_r17`, lemmas `mvp_nokdb_of_r17`, `mvp_nokdb_of_nokb`.
  - Model: CtorTyping `copy_arg_tgt_hole_p` (dispatch in `copy_arg_tgt_g`); TauSource `tau_hole_p_arg`,
    `tau_hole_p_mem`, `tau_hole_p_typed/_inv/_not_copy/_not_lamcopy`, `tau_hole_x_not_copy/_not_lamcopy`,
    `tau_hole_p_of_mb`, `tau_tsat_sat_ctx_g`, `tau_dctx_sat_app`; `tau_nok_sound` generalised (parameter
    valuation `P := penv gt w mt Bs`, hypotheses `hXP`, `hPs`), old one kept as `tau_nok_sound_r17`.
    RESTATED internal lemmas: `tau_arg_g` (third disjunct), TauCorr Context `hnok` (extra premise
    `forall i, γ (#|D|+i) ≡ penv gt wt mt Bs i`, discharged in `tau_spec_beta` by `tau_ienv_shift`).
  - Tests (ModelNestedEnvTests, `vm_compute`): `r18_M3b_tbl` = (None, true, true, true, false) (fok vacuous on
    the empty table, `nested_tbl_okb []` false); `r18_M3b_env`: `mvp_env_okb_n` with entry true, `[]` false, wrong
    cert false, `_r16` false; `r18_previous`: M2, M3a, M3a with both tables true; `r18_M3b_neighbours`: key open
    in the earlier field `l` refused by the replay; `r17_neighbours` now (true,true).
  - WIDENING (inferred, flagged): the hole arm is reached through the shared `mvp_arg_capb`, so the frozen
    whole-gate forms (`mvp_env_okb`, `_n_r16`, ...) that call it widen too, as in stage 1. Observed:
    `par_accepted` was (false,false,false,true,false,true), now (false,true,true,true,true,true);
    `par_args_flag` was ([false],[false],[true],[true]), now all [true] (parameter-variable key `nbox n (Tree n)`
    accepted without the universe oracle). Comments in the tests record the old values.
  - `fullchain_g7.sh r18` at `360d31930`: all 8 directories status 0 but nothing rebuilt (already built by mkall,
    no upstream change); `tus`, `sharing` pass; `tnp` fails with the known `expected 15 PCUIC typing constructors, found 18` (not ours).
  - Checked: `mkall` exit 0; PA10 (17 public theorems): 60 names = 27 `Z.*` + 33 primitive; no
    Admitted/admit/Axiom/Parameter/fuel in the diff; public statements untouched.
- Real `typing` block, probes only (scratch `r21/H.v`, `HA.v`, `run1.sh`/`run1a.sh`; never the whole env):
  - Ten conjuncts (orc none, empty table): `[F;T;T;F;F;F;T;F;F;F]` unchanged. `copies_validb` (820 s) and
    `copy_capb` (693 s) are much slower than before (14-90 s): perf note, likely the new hole_p arm.
  - Keys (5): All_local_env, ctx_inst, case_side_conditions, case_branch_typing, primitive_typing_hyps.
  - `mvp_fields_okb` false lines: 10 (was 28): Prod 7, Lambda 8, LetIn 9, App 9, Fix 8, 9, 11, CoFix 8, 9,
    Conv 8. The 8 `All_local_env` fields and Case 15/16 now pass the field check (they fail later, below).
  - Per-constructor: shape and deps fail only at `type_Case` (let-in fields 10, 11); late fails Rel 5, Case 17,
    Proj 16/17, Fix 6-11, CoFix 6-10, Prim 6/8; lead fails Ind 10, Construct 12, Proj 15, Prim 9; indexed (res)
    fails Rel, Const, Ind, Case, Proj, Fix, CoFix, Prim.
  - Classified table (what blocks each now; precise failing check):

| fields | blocked by now | precise check |
|---|---|---|
| Prod 7, Lambda 8, LetIn 9, App 9 | class (c) | source field is a β-redex `(λ Σ Γ. lift_typing0 ..) #6 #5 (Judge ..)`, not `mvp_iocc`; certified normalization stops at ι on `Some term x` (constructor instance/parameter `term` vs `tUp term`) |
| Fix 8, 9, CoFix 8, 9 | arity-lift (E-β) | β refused: application node annotations vs lambda codomain `Type@{..}` |
| Fix 11 (NEW) | arity-lift (E-β) | certificate built: δ `on_obligation` accepted, then `mvp_nbeta` refuses: `sA`, `A` differ only in universes (same skeleton), `B`/`B'` differ (domain `Π context Π term Π term Type@{FixObligation.77}` vs the lifted `typing` lambda) |
| Conv 8 | other gate gap: `mvp_icontainer convSpec0` false | `ind_npars_rec` 4 vs `ind_npars` 5 (one nonuniform parameter) and let-in fields in 3 of 41 constructors; nothing to reduce, so no certificate applies |
| 8 `All_local_env` fields, Case 15/16 | key All_local_env: arity-lift then class (c) (as before) | `mvp_args_capb` arg 0 `λ Γ. lift_typing0 (λ..Up typing)`: constant `lift_typing0` in the key (no arm; δ only in the normalizing arm) |
| Case 10, 11 | let-in (DEFERRED) | `mvp_source_shapeb`, `mvp_deps_capb`, `mvp_norm_decl` (`decl_body = Some` refused) |
| key ctx_inst (Ind 10, Construct 12, Proj 15) | other gate gap (lead/index) | args pass with `ue = Some levels`; fails `mvp_copy_lead_cvb` and `mvp_beta_idx_okb` (all β fields pass); old class CONV + (c) |
| key primitive_typing_hyps (Prim 9) | needs a real oracle, then lead/β | args pass only under a permissive oracle (`mvp_par_arg_okb` needs `mvp_extb`, the Up needs `mvp_upb`); then `mvp_copy_lead_cvb` false, `mvp_beta_idx_okb` false, `prim_array_hyps` fields 2, 3 refused by `mvp_beta_fieldb` |
| keys case_side_conditions / case_branch_typing (Case 15/16) | key-argument gaps | telescope false; arg 1 is `λ.λ. Up(All_local_env (λ. lift_typing0 ..) #0)` (container of the block as key arg, no arm); case_branch_typing arg 2 binds `context` where the parameter says `list context_decl` (syntactic `A' == A`, needs δ) |

  - Certificates: none would be accepted on the real block now. Source-field certificates are read only by
    the normalizing arm (`mvp_nested_norm_okb`), which refuses the block at the let-in fields (Case 10, 11) before
    anything else; copy-field certificates (table arm) need `mvp_nested_cap_okb` on the unnormalized block, which
    fails at `fields_okb` (10 lines above). Field level: Fix 11 certificate replays 1 step then hits the β above;
    Conv 8 has no redex.
- Let-in (ii): DEFERRED (coordinator). Consumers Case 10, 11 also sit behind class (c). Scope found: source-shape
  check `mvp_source_shapeb` (NestedMvpTarget:248), the view language, the compiler, the τ pipeline, the
  normalizing pass (`mvp_norm_decl`, `nconv_ctx`/`tconv_ctx`, norm lemmas, strip pass), `mvp_deps_capb`.
- Next (decisions): (1) whether the widening of the plain gates through `mvp_arg_capb` is acceptable (else
  split a `_x`-only hole arm); (2) nonuniform container parameter + let-in container fields (`convSpec0`);
  (3) constants in key arguments (`lift_typing0`, `context`), i.e. δ in the cap gate; (4) perf of
  `copies_validb`/`copy_capb` on the real block.

Previous **RESUME HERE (run 17: M3a DONE; let-in (ii) blocked upstream; M3b stage 1 done, stage 2 needs the hole arm and the replay opened in the parameters, 2026-11-11).**
Commits `6f1cd8bb1` (M3a) and the run 17 stage 2 commit (M3b recogniser, docs).
- M3a (`6f1cd8bb1`). The copy-field replay now runs per field, under the earlier fields.
  - NestedMvpTarget (CopyChecks): `mvp_wfct` (the `mvp_wfc` fragment, target-free), `mvp_dok`, `mvp_dpre`
    (longest prefix of usable domain entries), the untrusted context `mvp_dctx` (sorts from `mvp_infer_l`),
    `mvp_tbl_dred_at`/`mvp_tbl_dredb` (replay under `mvp_dctx (mvp_dpre Dl) ,, hole`, checked by
    `mvp_wfctx_l` and `mvp_infer_xa`), `mvp_nokdb Dl := nokb-replay || D-replay`, `mvp_nokdb_of_nokb`,
    `mvp_tbl_dredb_inv`.
  - NestedMvpTarget (BetaChecks): per-field gate `mvp_tbl_fieldb`/`mvp_tbl_fieldsb` (walks the fields with the
    same `fd` as `mvp_beta_fieldsb`, domain list `fd ++ mvp_cap_doms caps`), `mvp_tbl_fok` (over keys and
    container constructors). Old implies new: `mvp_tbl_fok_of_okb`; `mvp_tbl_fok_nil`; `mvp_tbl_fok_key`.
  - Internal restatements (public statements unchanged): TauCorr `nok : list term -> term -> term -> bool`
    with `hnok` assuming membership of the domain entries; `tau_ifield_certb` uses
    `nok (fd ++ List.rev capTs)`; new `tau_dom_mem` (the membership part factored out of `tau_spec_beta`).
    TauCert: section hypothesis `mvp_tbl_okb` replaced by `mvp_tbl_fok` (after `hin`), `tau_copy_ifield(s)_certb`
    take the per-field facts. TauSource: old `tau_nok_sound` kept as `tau_nok_sound_r16`; new `tau_nok_sound`
    for `mvp_nokdb` (`tau_wfct_wfm`, `tau_wfct_wfc`, `tau_dctx_sat`, `tau_dom_g0`). `mvp_nokb` became
    `mvp_nokdb` in the TauSource/NewInd/Env statements; `nested_tau_cons_checked(_gen)` take `mvp_tbl_fok`.
  - ModelNestedEnv (Normalizing): `mvp_nested_tbl_okb := mvp_tbl_fok && cap`; run 16 frozen as
    `mvp_nested_tbl_okb_r16`, `mvp_env_okb_n_r16`, `nested_env_model_n_r16`; `mvp_nested_tbl_okb_of_r16`,
    `mvp_env_okb_n_of_r16`. `genv_checked_n` is textually unchanged (the table arm already read `genv_tbl_step`).
  - Tests: `r17_M3a_tbl`, `r17_M3a_env`, `r17_neighbours` (M3a accepted with the entry, refused without, refused
    by the r16 gate, refused with a wrong certificate; M2 accepted by both r16 and r17 gates; M3b refused).
- Let-in (ii): NOT done; it cannot flip anything alone. Probe `scratchpad/r18/L1.v` (M3a plus a closed let-in
  field `vdef _ t0 0 nat` at positions 0/1/2): every variant fails `mvp_source_shapeb` (NestedMvpTarget.v:248,
  every constructor field must be an assumption), which is the first conjunct of `mvp_nested_cap_checksb`
  (ModelNestedEnv:216) and also holds for the normalized block `md'` of the normalizing arm. The view language
  (`NestedSupportedTarget`, `nested_constructor_fields`) is assumption-only too. Extending
  `nb_env_model_cons_tele`/`tele_ceqv` to let-ins (the transport `teqv` already handles equal bodies) would also
  need `mvp_norm_decl` (returns `None` on a let-in), `nconv_ctx`/`tconv_ctx` (vass only) and the lemmas
  `nconv_it_mkProd`, `nconv_wf`, `nconv_sorts`, `mvp_norm_on_constructor`, `mvp_norm_cover`,
  `mvp_norm_on_inductive`, `mvp_norm_fields`, `nconv_tconv`, the strip pass, and then let-in fields through
  the view/compile/tau pipeline. DECISION NEEDED (scope).
- M3b stage 1 (this commit). NestedMvpIContainer: `mvp_opq_arg := mvp_opq_arg_r16 || mvp_opq_arg_p`
  (`mvp_opq_arg_p`: `fun x : A => t`, `A` block-free, `t` mentions the block, no closedness), frozen
  `mvp_opq_arg_r16`, `mvp_key_arg_x_r16`, lemmas `mvp_opq_arg_of_r16`, `mvp_key_arg_x_of_r16`. The recogniser
  is only a filter (the cap gate checks the abstracted key). On a field accepted before, `mvp_iocc` is
  unchanged (the new disjunct needs a block-mentioning argument, which the old gate accepted only through the
  old recogniser), so previous targets are unchanged; as at run 14 no `_eq` lemma through the compiler.
  - Test `r17_M3b_keys`: M3b now has one key and `mvp_fields_okb` is true.
  - Measurement pins changed: `NestedMvpReannotTests.ra_typing_rec_sorts`/`ra_typing_cap_sorts` (the refused
    native block now has 5 keys instead of 2: All_local_env, ctx_inst, case_side_conditions,
    case_branch_typing, primitive_typing_hyps; rec sorts placeholder [F;F;T;T;T] / reannot all T; cap sorts
    placeholder all T / reannot all F).
  - Probe `scratchpad/r19/M3b.v` with the entry `(r17_sf key, r17_cert)`: of the eleven cap-check conjuncts
    only `mvp_copy_capb` is false, and inside it only `mvp_args_capb` (the hole arm `mvp_hole_arg_at` requires
    `closedn 1 a0`; M3b's abstracted key mentions the parameter `n`). `mvp_beta = None`, the certificate
    reduces, and `mvp_tbl_fok` is false (the replay `mvp_tbl_dred_at` requires `ind_params = []`).
- M3b stage 2 (NOT started; plan, no trust change): (1) a hole arm open in the block parameters and the
  captures: check `a0` with `mvp_check_x` under `md.(ind_params) ,,, nested_binders_context caps ,, hole`
  (hole reference `mvp_hole_ref #|caps| j`, already the form used), with a `mvp_wfctx_l` check of that context
  in `D`; consumers `copy_arg_tgt_hole` (NestedMvpCtorTyping ~2700: simpler, no weakening step),
  `tau_hole_arg`/`tau_hole_mem`/`tau_hole_inv`/`tau_hole_of_mb` (ModelNestedTauSource 245, 403, 713, 764: need
  `sat_ctx` of the parameters and captures under `Ecap`, from `tau_cap_env_pars`/`penv` and `cs_fit`); old arm
  frozen, `old || new`. (2) the table replay with parameters: the field valuation must also cover the block
  parameters (extend the `hnok` membership hypothesis past `fd ++ rev capTs`), replay under
  `params ,,, D-prefix ,, hole`. Each is a few hundred lines in TauSource/CtorTyping.

**RESUME HERE (run 16 stage 5, probes only: synthetic M3 measured, 2026-11-11).**
Probe `scratchpad/r17/M3.v` (not committed). Container `zall (A : Type0) (P : A -> Type0) : list A -> Type0`
(`znil`, `zcons (a : A) (p : P a) (l : list A) (v : zall A P l)`); constant
`odt := fun (P : nat -> Type0) (k d : nat) => P k` (stands for `on_def_type`).
- M3a: `T := leaf | node (l : list nat) (v : zall nat (fun d => odt (fun _ => T) 0 d) l)`.
  - Nine of the eleven cap conjuncts are true, including `mvp_copy_capb` (the run 15 hole arm accepts the
    opaque key). `mvp_copies_validb` is false without the table, as expected. Note: the probe's
    annotations must use `Sort.sort_of_product` sorts; `mvp_infer_xa` compares sorts syntactically.
  - The copy field `P a` specialises to `(fun d => odt (fun _ => T) 0 d) a`. The certificate
    `nc_seq nc_beta (nc_seq (nc_fun (nc_fun (nc_fun nc_delta))) (nc_seq (nc_fun (nc_fun nc_beta))
    (nc_seq (nc_fun nc_beta) (nc_seq nc_beta nc_beta))))` reduces it to `tInd tg 0`.
  - With that entry, `mvp_nested_cap_okb (ft := table)` is TRUE, but `mvp_tbl_okb` is FALSE, so
    `mvp_env_okb_n` refuses.
  - Reason: the field is OPEN (it mentions the earlier field `a`), and the stage 3 replay checker
    requires `closedn 1` after hole abstraction, i.e. typing under the hole alone. M2's field was closed.
- M3b (block parameter `n : nat`, key `fun d => odt (fun _ => T n) n d`): `mvp_keys` finds no key and
  `mvp_fields_okb` is false. So a key that is open in the block parameters is refused before the hole arm
  is reached. The approved hole-arm widening alone does not reach M3b; the key enumeration and
  `mvp_fields_okb` would have to accept parameter-open keys too. Not attempted.
- Design for M3a (not implemented):
  - Give `nok` the field domain list: `nok D t t'`, where `hnok` assumes
    `forall i B, nth_error D i = Some B -> mvp_wfc 0 B -> γ i ∈ interp B`. Factor this membership out of
    `tau_spec_beta`, which already proves it for `fd ++ rev capTs`.
  - Replay under `hole :: map vass D` for the closed domain entries.
  - Move the gate check from the per-table `mvp_tbl_okb` into a per-field recursion mirroring
    `mvp_beta_fieldsb`'s `fd` (`mvp_beta_fdoms fd cd q`, `mvp_beta_spec k q dc`), and thread it through
    `tau_copy_ifields_certb`.
  - This restates the stage 3 internal lemmas (`mvp_nokb`, `tau_nok_sound`, `tau_spec_beta`'s `nok`
    disjunct); public statements are unchanged.

**RESUME HERE (run 16: decision 3 option (i) done, opaque-key M2 accepted under `_n`, 2026-11-11).**
Commits `18b957db3` (stage 1), `fe3d3ac5e` (stage 2), `1a0a18448` (stage 3), `71ddda873` (stage 4).
*Correction to run 15 stage 3:* for M2 `mvp_beta tg sfld = None`. The specialised copy field is
`App(Lam(Case ..), O)` and `mvp_beta_leaf` needs a `tInd target` head after the lambda body, so the field
is NOT β-recognised. The hook therefore sits on the `None` branch.
- Stage 1 (NestedMvpCompile). `Class mvp_ftab := { mvp_ftl : list (term × mvp_nc) }` with the default
  instance `mvp_ft_nil` (empty table) and `mvp_ftcert t` (lookup by `==` on the specialised field). In
  section Compile, `{ft}` and `mvp_fix_red t`: `mvp_beta` if `Some`; else, if the table has an entry `c`
  and `mvp_nred (lookup_global Σ) c t = Some t'`, then `t'`; else `t`. The mk_fixed arm of
  `mvp_copy_field_m` uses it. The old function is frozen as `mvp_copy_field_m_r15`. Lemmas
  `mvp_copy_field_m_noentry` (no entry gives r15) and `mvp_copy_field_m_nil` (empty table gives r15, by
  conversion). The table is consulted only on the `None` branch of `mvp_beta` (narrower than the ruling
  allows). `Some` + table is not implemented because M2 does not need it.
- Stage 2 (typing, generic in ft). `NestedMvpNorm` soundness now only needs
  `lk k = Some d -> lookup_env Σ k = Some d` (`mvp_lk_weak` gives it from the old hypothesis); this is
  needed because `lookup_global D` is a prefix of `Σt`. New `NestedMvpNctConv.v`: `ncv_rel` (field
  targets pairwise convertible in every context) and `nct_conv` (`nested_constructor_typed` is stable
  under it and under context conversion). `ncv_rel_nconv`, `ncv_rel_mvp_fields`, `ncv_rel_prepend`.
  CtorTyping: the old copy-constructor proofs are kept for `mvp_copy_constructor_r15`
  (`copy_ncc_typed_r15`, `copy_ncc_indices_r15`, `copy_fields_typed` on `_r15` fields). The new
  `copy_ncc_typed`/`copy_ncc_indices` (same statements) transport by `copy_field_conv`, where the
  certificate case is `mvp_nred_sound` in `Σt`. Reason: M2's only field is a lead field, and the literal
  lead-context invariants of `copy_fields_typed` do not survive a rewrite. `{ft}` is threaded through
  NestedMvpTarget, CtorTyping, BodyCheck, ParsFit, GenericBlockRealization.
- Stage 3 (model). `NestedMvpInferX.mvp_infer_xa` is `mvp_infer_x` plus `tApp`, sound, with
  `mvp_infer_xa_hole_sound`; `mvp_infer_x` is unchanged. NestedMvpTarget adds the replay checker
  `mvp_tbl_red_at`/`mvp_tbl_redb`, `mvp_nokb`, and the gate conjunct `mvp_tbl_okb`.
  - `mvp_tbl_red_at` abstracts the target occurrence with the untrusted `mvp_habs` (round trip checked).
    It then requires `closedn 1`, `closedu`, a block without parameters, an index-free hole body and
    `mvp_sort_free`, types the term under the hole binder with `mvp_infer_xa` in `lookup_global D`, and
    replays the certificate there (result substituted back must equal the target field).
  - `mvp_tbl_okb_nil`: vacuous at the empty table.
  TauCorr: the ik_fixed arm of `tau_ifield_certb` gains `|| nok (tau_spec q tc) tt` with the semantic
  hypothesis `hnok` (old behaviour: `nok := fun _ _ => false`). TauSource: `tau_nok_sound` realizes
  `mvp_nokb` by replaying the certificate in `Σr`/`g0` (`mvp_nred_typed`, `realized_sound_in`) with the
  hole interpreted by the target body (`tau_direct_small`). TauCert handles the entry using `htbl`.
  The closed-gate path (MvpCorr, SourceTransfer, NewInd, Env WithOrc1/2 closed lemmas) takes
  `hftnil : mvp_ftl = []`. `nested_tau_cons_checked(_gen)` take `mvp_tbl_okb`, discharged at nil.
- Stage 4 (ModelNestedEnv, Normalizing). The run 15 gate, interpretation and theorem are frozen as
  `mvp_env_okb_n_r15`/`genv_checked_n_r15`/`nested_env_model_n_r15`. New arm
  `mvp_nested_tbl_okb ncs := mvp_tbl_okb && mvp_nested_cap_okb` at `ft := mvp_ft_of = {| mvp_ftl := ncs |}`.
  The certificate table `ncs` doubles as the copy-field table, so public statements are unchanged.
  `mvp_env_okb_n := (run 15 alternatives || new arm) && rest`. Lemmas `mvp_env_okb_n_of_r15`,
  `genv_checked_n_r15_eq` (previous models unchanged), `nested_block_n_r15`, `nested_env_model_n`.
- Milestone. `ModelNestedEnvTests.r16_M2_tbl`/`r16_M2_env` (vm_compute):
  - `mvp_beta = None`;
  - the new arm is true with `[(sfld, nc_seq nc_beta nc_iota)]` and false with `[]`;
  - the run 15 alternatives are false for both tables;
  - `mvp_env_okb_n` is true / false on `M2 :: envZ`.
- Deviations: the hook is on the `None` branch only. The table is keyed by the key-specialised copy
  field, not by a (key, field) pair. The replay needs a block without parameters and an index-free
  hole body (M3 needs open-in-params: the next item).
- Next: widen the hole arm (a0 open in the parameters; old arm frozen, `old || new`), then M3, let-in
  (ii), then re-measure.

**RESUME HERE (run 15 stage 3, docs only: decision 3 needs a ruling, 2026-11-11).**
Before starting decision 3 I read `mvp_copy_field_m` (NestedMvpCompile.v:2731). For M2 the copy field
`tApp key' O` *is* recognised by `mvp_beta`: it β-reduces to `match O with O => T | S _ => nat end`.
So `mvp_beta` returns `Some`, not `None`, and the agreed hook ("freeze `mvp_copy_field_m` as `_r13`,
change only the branch where `mvp_beta` returns `None`") never fires on M2. The ι step has to be applied
*after* a successful β. That means changing the `Some` branch as well, i.e. the β-field reading of
existing accepted blocks, unless it is guarded, e.g. normalize only when the β-reduct is not already a
view (`mvp_view_of_term` gives no container/product) and the table has an entry for (key, field).
Ruling needed: (i) allow the hook on the `Some` branch, guarded by a table entry, so blocks without
an entry are unchanged; or (ii) let the certificate replace β altogether for keyed fields (cert = β;ι
through `mvp_nred`). No code was changed for decision 3. Fullchain `r15` at `ab79f46df` rebuilt only the
two setmodel test files `NestedMvpReannotTests.v` and `NestedMvpElabTests.v`. All other directories were
up to date: mkall had already built the setmodel sources and nothing outside setmodel changed. tnp fails
with "expected 15 PCUIC typing constructors, found 18", the same failure as in r13s2/r14s2 (pre-existing,
unrelated); tus and sharing pass.

**RESUME HERE (run 15 stage 2: (K') done through option (a); opaque key M2 passes the capture check, 2026-11-11).**
Stage 1 (`de57b1a24`): new file `NestedMvpInferX.v` with a second inferencer. `mvp_infer_l` is structural
(tRel, tSort if `ws s`, tProd, tLambda, tApp, tConst, tInd, tConstruct). `mvp_infer_x` adds tLambda and tCase on
top and falls back to `mvp_infer_l`. `mvp_infer_x_sound` and `mvp_check_x_sound` hold in any well-formed context
and use no fuel. Documented tCase restrictions: the inductive is looked up in the environment; the predicate
and branch contexts contain assumptions only; the side conditions are checked as booleans (`mvp_case_side`:
npars, `wf_predicateb`, instance oracle, `wf_local` of the predicate context by the inner layer, names,
elimination, relevance, `ctx_inst` of params and indices by the inner layer, not cofinite, no eta);
`wf_branchesb`; each branch type has its sort checked by the inner layer and is reduced by one head β
(`mvp_nbeta`, certificate-free); the result is the head β-reduct of `case_type`, which in practice means no
indices. The scrutinee, the return type and the branch bodies are typed by the full layer. The old
`mvp_infer`/`mvp_check` are untouched, and the gate uses `old || new`. Tests: `NestedMvpInferXTests.v`.
Stage 2 (this commit): the gate arm for opaque keys is the hole arm. `mvp_hole_arg_mb` (NestedMvpTarget)
abstracts a direct reference `H = mvp_hole_ref m j` to an original body: the untrusted `mvp_habs` computes
`a0`, the gate checks the round trip `subst [H] 0 a0 == a`, `closedn 1`/`closedu` of a0, `ind_indices b = []`,
`mvp_sort_free (ind_sort b)`, closedness of the parameter type, and `mvp_check_x (lookup_global D) mvp_mono_inst
mvp_sort_free [mvp_hole_decl (ind_sort b)] a0 (lift0 1 T@[ui])`. `mvp_arg_capb := mvp_arg_r14_capb ||
mvp_hole_arg_mb` (old body frozen as `mvp_arg_r14_capb`). Typing side: `copy_arg_tgt_hole` (CtorTyping)
moves the hole typing to Σt (`typing_fixed`, `mvp_typing_swap`), weakens it to `params ,,, Γc`
(`weakening_typing`) and substitutes H (`substitution0`, with H typed by `mvp_type_ind_src` and the swap).
Model side (ModelNestedTauSource): the semantic form `tau_hole_arg` is added to `tau_arg_g` as
`tau_arg_r14 \/ tau_hole_arg` (the old disjunction is frozen as `tau_arg_r14`). `tau_arg_g` now depends on φ,
and so do the internal lemma statements `tau_key_args`/`tau_dargs` that mention it. Membership is
`tau_hole_mem`: `interp_subst0` with the hole valued as `interp g' H` (a small set by `tau_direct_small`),
then `tau_free_interp` at level 1 and `realized_sound_in` under `[hole]`. `tau_hole_of_mb` gets the typing in
`(Σr,φ)` from `mvp_check_x_hole_sound` (structural guard correct and `comparison_positivity_stable` are passed
explicitly) and moves it to Σt with `weakening_env_typing_lookup` and `tau_lookup_agree`. `tau_hole_inv`,
`tau_subst_ind_hole`, `tau_hole_not_copy` and `tau_hole_not_lamcopy` rule out the hole arm in the inner-copy
consumer: a target-free a0 can produce a target reference only through the hole, and H names an original body
while copies come after the originals. Test `r15_K_M2` (ModelNestedEnvTests): on the M2 key, the r14 arms
give false while `mvp_args_capb` and `mvp_copy_capb` give true. `mvp_copies_validb` is still false (the copy
field `key' O` needs ι, decision 3). Probe `r15/M2f.v`: the 11 conjuncts are `(t,t,t,t,F,t,t,t,t,t,t)`.
Current limits of the hole arm: one hole (a single original body j per argument), parameter type closed,
target-free part typed in the empty context plus the hole (enough for M2; M3 needs a0 open in parameters).
Verified: mkall `MKALL_EXIT=0`, pa10 60 names (27 `Z.*` + 33 primitive). Next: decision 3.

**RESUME HERE (run 14 stage 3: option (b) for (K') blocked on typing STRENGTHENING; no code change, decision needed, 2026-11-11).**
The coordinator chose option (b): type the key arguments from the source declaration. This was investigated
before writing any code. Finding: (b) needs a typing-strengthening lemma, and neither PCUIC nor setmodel in
this fork has one.
- The source typing that `hon` gives. `on_cargs` (common/theories/EnvironmentTyping.v:2054) is
  `sorts_local_ctx (arities_env Σ kn md) md.(ind_params) cstr_args`. So the field `C key` is typed in
  `Σs ;;; params ,,, Δ`, where `Δ` holds the fields BEFORE it. Inverting `tInd C ui args` then types `key`
  in that same context `params ,,, Δ`.
- What the consumers need. `copy_arg_tgt_g` (NestedMvpCtorTyping.v, Section Copy) needs
  `Σt ;;; params ,,, Γc |- a : p@[ui]` (and `copy_arg_src` needs the `Σs` form), where `Γc` is the capture
  telescope of the key. Since the copy is a separate inductive parametrized by `params ,,, Γc`, the earlier
  fields `Δ` must be removed. That step is strengthening, even when `key` is closed.
- There is no strengthening lemma anywhere. PCUICClosedTyp.v:703 says the closedness preservation it would
  need is DROPPED ("this fork has no red1_ind_all"). The setmodel files avoid strengthening on purpose
  (NestedMvpInfer.v header: "mvp_infer_sound ... replaces strengthening"; NestedCaptureTyping.v,
  NestedCaptureRenaming.v, NestedMvpILead.v, NestedMvpCompile.v:580 and NestedMvpTarget.v:2034 say the same).
- What (b) can do without strengthening, called (b0). It only applies when `Δ = []`, that is when the
  container field is the FIRST constructor argument and its whole type is the `tInd` (and `Γc = []`). That
  covers synthetic M2 (`node : zbox key -> T`), but not M3 and not the real block. In the real block, keys
  such as `ctx_inst [fun Γ t T => typing Σ Γ t T; Γ]` come after other fields and are open in the parameters.
- Options for the coordinator:
  - (a) Extend `mvp_infer`/`mvp_check` with `tLambda` and `tCase`. The soundness proof works in any context,
    so no strengthening is needed. Cost: the `type_Case` soundness proof (predicate context, branches,
    `ctx_inst`, `wf_predicate`/`wf_branches`), decidable and with no fuel. This covers every key shape that
    is built from these constructors. Keys that go through constants need `tConst`, which `mvp_infer`
    already handles when the type is syntactic.
  - (b0) As described above. Cheap, and acceptance only grows (`old || new`), but it reaches M2 only.
  - (s) Prove typing strengthening for this fork. This is research-level here: there is no reduction theory,
    and conversion would also have to be strengthened.
- Also not done: the `_eq` lemma saying that (K) leaves compiled targets unchanged. It is not cheap,
  because `mvp_iocc` is used deep inside `mvp_compile`, so stating it needs a frozen copy of the compiler
  (or a congruence proof through it). A local `mvp_iocc_r13 = mvp_iocc` lemma alone does not give target
  equality.
- Decision 3 (copy-field normalization), restriction (ii) and the real-block re-measurement were not started,
  because their milestone (opaque-key M2) depends on (K').

**RESUME HERE (run 14 stage 2: (K) key recognizer DONE; opaque M2 blocked on key-argument TYPING, decision needed, 2026-11-11).**
Decision 2 of run 14.
- NestedMvpIContainer.v: `mvp_opq_arg kn a` accepts `tLambda _ _ _ A _ t` when `A` is block-free and
  `closedn 0`, `t` is `closedn 1`, and `t` mentions the block.
- `mvp_key_arg_x := mvp_key_arg || mvp_inner_x || mvp_opq_arg`. The old form is frozen as
  `mvp_key_arg_x_r13`, with `mvp_key_arg_x_of_r13`. Other lemmas: `mvp_opq_arg_occ`.
- Restated lemmas (no users outside the file): `mvp_key_args_x_eq` and `mvp_iocc_eq_r9` now also assume
  `mvp_opq_arg kn a = false`. `mvp_key_args_x_not` is reproved and its statement is unchanged.
- Every proof goes through unchanged. Opaque keys are compiled by the generic renaming (`mvp_arg_old`), and
  the model only uses the cap-gate re-checks.
- One verdict changed: `pdbox_lam_fields_rejected`. Its `mvp_fields_okb` is now true, because the dependent
  telescope is an opaque key. The test name is kept, and every whole-gate verdict for it is still false.
- Not proved formally: that compiled targets are unchanged. The compiler code is untouched, but `mvp_iocc`
  now recognizes more occurrences. On blocks that passed the old gate, every argument was an old key
  argument, so `mvp_iocc` takes the same value on them, but there is no `_eq` lemma for that. In practice
  no whole-gate verdict changed in the test suite.
- Measured with probe `r14/M2e.v`, the opaque key `fun j => match j with O => T | S _ => nat end` on envZ.
  `mvp_fields_okb` now passes. The 11 cap conjuncts give `(t,t,t,t,F,t,t,F,t,t,t)`:
  - `mvp_copies_validb` fails, as expected. The copy field `key' O` needs ι-normalization (decision 3,
    `nc_beta; nc_iota`).
  - `mvp_copy_capb` fails because of `mvp_args_capb`. `mvp_beta_key_okb` is true there.
- Blocker (K'), key-argument typing. `mvp_arg_capb` types each key argument syntactically: closed arguments
  with `mvp_check`, and lambdas only over a direct copy reference. `mvp_infer` handles only tRel, tSort,
  tProd, tConst, tInd and tConstruct, so no arm can type `fun j => match j ..`. The model
  (`tau_key_args_of_capb`) and typing sides rely on that check. Options, to be decided by the coordinator:
  - (a) extend `mvp_infer` with `tLambda` and `tCase`. That means a soundness proof for `type_Case`
    (predicate, branches, `ctx_inst`), decidable and with no fuel.
  - (b) take the key typing from the source declaration: `on_cargs` of `md` types the field `zbox key`, then
    invert the tInd application, strengthen (the key is closed), rename source to target
    (NestedInductiveRenamingTyping), and weaken to `Σt`, then use `mvp_typed_arg_mem` on the model side.
    This needs `hon` threaded down to `tau_key_args` and to NestedMvpCtorTyping.
  Without one of these, decision 3's opaque-key milestone cannot be reached, even with copy-field
  normalization.

**RESUME HERE (run 14 stage 1: (X) closed copy-field arguments DONE; β-M2 accepted, 2026-11-11).**
Decision 1 of run 14. A β copy field `(fun .. => B) x` may now have an argument `x` that is closed instead of
a variable bound by the field's own products.
- Oracle, NestedMvpTarget.v (Section BetaChecks): `mvp_xtypeb A` holds when `A` is `ue`-free and
  `mvp_infer [] A = Some (tSort _)`. `mvp_xokb x A` holds when `x` and `A` are both `closedu 0` and
  `closedn 0`, `x` is `ue`-free, `mvp_check [] x A` holds, and `mvp_xtypeb A` holds. A is checked to be a
  type because this fork's PCUIC has no validity lemma, and the model needs `tau_free A`. It is decidable,
  with no fuel and nothing trusted.
- `mvp_beta_xok fd` is `mvp_xokb` on the cap gate (`fd = Some _`) and `fun _ _ => false` on the closed gate
  (`fd = None`). So the closed gate and `nested_ifield_certb` are literally unchanged
  (`mvp_beta_fieldb_r13_none`). This deviates from the coordinator's list: `nested_ifield_certb` did not need
  the arm. `mvp_beta_fieldb` uses it in place of `fun _ _ => false`.
- Frozen old forms `mvp_beta_fieldb_r13`, `mvp_beta_fieldsb_r13` and `mvp_beta_key_okb_r13`, with
  old-implies-new lemmas `mvp_beta_*_of_r13` (via `mvp_beta_okb_xok_mono`). The compiler (`mvp_compile`,
  `mvp_beta`) is untouched, so every compiled target is unchanged by construction.
- Restated lemma: `mvp_beta_fieldb_none_e2` now states its equality for `mvp_beta_fieldb_r13` (it has no users).
- Typing side, NestedMvpCtorTyping.v:
  - `mvp_closed_typed_target_ty` types a closed term at any closed type in the target environment.
  - `mvp_xokb_typed` types the argument from the oracle.
  - `copy_beta_args_all` and `copy_beta_clam_typed` now take a generic `xok` together with a typing hypothesis.
- Model side:
  - ModelNestedTauCorr.v, Section CopyCert, gets `Context xok (hxok : xok x A -> interp g' wt x ∈ interp g' wt A)`.
    `tau_ifield_certb` up to `tau_icopies_certb` gain a trailing `xok` argument, and `tau_icopies_corr`
    gains `xok hxok`.
  - ModelNestedTauCert.v and ModelNestedTauNewInd.v instantiate the argument with
    `mvp_xokb (mvp_key_ue ..) rest`. The `certs` proof in ModelNestedEnv.v does the same.
  - The discharge is `tau_xok_mem` and `tau_xtype_free`, both in ModelNestedTauSource.v Section TContainer.
    It goes through `realized_sound_in` on `Σt`, transfers by closedu to `siv ut v`, and then transfers from
    `gt` to `g'` by `interp_genv` and `tau_free`.
- Tests `r14_X_key` and `r14_X_M2beta` in ModelNestedEnvTests.v:
  - The key verdict is `_r13` false, new true.
  - On `(md :: envZ)`, `mvp_block_okb_x`, `mvp_env_okb_x` and `mvp_env_okb_n []` are all true.
- Probe `r14/M2d.v`: all 11 cap conjuncts are true for the β key.
- `mkall` is green, and `pa10` gives 60 names (27 `Z.*` plus primitives).
- Next: (K), the opaque-lambda key case, then copy-field normalization (decision 3).

**RESUME HERE (run 14 stage 0: measurement only, no code change; copy-field normalization and M2 blocked on a scope decision, 2026-11-11).**
Probes `r14/M2a.v`..`M2d.v` (scratchpad). Synthetic M2 env `envZ := zbox :: nmc_mix_env` with
`zbox (P : nat -> Type0) := zb : P O -> zbox P` (the field applies the parameter to a constructor), and the
source `T := leaf | node (zbox key)`. `mvp_env_okb envZ = true`.
- Opaque key `key := fun j : nat => match j with O => T | S _ => nat end` (a `tCase` on the bound variable).
  Of the 11 `mvp_nested_cap_checksb` conjuncts, only `mvp_fields_okb` fails: `mvp_iocc` -> `mvp_key_arg_x`
  rejects the key, because `lam_occ_arg` needs the lambda body to be a direct block occurrence and the
  inner-container arms do not apply. Blocker (K): the key recognizer needs an opaque-lambda arm.
- β analogue `key := fun _ : nat => T`: `mvp_fields_okb` passes, `mvp_copy_capb` fails. In
  `mvp_container_capb_at` only the last conjunct, `mvp_beta_key_okb`, fails. The copy field `(fun _ => T) O`
  is a β-field whose argument is the constructor `O`, not a variable bound by the field's own products.
  `mvp_beta_argb` accepts such an argument only through the `xok` oracle, and every caller passes
  `xok := fun _ _ => false` (the closed-and-typed oracle `mvp_xokb` mentioned in the comment at
  NestedMvpCompile.v:194 was never written). Blocker (X): a non-trivial `xok`, closed arguments
  checked against the domain `A`. `ModelGenericBlockRealization.v:983` already parametrizes the model side by
  `hxok : xok x A -> interp x ∈ interp A`.
- Copy-field normalization changes more than the compiler. The fixed-field arms of both certificate
  checkers, `nested_ifield_certb` (ModelNestedIndexedRealization.v:91) and `tau_ifield_certb`
  (ModelNestedTauCorr.v:293), accept exactly `tt == spec tc` or `Some tt == mvp_beta _ (spec tc)` with
  `xok := false`. A normalized copy field `mvp_nred c (spec tc)` needs a third arm in both checkers, each
  carrying the table, plus the realization proofs of these arms (by `mvp_nred_interp`, which needs a typing of
  `spec tc` in the realized env). The compiler side alone (an `_r13` freeze of `mvp_copy_field_m`
  plus a `mvp_cread` hook that splits only the `mvp_beta = None` branch, where X is typed, so the reduct is typed
  by `mvp_nred_typed`) is not enough. The verified model checkers grow, but the trusted base does not change.
- Consequence: M2 needs (K) + (X) + normalization. The β analogue alone needs (X). Normalization is needed
  only for the opaque key (iota after beta). Decision requested from the coordinator before writing code
  (scope: model checker arms in ModelNestedIndexedRealization/ModelNestedTauCorr; (X) as a new closed-argument
  oracle, `old || new`).

**RESUME HERE (run 13 stage 2: M1 passes; M2/M3 and side item (ii) not started, 2026-11-11).**
- M1 PASSES with no interleaved normalization: test `r13_M1` (ModelNestedEnvTests.v, env `r12_env` = synthetic
  `m_sigT`, `m_prod` over `pbox_env`): the β-redex field `(fun X : Type0 => tUp type0 type0 (m_prod nat X))
  (m_sigT nat (fun _ => T))` with certificate `[(field, nc_beta)]` gives `(block_x, norm, strip, env_x, env_n)
  = (f,f,t,f,t)`: the norm pass reduces it to `tUp (m_prod nat (m_sigT nat (fun _ => T)))`, the strip pass drops
  the lift, the cap gate accepts the (D) shape. Same verdict for the normal form directly; unlifted normal form
  `(t,t,t,t,t)`; the redex without certificate `(f,f,f,f,f)`. The lift is at equal sorts (typed form, see
  `r13_U_requested` in stage 1). As measured in run 11 stage 3, M1's copy fields are already normal after
  instantiation and `mvp_beta`.
- Interleaved normalization of copy fields: NOT STARTED. Why it is needed and where: M2 (`All_local_env`-style)
  and M3 (`All (on_def_type ..)`) have a key lambda whose body is stuck on a variable of the lambda (a match /
  constant over the judgment), which reduces only after instantiation at a constructor of the container (the
  container field `P Γ (j_vass na t)`). No source-side certificate can reduce it (the redex does not exist at
  the source), and a block preprocessing pass (as norm/strip) cannot reach copy fields. So the hook is the
  compiler: `mvp_beta`/`mvp_beta_or` inside `mvp_copy_field_m` (NestedMvpCompile.v:2731), with about 90 uses in
  9 files (NestedMvpTarget 30, NestedMvpCompile 27, NestedMvpCtorTyping 13, ModelGenericBlockRealization 5,
  ModelNestedMvpCorr 4, ModelNestedTauCorr 4, others). A synthetic M2 needs a `tCase` (or a constant whose body
  matches) in the key lambda; not built yet. Plan as in run 11 stage 3 (i)-(iii).
- Side item restriction (ii) (block-free let-in fields, `type_Case` 10, 11): NOT STARTED. Needed changes:
  `mvp_norm_decl`/`mvp_strip_decl` keep a block-free let-in unchanged; `nconv_ctx`/`mvp_norm_on_constructor`
  with let-ins (`sorts_local_ctx` skips let-ins); the model transport `nb_env_model_cons_tele` and
  `tele_ceqv_teqv` are stated for telescopes of assumptions (hypothesis `Forall (decl_body = None)`), so the
  transport must be extended to let-ins with equal bodies.

**RESUME HERE (run 13 stage 1: (U) DONE as a lift-dropping pass, 2026-11-11).** A field `tUp s s' X`
whose body is a container occurrence mentioning the block is accepted under `_n`/`_nu` (not `_x`), compiled
to the field `X` at sort `s`, i.e. the bare copy reference, as decided. Implementation choice (deviation from
the letter of decision 1, same compiled target): instead of changing `mvp_original_field`/`mvp_occurrence`
(about 150 proof uses), a separate pass drops the lift before compilation, and the compiler is unchanged.
- New file `theories/NestedMvpStripPass.v`. `mvp_strip_upb kn s s' X` (decidable): `X = tInd ind u args` with
  `ind.mind <> kn`, `X` mentions `kn`, `s`, `s'` both non-propositional. `mvp_strip_decl`: an assumption
  `vass na s' (tUp s s' X)` with `mvp_strip_upb` (and decl sort `= s'`) becomes `vass na s X`; every other
  declaration is kept. `mvp_strip_ctor` rebuilds the constructor type with `mvp_ctor_type` (as the norm pass);
  `mvp_strip_body` (no projections, constructor arguments all assumptions), `mvp_strip_block` (parameters
  assumptions, `pcuic_inductive_variance_ok`).
- Typing of the stripped block (how the target constructor stays typed with the field at the smaller sort `s`):
  `mvp_strip_ctx` builds, by induction on the argument telescope, `wf_local (params ,,, stripped args)` and the
  well-typed identity substitution `stripped ⊢ ids : original` (position 0 of a stripped field by `type_Raise`
  of `tRel 0`, using `inversion_tUp` for `X : tSort s`, `wf_sort s'`, `s <= s'`; the rest by `type_inst` with
  `ids`, `subst_ids` and weakening). Indices and the conclusion are retyped through `type_inst`; the
  constructor type by `type_it_mkProd_or_LetIn`; cunivs are `assumption_sorts` of the stripped arguments;
  smallness `s <= s' <= ind_sort` (`leq_sort_trans`); propositionality and relevance of each field unchanged
  because both sorts are non-propositional (so `elim_sort_prop_ind`, `check_sprop_elimination` unchanged).
  Theorem `mvp_strip_on_inductive`: `on_inductive` at the trivial positivity criterion is preserved (input:
  the norm pass output, `mvp_norm_oi`). Section Block: `mvp_ns_oi`, `mvp_ns_wf`, `mvp_ns_fields` (tconv between
  declared and normalized fields, in the environment of the stripped block).
- Gate (ModelNestedEnv.v): new arm `mvp_nested_strip_okb ncs` = norm pass `Some md1`, strip pass `Some md2`,
  then the norm arm's checks on `md2` (non-empty, `closedu_mindb md`, `mvp_closedb md2`, `mvp_nested_cap_okb md2`).
  `mvp_env_okb_n := (block_okb_x || norm_okb || strip_okb) && rest`; old form kept as `mvp_env_okb_n_r12`,
  `mvp_env_okb_n_of_r12` (old implies new), `mvp_env_okb_n_r12_of_x`. `genv_checked_n` tries the old arms in
  the old order, then the stripped block; old form `genv_checked_n_r12`; PROVED previous targets unchanged:
  `genv_checked_n_r12_eq : mvp_env_okb_n_r12 decls -> genv_checked_n decls = genv_checked_n_r12 decls`
  (`genv_checked_n_x`, `genv_checked_n_r12_x` re-derived). Model: `nested_strip_cons_checked` (copy of
  `nested_norm_cons_checked`): model of `md2` by `nested_tau_cons_checked_gen` at the trivial criterion,
  transported by `nb_env_model_cons_tele` with `nb_block_trans` (norm then `mvp_strip_nb_block`; a stripped
  field is `nb_nonrec` since `decompose_prods` looks under `tUp`) and `tele_ceqv_strip` (interp of a stripped
  field type equals the original's by computation, `interp (tUp _ _ A) = interp A`). `nested_env_model_n`
  gets the strip branch. Public statements unchanged (`_n`, `_nu` names and statements).
- Tests (ModelNestedEnvTests.v, `r13_*`, verdicts `(block_okb_x, norm, strip, env_okb_x, env_okb_n)` with
  `ncs = []` over `pbox_env`, `X = list (pbox (fun _ => T))`): hand block `(t,t,t,t,t)`; `tUp type0 type0 X`
  in a type0 block `(f,f,t,f,t)` and the stripped block is SYNTACTICALLY EQUAL to the hand un-nested block
  (stronger than equal up to names). The requested shape `tUp type0 type1 X` as a type1 field: in a type0
  block `(f,f,t,f,t)` but that block is ill-typed (constructor smallness: a type1 field in a type0 block), so
  the theorems (which assume `on_inductive`) do not apply; in a type1 block `(f,f,f,f,f)`: `T : Type1` cannot
  be the argument of `pbox`/`list` at Type0 (no cumulativity of inductives). So a well-typed lifted occurrence
  of the block in a container argument needs `s = s'` in practice; the lift with `s < s'` is typed only for
  non-block content, which the pass does not strip. Refused neighbours all `(f,f,f,f,f)`: lift around the block
  itself, around a non-container mentioning the block (`tProd nat T`), from `sProp`, field sort other than the
  lift target.
- Previous targets for (D) (decision 2): not turned into a new lemma. Checked by definition: `genv_checked`
  is a fold of `genv_block_step` (`genv_checked_block`, by `reflexivity`), which reads `mvp_compile` and the
  copy/deps/indexed/order checks, none of which mention `mvp_args_capb`; `genv_checked_n_x` gives
  `genv_checked_n = genv_checked` on `_x`-accepted environments. A lemma across the gate change would need
  frozen r11 copies of `mvp_nested_cap_okb`/`mvp_block_okb_x`/`mvp_env_okb_x`, not kept in run 12.

**RESUME HERE (run 12 stage 2: verification of stage 1 and (U) obstruction, 2026-11-11).** No code change
after `e700e90f4`. Full chain `fullchain_g7.sh r12s1` on that tree: the eight `make` directories status 0,
`test-universe-state.py` and `test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails only
at its known stale last check ("expected 15 PCUIC typing constructors, found 18"). `pa10.sh`: 60 names, the 27
`Z.*` parameters plus primitive Int63/Float/String axioms. (U) NOT STARTED, obstruction checked: the design
note says to keep the lift in the compiled field, but `nested_field_view` (NestedMutualSyntax.v) has no lift
constructor (`nfv_constant | nfv_recursive | nfv_container | nfv_product`), so keeping it needs a syntax
change. The alternative, compiling `tUp s s' X` in an original field to the bare copy reference (as
`mvp_beta_leaf`/`mvp_strip_up` already does for key lambdas; `interp (tUp _ _ A) = interp A`), needs no
syntax change and matches the hand un-nested block, but touches `mvp_original_field` (55 uses in 6 files) and
possibly `mvp_occurrence` (about 150 uses in 8 files), with "previous targets unchanged" lemmas. Decision
needed: which of the two forms. Next after (U): interleaved normalization, then M1-M3, per run 11 stage 3.

**RESUME HERE (run 12 stage 1: (D) DONE, 2026-11-11).** Dependent container telescopes are accepted.
Coordinator's question checked first (true, no obstruction): the container model already reads each parameter
in the instantiated telescope: `pars_fit g mdecl w args` is `tsat g w (ptel mdecl) junk (firstn npars args)`
(ModelSound.v), and `tsat` (ModelTelescope.v) interprets the type of parameter i in `scons b_{i-1} (.. γ)`.
Before run 12 this was used only trivially, because every accepted parameter type was closed.

*Gate* (NestedMvpTarget.v, Section CopyChecks). `mvp_args_capb := mvp_args_r11_capb || mvp_dargs_capb`. The old
check is frozen as `mvp_args_r11_capb` with `mvp_args_capb_of_r11`; `mvp_args_capb_of_r9` and `mvp_args_okb_capb`
go through it. `mvp_dargs_go caps ui prev safe args ps` walks the telescope. For argument a_i at parameter p_i:
(1) `is_assumption p_i`; (2) the instantiated type
`T_i := (mvp_inst_decl ui prev p_i).(decl_type) = subst prev 0 (p_i.(decl_type)@[ui])` passes `mvp_dtype_okb`:
closedn 0, closedu 0, `mvp_ufreeb ue`, and `mvp_infer [] T_i = Some (tSort _)`; (3) `mvp_ddeps_okb safe
(p_i.dt@[ui])`: every earlier argument whose de Bruijn variable occurs in the raw type is *safe*, i.e. accepted
by `mvp_dsafe_argb` = `mvp_closed_arg_okb || mvp_up_arg_okb` (closed, universe-closed, typed in the
environment without the block); (4) `mvp_arg_capb caps ui a_i (mvp_inst_decl ui prev p_i)`, the unchanged class
checks at the instantiated decl. **Restriction (decidable, documented):** an earlier argument that occurs in a
later parameter type must be a closed block-free argument (`A` in `sigT A P` is e.g. `nat`, `unit`, a sort type),
and every instantiated parameter type must be closed and block-free. Refused neighbours (tests):
`sigT T (fun _ => T)`, `sigT (list T) (fun _ => nat)`.

*Typing* (NestedMvpCtorTyping.v). `copy_ptype_ok T` packs what the per-argument lemmas needed from
`In p cmd.(ind_params)` (swap-fixed, well-formed sort, well-formed product codomain sort); `copy_arg_tgt*_g`
take it, and `copy_arg_tgt*` keep their old statements as wrappers. `copy_dtype_ok` derives it from
`mvp_dtype_okb` through `mvp_infer_sound` and `typing_fixed`. `copy_dsubslet` builds the substitution step by
step with `cons_let_ass` (the condition is typing at `subst0 s T`, the instantiated type). `copy_subslet_tgt`
(same statement) splits on the r11 disjunct: old proof via `subslet_closed`, new via `copy_dsubslet`.
`copy_args_all` now takes the r11 disjunct explicitly (its only user is `copy_subslet_tgt`); `copy_caps_ok` uses
`mvp_args_capb_telescope`.

*τ* (ModelNestedTauSource.v). Per-argument body extracted as `tau_arg_of_capb` (any ui, any decl).
`tau_args_of_capb` now states the r11 disjunct. New in Section KeyFit: `tau_dsafe t := closedu 0 t /\ tau_free
tg 0 t`, the inductive `tau_dargs ui prev args ps`, `tau_dsafe_interp` (a safe term denotes the same set in the
target genv at `wt`/any env and in the container genv at `siv ui v`/any env), `tau_dargs_tsat` (chain:
`tau_arg_mem` at the instantiated decl with env `γ1 i := γ (i + #|prev|)`, then `interp_subst_list`, then
`interp_noccur` with `P k := noccur_between k 1 (p.dt@[ui])`, then `interp_closedu_instance`), and
`tau_key_args := Forall2 .. \/ tau_dargs .. []` with `tau_key_pars_fit_any`. Outside: `tau_dargs_of_go`,
`tau_key_args_of_capb`; the copy-transfer call site uses them; `tau_inner_copy_ref` uses `mvp_args_capb_in`.

*Evidence.* ModelNestedEnvTests.v, `r12_*` (vm_compute on verdicts, never on the elaborated environment):
`r12_D1_accepted` (`m_sigT nat (fun _ => T)`, verdicts `(block_okb_x, env_x, env_n)` = (t,t,t), and the target
equals, up to names (`r9_shape`), the target of the hand un-nested block T/S); `r12_D2_accepted`
(`m_prod nat (m_sigT nat (fun _ => T))` equals the hand block T/S/P, where the inner copy comes first; also
`list (m_sigT nat (fun _ => T))` and `m_sigT nat (fun _ => list T)` accepted); `r12_D_refused`. Previous targets
unchanged: `mvp_compile` does not read the gate, and the old gate implies the new one (`mvp_args_capb_of_r11`). All
earlier tests in the file still pass.

*Next.* (U) (`tUp type0 type1 (list (pbox (λ_.T)))` in field position), then interleaved normalization and
M1–M3, per the work order of run 12.

**RESUME HERE (run 11 stage 3, measurement and design only, no code).** C1 (`fa99b859f`) and C4 (`ab0de8373`) are
committed and green (whole setmodel build `MKALL_EXIT=0`, PA10 27 `Z.*` + 33 primitive, `fullchain_g7.sh r11` at
`ab0de8373`). Work item 2 was started by measurement probes (scratch, not committed), with these results.

Synthetic probes (all `vm_compute` of the verdict quadruple `(mvp_block_okb_x, mvp_nested_norm_okb ncs,
mvp_env_okb_x, mvp_env_okb_n ncs)`, block `T := leaf | node (F)` or the `nn_block` of M0):

| field F | ncs | verdict |
|---|---|---|
| `list (pbox (fun _ => T))` | [] | (t,t,t,t) |
| `(fun X => list (pbox (fun _ => X))) T` (β-redex in the field) | `[(F, nc_beta)]` | (f,t,f,t) |
| `m1_wrap T`, `m1_wrap := fun X => list (pbox (fun _ => X))` (constant) | `[(F, nc_seq (nc_fun nc_delta) nc_beta)]` | (f,t,f,t) |
| `tUp type0 type1 (list (pbox (fun _ => T)))` | [] | (f,f,f,f) |
| `m_prod nat T` (synthetic `prod`, two closed `Type0` parameters) | [] | (t,t,t,t) |
| `m_prod nat (list T)` | [] | (t,t,t,t) |
| `m_sigT nat (fun _ => T)` (synthetic `sigT (A : Type0) (P : A -> Type0)`) | [] | (f,f,f,f) |
| `list (m_sigT nat (fun _ => T))`, `m_prod nat (m_sigT nat (fun _ => T))` | [] | (f,f,f,f) |

So: (1) a β/δβ-redex field whose normal form is a C1/C4-class nested occurrence is ALREADY accepted by the
normalizing arm `_n` (the field is normalized once, before the cap gate, by the certificate table). The β-redex
part of M1 needs no new code. (2) **(U)** (a lift around a container occurrence) is still refused, as recorded in
the run 7 step 0 list. (3) A NEW piece, not in the step 0 list: **(D) dependent container parameter telescope**.
`sigT`'s second parameter has type `A -> Type0`, which depends on the first parameter. The refusing conjunct is
`mvp_args_capb` on the key `m_sigT [nat; fun _ => target0]`: the second argument fails `mvp_arg_r10_capb`
and `mvp_lamccopyref_arg_mb`, because each key argument is compared with the RAW declared parameter type
`p.(decl_type)@[ui]` (here `tProd _ (tRel 0) (tSort type0)`), not with the type instantiated by the earlier
arguments. This is by design across all argument classes: `copy_arg_tgt` (NestedMvpCtorTyping.v) concludes
`closedn 0 (p.(decl_type)@[ui]) × Σt ;;; md.params ,,, Γc |- a : p.(decl_type)@[ui]`, and the key's
`ctx_inst` is assembled from these per-argument CLOSED types. So every container with a dependent parameter
telescope (`sigT`, `sig`, `ex`-like) is refused, whatever the argument.

The M1 normal form is `tUp (prod unit (sigT ..))`, so M1 needs (U) and (D). M2 and M3 also use `sigT` inside
the `lift_typing` key, so (D) is on the path of every milestone.

**Design note, (D).** Compare the i-th key argument with `subst (rev (firstn i args)) 0 p.(decl_type)@[ui]`
(the parameter type instantiated by the earlier arguments) and require the result to be closed and block-free
(decidable: `closedn 0` and `no_ind_occ`). Then the per-argument typing lemma keeps its closed conclusion, with
the instantiated type, and the `ctx_inst` assembly uses `subst_telescope` (each step substitutes the argument
just typed, as `ctx_inst_ass` does). Restriction: an earlier argument that is a copy reference (non-closed after
compile) may not occur in a later parameter type; for `sigT A P` this means `A` is block-free (true in M1:
`A = unit`/`nat`). The τ side needs the same change in `tau_args_of_capb` (the parameter interpretation is
already read from the instantiated telescope in the container model, to be checked). Old gate frozen, old ⇒ new
by `subst` of a closed type being the identity.

**Design note, (U).** Accept a field `tUp s s' X` where X is a key occurrence (or a C1/C4 inner occurrence) with
the lift kept in the compiled field: the compile maps `tUp s s' X` to `tUp s s' (copy ref)`, the gate checks the
copy's sort is `s` and the lift is the source lift (`mvp_up_arg`-style class already exists for key ARGUMENTS
under a lift, run 8; this is the FIELD position). τ: the denotation of `tUp` is the identity on the realized set
(cumulativity of the universe hierarchy), so `tau_field` only needs a lift case. Not class (c): the container is
read at its own instance; only the field type is lifted.

**Design note, normalization interleaved with the enumeration of copies.** Measured: for M1 the source field
normalization is enough; the copy fields of `sigT`/`prod` are already in normal form after instantiation (the
built-in `mvp_beta` covers `P x` with `P` a key lambda). Interleaving is only needed when a copy field, after
instantiation and `mvp_beta`, is a δ/ι-redex (the opaque key of M2, `All_local_env`, run 7 (G)). The plan stays
the one of the (G) note: (i) `mvp_ncert` lookups in `mvp_beta` replaced by `mvp_nred (mvp_ncert X) X` for copy
fields, the certificate table `ncs` passed as an explicit argument to the copy enumeration (keyed by the
instantiated copy field term); (ii) soundness by `mvp_nred_sound` (typed `convSpec0`, so `type_Conv` on the copy
field) and `mvp_nred_interp` (equal denotations) at the copy, exactly as D6 at the source; (iii) new container
occurrences that appear only after normalization of a copy field need copies of copies: these are already
enumerated by the C1/C4 recogniser when they appear INSIDE a key, but not when the normalized copy field itself
becomes a new key; the latter needs one more round of the (G) iteration along an untrusted structural plan
tree. No fuel: recursion on the plan tree. To be measured on M2 once (D) and (U) are in.

Stopped here: (D) changes the shape of the argument typing (all classes) and of `tau_args_of_capb`. It widens
acceptance and does not change trust, but it is a multi-file redesign of the per-argument invariant, so the
coordinator should confirm the restriction "earlier arguments occurring in later parameter types are
block-free" before it is implemented. C3 not measured as needed yet (M1 has no lambda-variable capture).

### Item 3, run 11 stage 2 DONE: field captures below a lambda argument of an inner occurrence (C4), 2026-11-11

(superseded) RESUME HERE (run 11 stage 2 DONE; C1 and C4 accepted; next: work-order item 2,
the design note on normalization interleaved with copy enumeration, then
M1-M3).  C4 `node (n : nat) (p : pbox (fun _ => ctxbox (fun _ => T) n))` is
accepted; its compiled block equals the hand block
`T := leaf | node (n : nat) (P n)`, `C n := mk : T -> C n`,
`P n := pb : nat -> C n -> P n` (`r11_C4_accepted`).  C3 (capture of the
lambda's own variable, `pbox (fun k => list (T k))`) is still refused.

- Compile (NestedMvpCompile.v): the lambda arms of `mvp_inner_view`,
  `mvp_occ_k`, `mvp_visit`, `mvp_visit_arg`, `mvp_inner_caps` test
  `mvp_lam_capb (S q) b := negb (existsb (Nat.eqb 0) (mvp_occ_captures (S q) b))`
  (no capture is the lambda variable) instead of `is_nil ..`.  The lambda arm
  of `mvp_inner_caps` returns `Some (mvp_cap_binders Tc (S q) caps)` on a match
  (index i >= 1 below the lambda is field i-1 outside).  The reference built
  by `mvp_occ_k` is unchanged (`mvp_ref_idx 1 cs ..` was already general).
  `_s4` frozen copies untouched.
- Restated internal (not public): `mvp_nc` (and `mvp_nc_inv`, `mvp_arg_nc`)
  gets a third clause "a lambda-over-inner argument has a capture-free body";
  under it `mvp_lam_cond_eq` shows the new lambda test equals the old one, so
  `mvp_inner_keys_eq_s4`, `mvp_arg_c_eq_s4`, `mvp_key_caps_eq_r10a` keep their
  statements (`mvp_src_nc` is stronger).  `mvp_inner_view_eq_s4` takes the
  lambda hypothesis (no users).  `mvp_inner_view_inv` concludes
  `mvp_lam_capb (S q) t`.  `mvp_inner_caps_gen` takes a lambda hypothesis;
  `mvp_inner_noccb` covers lambda-over-inner arguments too; the s2/r9 users
  use `mvp_inner_x a = false`.
- Gate (NestedMvpTarget.v), each `old || new` with old frozen:
  (a) argument class `mvp_lamccopyref_arg_mb caps ui a p`: a lambda (closed
      checked universe-free domain, as `mvp_lamcopyref_arg_mb`) over
      `tInd (target, j) inst (params_at np (S #|caps|) ++ rs)`, `#|bodies| <= j`,
      `rs` checked by `mvp_rel_inst_check (params ,,, Gc ,, vass na sA A)` and
      `forallb2 (mvp_lccap_typeb caps) rs (rev bd.indices)` (each index a
      `tRel (S r)`, r a capture of the right type; `tRel 0` refused = C3).
      `mvp_arg_capb := mvp_arg_r10_capb || mvp_lamccopyref_arg_mb`
      (`mvp_arg_capb_of_r10`).
  (b) β-field alternative `mvp_beta_ccopyb` / `mvp_beta_redccb caps o t s`:
      the β-reduct of a copy field may end in a reference to an indexed copy
      at capture variables below `o` binders, checked by the new
      `mvp_rel_inst_check_at o (params ,,, Gc)` (variables >= o, looked up at
      r - o).  `mvp_beta_alt := mvp_beta_alt_r10 || mvp_beta_ccopyb`
      (`mvp_beta_alt_of_r10`; `_of_r9` now goes through it).
- Typing (NestedMvpCtorTyping.v): `mvp_rel_inst_check_at_sound`
  (`wf_local (Γ ,,, Ξ) -> check_at #|Ξ| Γ rs Δ -> ctx_inst (Γ ,,, Ξ) rs Δ`),
  `mvp_beta_redcc_typed` (via `mvp_type_iind (Ξ ++ Gc)`), `copy_arg_tgt`
  gets the lambda branch (`mvp_type_iind (vass na sA A :: Gc)`), old one kept
  as `copy_arg_tgt_r10`.
- tau (ModelNestedTauSource.v): `tau_args_of_capb` maps the new class to
  `tau_lam_arg` with idx = rs; `tau_inner_copy_ref` (internal, sole user
  `tau_inner_arg`) restated to `nth_error (mvp_ref_idx n ..) p = Some (tRel (n + r))`;
  lambda case of `tau_inner_arg` reads the body at `scons x` with
  `f i = 1 + mvp_cap_index occ (i - 1)`, new `tau_inner_caps_sub_lam`
  (capture `S i` of the body is capture i of the outer occurrence).
- Tests (ModelNestedEnvTests.v): `r11_C4_accepted` (C4, hand block, shape
  equality, `mvp_copies_validb`, `tau_block_okb`, also
  `list (pbox (fun _ => ctxbox (fun _ => T) n))` and
  `pbox (fun _ => ctxbox (fun _ => list T) n)`); `r11_C4_refused`
  (`ctxbox .. (S n)` below the lambda); `r10_captures_refused` keeps C3 only.
  All earlier tests (run 9/10 targets, previous-target checks) unchanged.
- Restriction (decidable, documented): below a lambda argument of an inner
  occurrence, the inner occurrence may capture fields but not the lambda's
  variable (C3), and each copy index must be a bare variable.
- Verification: see the commit (whole setmodel build + PA10).

### Item 3, run 11 stage 1 DONE: open block-free / lambda-over-direct arguments inside an inner occurrence (C1), 2026-11-11

(superseded) RESUME HERE (run 11 stage 1 DONE; C4 next). The argument class of an inner
occurrence (`mvp_inner_occ`, NestedMvpIContainer.v) is widened from
`nested_arg` to `mvp_key_arg` (= `nested_arg || lam_occ_arg || rel_occ_arg`):
an inner container may now take, at a parameter, a lambda telescope over a
direct occurrence (`ctxbox (fun _ => T) n`) or a bare variable.  Nothing else
changed: the inner reading (`mvp_occ_k` / `mvp_arg_old`) already handled these
classes as at level 1, and the gate / tau / typing needed no edit.

- Frozen: `mvp_inner_occ_r10` (the run 10 recogniser).  Old-implies-new:
  `mvp_inner_occ_of_r10`.  Equality on the old domain: `mvp_inner_occ_eq_r10`
  under the decidable `mvp_r10_args kn a` (no argument of an inner occurrence,
  recursively, is a lam/rel key argument that is not `nested_arg`).
  `mvp_inner_occ_inv` now concludes `mvp_key_arg kn x || mvp_inner_x Σ kn x`
  (its two users in ModelNestedTauSource.v only use earlier components).
- Accepted (ModelNestedEnvTests.v, all `vm_compute; reflexivity`):
  C1 `node (n : nat) (l : list (ctxbox (fun _ => T) n))` (`r11_C1_accepted`)
  with the shape of the hand block (T; C n := mk : T; L n := lnil | lcons (C n) (L n));
  also `list (list (ctxbox (fun _ => T) n))`, `list (ctxbox (fun _ => list T) n)`.
- Newly accepted by the same widening (previously in `r9_s4_refused`, now in
  `r11_s4_neighbours_accepted`): `list (pbox (fun _ => T))` (shape equal to the hand
  block ListTree/P/L), `pbox (fun _ => pbox (fun _ => T))`,
  `list (pbox (fun _ => pbox (fun _ => T)))`: `pbox (fun _ => T)` below a
  field is now an inner occurrence.  This widens acceptance only.
- Refused neighbours: `list (ctxbox (fun _ => T) (S n))` (`r11_C1_refused`,
  the index of a copy must be a capture variable), `pbox (fun _ _ => list T)`
  (`r9_s4_refused`), C3 and C4 (`r10_captures_refused`).
- Previous targets unchanged: `r11_prev_recogniser` checks `mvp_r10_args` on the
  run 9/10 targets (so `mvp_inner_occ_eq_r10` applies) and the run 9/10 tests
  are unchanged.
- C4 (`pbox (fun _ => ctxbox (fun _ => T) n)`, a field captured below a
  lambda) is still refused by the stage-1 restriction "capture-free under a
  lambda" (`is_nil (mvp_occ_captures (S q) b)` in the lambda arms of
  `mvp_inner_view`, `mvp_occ_k`, `mvp_visit`, `mvp_visit_arg`,
  `mvp_inner_caps`).  Plan: allow field captures (never the lambda variable,
  C3), add a gate class "lambda over a reference to an indexed copy" (the
  semantic side, `tau_lamn_leaf`, already accepts arbitrary indices).
- Verification: whole setmodel build `MKALL_EXIT=0`, PA10: 27 `Z.*` + 33 primitive.

### Item 3, run 10 stages 2-3 DONE: captures below the first level (C2 class), 2026-11-11

RESUME HERE (item 3, run 10 stage 3 done: an inner occurrence reached without a lambda may capture earlier
fields; C2 `kidx: node (n : nat) (l : list (list (T n))) : T (S n)` ACCEPTED, 2026-11-11). Commits:
`9bf4cd495` (stage 2a: view and references), `99ebc6984` (stage 2b: key captures at inner occurrences),
`b93653fa0` (stage 3: gate class, typing, tau, tests). What was done, against the stage 1 design below:
(a) `mvp_inner_view` and its inlined copies drop `is_nil` at n = 0 (n = 1 unchanged). Frozen `_s4` copies
    (`mvp_inner_view_s4`, `mvp_occ_k_s4`, visit chain, `mvp_inner_keys_s4`, `mvp_arg_c_s4`); equality theorems
    `mvp_inner_keys_eq_s4 : mvp_src_nc -> ..`, `mvp_arg_c_eq_s4` (deviation from the design wording: the
    hypothesis is the inductive `mvp_nc` "every n = 0 inner occurrence below a field is capture-free", named
    `mvp_src_nc`, not `mvp_src_s4`). `mvp_arg_c_eq_s3` / `mvp_occurrence_eq_s3` / `mvp_inner_key_eq_s2` /
    `mvp_arg_c_eq_s2` got the capture-free hypothesis (no users outside Compile; restated, not public).
(b) Reference: `params_at np (n + #|cs|) ++ mvp_ref_idx n cs ic`, `mvp_ref_idx n cs ic :=
    map (fun i => tRel (n + mvp_cap_index cs (i - n))) (rev ic)` (no `tApp`).
(c) `mvp_key_caps`: fields first, then `mvp_ctor_inner_caps` (new `mvp_inner_caps`, key arguments only; a
    lambda arm returns `Some []` on a match and does not recurse). Old one frozen `mvp_key_caps_r10a`,
    `mvp_key_caps_eq_r10a : mvp_src_nc -> ..`; `mvp_key_caps_nil`, `_eq_s2`, `_eq_r9` re-proved with the
    inner search shown None / Some [] under their hypotheses (`mvp_inner_caps_simple`, `_s2`, `_r9`).
(d) Gate class `mvp_ccopyref_arg_mb caps ui a p` (NestedMvpTarget.v): `a = tInd (target, j) inst pars`,
    `#|bodies| <= j`, compiled body b at j, `pars == params_at np #|caps| ++ rs`, p's type the copy sort,
    `mvp_rel_inst_check (params ,,, Gc) rs (subst_telescope .. (rev b.ind_indices@[inst]))` (each r a `tRel`,
    each index an assumption whose type is `lift0 (S r)` of the r-th context type) and
    `forallb2 (mvp_ccap_typeb caps) rs (rev b.ind_indices)` (r < #|caps|, index type = `nb_type` of capture
    `#|caps|-1-r`). Disjunct of `mvp_arg_capb`; previous one frozen `mvp_arg_s5_capb`, `mvp_arg_capb_of_s5`.
    Typing: `copy_arg_tgt` = `copy_arg_tgt_s5` (old proof) or the new case via `mvp_rel_inst_check_sound`
    (Section Rels, NestedMvpCtorTyping.v) and `mvp_type_iind`.
(e) tau: `tau_args_of_capb` maps the class to `tau_idirect_arg`; `tau_inner_copy_ref` now returns the length
    of the inner captures and the position-wise fit read off the class; `tau_ref_stmt` takes `f` with
    `E2 (f i) == E1 i` on the inner captures plus caplen / csfit (no more `captures = []`, `key_caps = []`);
    `tau_inner_arg` gets the outer caplen / csfit; `tau_inner_ref_interp` closes with `tau_rec_interp` on
    the index list. Public statements unchanged.
Tests (`ModelNestedEnvTests.v`): `r10_C2_accepted` (both cap/x/n verdicts, hand block `r10_C2_hand` = T, L1 n,
L2 n with n an index, accepted too, compiled targets equal under `r9_shape`, `mvp_copies_validb`,
`tau_block_okb`); `r10_captures_refused` keeps C1, C3, C4 refused; `r10_level1_accepted` and all run 9 tests
(targets of ML2, D3, PL2, MK, ML1 against their hand blocks, `r9_s4_prev`) unchanged.
Still refused, decidable restrictions: captures under a lambda (C3, `pbox (fun k => list (T k))`, captures the
lambda variable); inner occurrences with open block-free or lambda-over-direct arguments (C1
`list (ctxbox (fun _ => T) n)`, C4), which need the recogniser `mvp_inner_occ` widened.
Verified: whole setmodel build `MKALL_EXIT=0`; `Print Assumptions` (PA10): 27 `Z.*` + 33 primitive.
Next: work order 2 (normalization interleaved with the enumeration, M1 / M2 / M3), design note first; the
real-block shapes M2 (`All_local_env`) likely also need C1-style recognition (open context argument).

### Item 3, run 10 stage 1 design: captures below the first level (C2 class), 2026-11-11

Stage 0 (`ea35ccd99`, `r10_captures_refused`): C1 `list (ctxbox (fun _ => T) n)`, C2
`list (list (T n))` (index family), C3 `pbox (fun k => list (T k))`, C4 `pbox (fun _ => ctxbox (fun _ => T) n)`
all refused; level-1 neighbours accepted. C1/C4 fail at RECOGNITION (an inner occurrence's argument must be
closed or a direct occurrence; `fun _ => T` and the open `n` are not allowed), C3 captures a LAMBDA variable,
C2 is recognised and refused only because the inner occurrence captures the field `n`.

Scope of stage 1: the C2 class = an inner occurrence reached WITHOUT a lambda (view `(0, a)`) may capture
earlier fields. Under a lambda the inner occurrence stays capture-free (decidable restriction, kept): since the
captures of an argument's inner occurrence are among the captures of the occurrence above it, everything
below a lambda is then capture-free too. C1/C4 (recogniser widening) and C3 (lambda-bound captures) are later.

Design (deviation from the RESUME wording: no `tApp`; `tInd` already carries parameters ++ indices):
(a) `mvp_inner_view` drops the `is_nil` test at n = 0 (also in the inlined copies `mvp_occ_k`, `mvp_visit`,
    `mvp_visit_arg`); n = 1 unchanged. Frozen: `_s4` copies of view / occ_k / visit chain / inner keys /
    arg_c / occurrence / key_caps, with componentwise equality theorems under `mvp_src_s4` ("every n = 0 inner
    view below a field is capture-free"), as stage 4 did for stage 3.
(b) The reference to the copy of an inner occurrence t' (captures ic at depth n + q) in a key argument of an
    occurrence with captures cs is `tInd (target, J) inst (mvp_params_at np (n + #|cs|) ++
    map (fun i => tRel (n + mvp_cap_index cs (i - n))) (rev ic))` (= the old term when ic = []).
(c) `mvp_key_caps k`: field occurrences first (unchanged), then, only if no field occurrence has key k, the
    first inner occurrence (any depth) with key k, `mvp_cap_binders Tc (n+q) ic`. Previous results unchanged.
(d) New gate class `mvp_ccopyref_arg_mb caps ui a p` (disjunct of `mvp_arg_capb`, previous one frozen as
    `mvp_arg_s5_capb` with old -> new): a = `tInd (target, j) inst (params_at np #|caps| ++ map tRel rs)`,
    j a copy position of the compiled block, p's type the copy sort, `#|rs| = #|indices of copy j|`, and
    position-wise: r < #|caps|, the r-th binder of the capture context has the SAME (closed, universe-closed)
    type as the index binder of the copy. Per key, decidable; it gives the target typing (type_Rel,
    closed types) and, in tau, the fit of the inner capture values from the fit of the outer ones.
(e) tau: `tau_ref_stmt` generalised: reference `params_at np m2 ++ map (tRel o f) (rev ic)` with
    `E2 (f i) == E1 i` on the captures, and the inner fit/length as hypotheses; `tau_inner_copy_ref`
    replaced by the facts read off the class ((d)) at the outer key; `tau_rec_interp` with the index list.

RESUME HERE (item 3, run 9 stage 4 done: general-depth enumeration D1, ML2 / list(list(list T)) /
pbox(fun _ => list(list T)) accepted, 2026-11-11). Next (work order 3): captures below the first level.
Today `mvp_inner_view` / `mvp_visit_arg` require `is_nil (mvp_occ_captures ..)` at the inner occurrence,
so an inner occurrence mentioning a variable bound by an earlier field or by a lambda of the outer key
argument falls back to the old (nested) form and is refused by the cap gates. Design to do: the inner copy
gets the captures as indices (as level-1 copies already do via `mvp_key_caps`), and the reference becomes
`tApp (tInd (target, j) inst params) (map tRel caps)` with the rels re-based into the outer copy's index
context; this needs (i) a gate class `mvp_copyref_arg_mb` variant accepting an applied reference to an
indexed copy (today it requires the copy body index-free), (ii) `copy_arg_tgt` for the applied form,
(iii) the n-case of `tau_inner_ref_interp` reading the captures through `tau_cap_env`. Then work order 4
(normalization interleaved with the enumeration: M1, M2, M3) and the side item (`type_Case` 10/11).

RESUME HERE (item 3, run 9 stage 3 done: MK and ML1 accepted, ML2 refused at recognition, 2026-11-11).
Next is STAGE 4 = general depth (ML2 `list (pbox (fun _ => list T))`, and with it `list (list (list T))`,
`pbox (fun _ => list (list T))`, `pbox (fun _ => pbox (fun _ => T))`, all refused today, `r9_ML1_refused` and
`r9_refused_neighbours`). It needs the choice between D1, D2, D3 above (recommended: D1; D2 only if a recursion
on the height is ruled not to be fuel). Order of work for D1: (a) recogniser: make `mvp_inner_occ` recursive
(arguments `nested_arg`, or an inner occurrence, or one lambda over an inner occurrence), keep the present one
as `mvp_inner_occ_s3` with old -> new; (b) the traversal `mvp_visit acc g q t : list mvp_key * option (inductive * mvp_key)`
and `mvp_keys` as its fold over the fields, the present compiler frozen as `_s3` with an equality theorem under
"every inner occurrence has `nested_arg` arguments" (this also gives the whole-compile statement missing for
stage 2 -> 3); (c) invariants: `NoDup`, prefix stability of `mvp_base_in`, completeness for field occurrences
and for viewed inner occurrences; (d) `tau_inner_ref_interp` by induction, with the core lemma applied at the
inner key (its `hinner` is already the general form); (e) tests: ML2 accepted with the target of the hand block
`T := node : L2 -> T with L2 := nil2 | cons2 : pbox (fun _ => L1) -> L2 -> L2 with L1 := ..`, the four neighbours
above, previous targets. After stage 4: captures below level 1 (today an inner occurrence must be capture-free:
`is_nil (mvp_occ_captures ..)` in `mvp_inner_view`; a captured inner occurrence falls back to the old abstraction
and, by reading the gate classes, the field is then refused; not tested), then normalization interleaved with the enumeration of copies
(M2, M3, M1), which nothing of run 9 touches yet. The side item (restriction (ii) of the normalizing pass,
`type_Case` 10 and 11) was not started. `fullchain_g7.sh r9s3` was run once at the stage 3 commit `702fe13bc`: utils, common, pcuic, template, export,
safechecker, setmodel, pipeline all status 0, and in all eight the run only confirmed up-to-date files (nothing
was recompiled; the `setmodel` objects are those of the whole build of stage 3); `test-universe-state.py` and
`test-nested-universe-sharing.py` pass; `test-nested-positivity.py` passes typing constructors 0 to 17 and fails
only at its last check ("expected 15 PCUIC typing constructors, found 18", upstream-stale).

Previous RESUME HERE (item 3, run 9 stage 2 done: MK accepted, 2026-11-11). Next is STAGE 3 = ML1,
`pbox (fun _ => list T)` (refused today, test `r9_refused_neighbours`, third component), then ML2
`list (pbox (fun _ => list T))` (depth 3). ML1 needs, in this order: (a) recogniser: a key lambda whose body is
an inner occurrence (`lam_occ_arg` accepts only a direct occurrence under the lambda; add the disjunct to
`mvp_key_arg_x` in `NestedMvpIContainer.v`, keep `mvp_iocc_r9`); (b) compiler: `mvp_inner_key` / `mvp_arg_c` under
the binder (`q` shifted by the lambda telescope, copy parameters `mvp_params_at np (q + n)`); (c) gate: a
"lambda over a copy reference" class next to `mvp_copyref_arg_mb` (model: `mvp_lam_arg_mb` with the body check
of `mvp_copyref_arg_mb`); (d) `copy_arg_tgt` case; (e) `tau_args_of_capb` case and the `hinner` case of
`tau_container_field_transfer` under a lambda (model: the existing lambda case of `interp_abstract`). ML2 needs
`mvp_inner_occ` recursive (an argument of an inner occurrence may be a key argument of the extended class) and
`mvp_inner_keys` closed under inner keys of inner keys, innermost first; `mvp_inner_occ_arg` (depth 2) is then
false and `tau_inner_copy_ref` must take the copy index from the recursive enumeration. Nothing is half done:
HEAD builds, all tests pass.

Previous RESUME HERE (item 3, run 9 stage 1 done: flat compile in, MK target right, gate refuses MK only at `mvp_copy_capb`, 2026-11-10). Next is STAGE 2 = MK accepted. (a) `NestedMvpTarget.v`, Section CopyChecks: an eleventh disjunct `mvp_copyref_arg_mb` of `mvp_arg_capb` for `a = tInd (mkInd target j) (mvp_instance md) (mvp_params_at npars m)` with `#|bodies| <= j`, `mvp_key_at keys (j - #|bodies|) = Some (k', b)`, `k'` capture-free (`mvp_key_caps k' = []`), index-free container body `b`, sort of the parameter equal to the sort of that copy body, and `mvp_base k' < mvp_base k` (the order; needs `mvp_base_inner`); freeze today's `mvp_arg_capb` as `mvp_arg_r9_capb` with `_of_`; delete `mvp_arg_capb_copyref` / `mvp_args_capb_arg_c` and the `ekc` step of `tau_container_field_transfer`. (b) `NestedMvpCtorTyping.v` `copy_arg_src` / `copy_args_all`: the new class is typed by the arity of the copy body in `arities_env` (same proof shape as the `mvp_direct_arg_mb` class, body looked up among the copies). (c) `ModelNestedTauSource.v`: `tau_args_of_capb` maps the new disjunct to `tau_direct_arg` at `j` (already stated over the target `mt` for any `j`); in `tau_container_field_transfer` the step `hpen` must relate the interpretation of the copy reference to the interpretation of the SOURCE argument `list T` (image of the inner copy under tau = the inner container at the transferred argument): induction on the position of the key, inner keys first. Stage-1 measurement says every other conjunct already holds for MK, including `tau_block_okb`. Then stages 3 to 5 of the design note (run 9 stage 0).

Previous RESUME HERE (item 3, run 9 stage 0: O2 chosen, design written, no code yet, 2026-11-10).
Branch `setmodel-m5`, do NOT rebase, never push. Rulings unchanged. Read the section just above ("run 9 stage 0").
Next step: stage 1 of that plan. Nothing is half done in the code: HEAD builds as at run 8.

Previous RESUME HERE (item 3, run 8 stage A: step 4 of (G) done; iteration blocked at `tau_block_okb`, DECISION NEEDED, 2026-11-10).
Branch `setmodel-m5`, do NOT rebase, never push. Rulings unchanged (class (c) out of scope; η-lift β undecided,
implement nothing; elaborator inserts lifts only; `ncs` stays an explicit argument; the normalizing arm stays
cap-gate-only; public statements untouched). Read the section just above first. State: the τ transfer is
generic in the target interpretation (`tau_env_model_cons` over `gt`, `genv_target_of`), which every option
below can use; NO gate accepts `list (list T)` (K), `pbox (fun _ => list T)` (L) or any of M1 to M3. Do not
start steps 1 to 3 of the (G) design as written in "run 6": the per-level τ transfer requires a plain compiled
target (`tau_block_okb`), measured. Wait for the choice among (O1) relational action of containers on τ,
(O2) flat multi-level compile with one τ (recommended), (O3) / (O4) capture-free only. If (O2) is chosen, a
first narrow version: accept in `mvp_key_arg` a key argument that is a container occurrence whose own key
arguments are `nested_arg` (the (K) shape, no lambda), make `mvp_keys` enumerate the inner occurrence first and
`mvp_copy_field_m` rewrite the instantiated copy field to the inner copy; target to reproduce: the compiled
target of the un-nested mutual block (probe `r7/T3.v`); then the `tau_key_pars_fit` case. Independent of the
choice and still open (see "run 8 stage B" just above): the normalizing pass REFUSES the real block at its two
block-free let-in fields (`type_Case` 10, 11; restriction (ii)), so lifting (ii) for block-free let-ins comes
before any certificate work on the real block; the real fields behind no ruling (`type_Fix` 11; `type_Conv` 8 =
`convSpec0`) are not measured.
Scratch (scratchpad): `mk.sh` / `mkk.sh` (bare names), `mkall.sh`, `pa10.sh`, `r7/rc.sh <name>`; probes
`r7/T1.v` ((K)/(L) conjuncts), `r7/T2.v` (`tau_block_okb` on the intermediate target; needs
`Import E.Tau E.TauGenv E.TauCorr` and `Require ModelNestedTau`), `r7/T3.v` (un-nested mutual block);
`r7/c/*.pre4` (τ files before the switch).

Previous RESUME HERE (item 3, run 7 stage A: normalizing gate `mvp_env_okb_n` and M0 DONE, 2026-11-10).
Branch `setmodel-m5`; do NOT rebase, never push. Rulings as in run 6 stage A (1: class (c) out of scope; 2: the
η-lift β undecided, implement nothing; 3: elaborator may descend into `tCase` etc., low priority; 5 done). The
gate `mvp_env_okb_n` / `mvp_env_okb_nu`, `genv_checked_n` and the `_n` / `_nu` theorems exist (section above);
the ten conjuncts on the real block were NOT re-measured with the new gate (EXPECTED, not checked: with an empty
table the pass returns the block itself up to the rebuilt `cstr_type`, so the arm adds nothing to the cap
alternative of `mvp_env_okb_u`; only `mvp_env_okb_nu_of_u` is proved). Next: step (6); read first the sections "run 7 stage B", "stage C" (the τ transfer no longer asks `wf` of the target) and "stage D" (generic-target definitions added, the recipe to switch the sections) just above (measurements: (K) and (L) both stop at `mvp_fields_okb`; survey of the τ files for step 4 of the (G) design, with its open point on `wf Σt`). Start with step 4 of (G), then steps 1 to 3, validated on `list (list T)` (the smallest (K) block) before M1. M1 (a β-redex field of the `type_Prod` shape, `lift_typing`-style
constants over a `Judge` record, normal form `prod unit (sigT ..)` under a lift) needs (U) the lift in the
normal form (`nc_up` exists in the replayer; the cap gate must accept the normal form at the oracle of the
synthetic environment), (K) a container applied to non-uniform arguments and (L) a λ key; first measure, on a
synthetic block in `ModelNestedEnvTests.v` style, which conjunct of `mvp_nested_cap_checksb` refuses the normal
form, exactly as `nn_verdicts` does for M0. M2 / M3 need (G), the opaque key: "normalize, then compile ONE
level" along a certificate tree; the arm of this stage normalizes ONCE, before the cap gate, so (G) needs either
a second pass on the compiled target or certificates keyed at the copies. Known limits of the arm to lift when a
milestone asks for it: let-in fields refuse the block; changed fields must be non-recursive in the declared
block; the normal form must pass the cap gate (not the closed gate).
Scratch (scratchpad): `mk.sh` / `mke.sh` (bare names), `mkall.sh`, `pa10.sh` (old + new public theorems),
`r7/rc.sh <name>` (compile a probe `r7/<name>.v` against the project), `r7/T0.v` (M0 probe),
`notes/run7.txt` (facts and upstream statements used), `r7/*.orig` (files before ruling 5).

Previous RESUME HERE (item 3, run 6 stage B: D6 block-level semantic transport DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph adds `theories/ModelNestedNormBlock.v` (a leaf) and
one line of `_RocqProject.in`. Do NOT rebase, never push. Decisions and rulings as in stage A. The ten
conjuncts on the real block and the classified table are unchanged (nothing is wired to the gate). Next, in
this order: (1) D5: a trivial positivity criterion (`positive_constructor := unit`) with its
`PositivityStable` instance, the concrete pass `md -> md'` (D2: replace `decl_type` of assumption constructor
arguments by the replayed reduct, rebuild `cstr_type` by the `cstr_eq` formula; prove `nb_block kn md md'`
and `arities_decl md' = arities_decl md`), and `on_inductive md'` at the trivial criterion from
`on_inductive md` by context conversion (`PCUICContextConversionTyp.v`: `conv_ctx`, `cc_snoc_all`,
`ctx_inst_cc`); (2) the derivation of `tele_ceqv` (route above); (3) ruling 5: `nested_tau_cons_checked` and
the source side of `NestedMvpBodyCheck.v` generic in the criterion; (4) D1, D3, D4: the table in `mvp_orc`,
the arm, `genv_checked` reading the oracle; (5) the synthetic environment, M0; (6) (U), (K), (L), (G).
Scratch: `k1/pa/PA9.v` (assumptions of the transport theorems), `notes/run6-design.txt` ("STAGE B STATE").

Previous RESUME HERE (item 3, run 6 stage A: rulings recorded, real copy-field probe, (G) and pipeline designs, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph changes documentation only. Do NOT rebase, never
push. Decisions in force: as before, plus the five rulings listed in the section just above (class (c) and
its constructor side (E-ι) OUT OF SCOPE; (E-β) undecided, nothing implemented; elaborator under `tCase` etc.
approved; (G) designed; trivial-criterion positivity approved). The ten conjuncts on the real block are
unchanged `[F;T;T;F;F;F;T;F;F;F]`; the classified table has a new column (which ruling blocks which real
field). Progress is now measured on a SYNTHETIC environment (M0, then M1, M2, M3). Next, in this order:
(1) D6, the block-level semantic transport (new leaf file after `ModelNestedEnvCons` in the build order);
(2) D5, the trivial criterion, `on_inductive md'` by context conversion, `nested_tau_cons_checked` generic
in the criterion; (3) D1, D2, D4, D3 the table, the pass, the gate arm, `genv_checked` reading the oracle;
(4) the synthetic environment and M0 verdict tests; (5) (U), (K), (L), then the iteration of the (G) note.
Scratch tools as before, plus `k1/b/N5.v` .. `N5e.v` (real copy fields) and `notes/run6-design.txt`.

Previous RESUME HERE (item 3: N-B part (i) first stage DONE: certified steps + typed conversion + model reading, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph adds `NestedMvpNorm.v`, `ModelNestedNorm.v`,
`NestedMvpNormTests.v` (leaf files, not wired to the gate) and the section just above. Do NOT rebase, never
push. Decisions in force: as before, plus N-B and its rule (the elaborator only inserts lifts; any change of
the declared block up to conversion is done in the gate and justified semantically). Class (c) stays OUT OF
SCOPE. The ten conjuncts on the real block are unchanged `[F;T;T;F;F;F;T;F;F;F]`; the classified table is
unchanged (28 false field-level lines). Decisions asked from the coordinator (see the section above):
(E-ι) constructor nodes built at the unlifted container parameter, (E-β) / R-El5 the η-expanded lift of a
function-typed argument, R-El4 the elaborator under `tCase`. Next, in this order: (1) the pass of part (i)
(`md'` from per-field certificates; `on_inductive md'` from `on_inductive md` is part (ii)); (2) part (iii)
(source side of `NestedMvpBodyCheck.v` and `nested_tau_cons_checked` generic in the positivity criterion);
(3) part (iv) transport of `new_ind_model`; (4) part (v) the gate arm. Since (N) alone flips no line and 11
of the 20 fields then stop on (G) (opaque key) and (U) / (K) / (L), a successor may prefer to design (G)
first: it decides whether the normalization has to act on the FIELDS OF THE COPIES (after instantiation at
the key) rather than on the fields of the block, which changes where `md'` is taken (the compiled target
rather than the source). Scratch tools as before, plus `k1/b/N4.v`, `N4b.v`, `N4c.v` (certificate generator
replayed by the committed `mvp_nred`), `k1/pa/PA8.v` (assumptions of the new theorems), and the notes
`notes/nb-design-notes.txt`.

Previous RESUME HERE (item 3: decision N-B taken, step 0 DONE, design note written, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph only adds the section just above (step 0 result and
the N-B design note, no code). Do NOT rebase, never push. Decisions in force: as before, plus N-B and its rule
(the elaborator only inserts lifts; any change of the declared block up to conversion is done in the gate and
justified semantically). Class (c) stays OUT OF SCOPE. The ten conjuncts on the real block are unchanged
`[F;T;T;F;F;F;T;F;F;F]`; the classified table is unchanged (28 false field-level lines), with two NEW pieces
identified behind the 20 refused fields: (U) and (G), see the section above. Next: part (i) of the design
note (file `NestedMvpNorm.v`: step checks, typed conversion with boundary for β, then δ, then ι, then the
pass), then (ii)-(v); (N) alone flips no line of the table. Scratch tools as in the previous paragraph, plus
the probes `k1/b/N0.v` (deep scratch normalizer + committed gate), `N1.v` (emulation of the upstream lazy
closure), `N2.v` (per-field classification) and the notes `notes/nb-design-notes.txt` in the scratchpad.

Previous RESUME HERE (steps 1a, 1a2, 1b, 2a, 1c index side, (c1), 2b DONE; item 3 STOPPED FOR A DECISION, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph only adds the section just above (design and
measurement of the first sub-item of item 3, no code), on top of step 2b. Do NOT rebase, never push.
Decisions in force: as before (class (c), container universe instance, is OUT OF SCOPE: nothing imitating
cumulativity for inductives, never relate distinct instances of an inductive). The real block is measured
over `mvp_elab_env_b` (bodies elaborated). State of the order of work fixed by the coordinator:
1. small gate gaps: (a), (a2), (b), (c) index side, (c1) DONE. (c2) (open non-variable redex arguments,
   `prim_array_hyps` fields 2 and 3) NOT started: it is the only failing part of the copy key
   `primitive_typing_hyps`, and it needs the semantic layer named in option N-B above.
2. conversion steps: (2a), (2b) DONE, all seven copy leads true. The orig leads of `type_Ind`,
   `type_Construct`, `type_Proj` also need class (c): they stay false.
3. shape gaps: first sub-item measured and designed, NOT coded. DECISION NEEDED: option N-A
   (normalization in the untrusted elaborator, the modelled block has unfolded premises) or option N-B
   (normalization in the gate, transported semantically; needs membership of open block-free terms under
   the field telescope, which also closes (c2)). After the decision: (N), then (K) container occurrence as
   key argument, then (L) key lambda with a container body; then `convSpec0` (independent of (N)).
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/b/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors; recompile it first after any change of the gate files), `C3.v`, `D3.v`
(why-lines P1 to P4), `D5.v` / `D7.v` (printers of the copy leads), `E1.v`, `E3.v` (index side and β key of
each key), `E4.v` (ten conjuncts), `F1.v` (parts of `mvp_xcv` per copy lead), `G1.v` (fields of a
constructor and bodies of constants, with `tCase` printed); `k1/c` holds the same probes over the stage 4
environment plus `D2.v` (keys), `D6.v` (β fields, argument by argument); `t1/run.sh` (verdicts inside the
functor).

Previous RESUME HERE (steps 1a, 1a2, 1b, 2a, 1c index side, (c1), 2b of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 2b, section just above, on top of steps
1a, 1a2, 1b, 2a, 1c index side, 1c (c1). Do NOT rebase, never push. Decisions in force: as before (class
(c), container universe instance, is OUT OF SCOPE: nothing imitating cumulativity for inductives, never
relate distinct instances of an inductive). The real block is measured over `mvp_elab_env_b` (bodies
elaborated). Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a), (a2), (b) DONE; (c) index side and (c1) DONE. (c2) (open non-variable redex
   arguments, `prim_array_hyps` fields 2 and 3) is classified in the step 1c (c1) section and NOT started:
   it needs typing soundness of `interp` for open terms under a valuation satisfying the field telescope,
   a new semantic layer; it is now the ONLY failing part of the copy key `primitive_typing_hyps`.
   DECISION NEEDED before starting it.
2. conversion steps: (2a), (2b) DONE: all seven copy leads of the two keys are true. What is left of this
   item is the δ of a constant whose declared type is at another sort than the comparison (orig leads of
   `type_Ind`, `type_Construct`, `type_Proj`); those lines ALSO need class (c), so they stay false.
3. NEXT: the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8
   fields and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5;
   `case_*`; let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design
   here before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/b/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors; recompile it first after any change of the gate files), `C3.v`, `D3.v`
(why-lines P1 to P4), `D5.v` / `D7.v` (printers of the copy leads), `E1.v` (cost and pin of the pass with
bodies), `E3.v` (index side and β key of each key), `E4.v` (ten conjuncts), `F1.v` (parts of `mvp_xcv` per
copy lead; needs `D5.v` recompiled after `C1.v`); `k1/c` holds the same probes over the stage 4 environment
plus `D2.v` (keys), `D6.v` (β fields, argument by argument); `t1/run.sh` (verdicts inside the functor).

Previous RESUME HERE (steps 1a, 1a2, 1b, 2a, 1c index side and (c1) of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 1c (c1), section just above, on top of
steps 1a, 1a2, 1b, 2a, 1c index side. Do NOT rebase, never push. Decisions in force: as before (class (c),
container universe instance, is OUT OF SCOPE: nothing imitating cumulativity for inductives, never relate
distinct instances of an inductive). The real block is measured over `mvp_elab_env_b` (bodies elaborated).
Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a), (a2), (b) DONE; (c) index side and (c1) DONE: the key `ctx_inst` passes its whole
   container check on the real block. (c2) (open non-variable redex arguments, `prim_array_hyps` fields 2
   and 3) is classified in the section above and NOT started: it needs typing soundness of `interp`
   for open terms under a valuation satisfying the field telescope, a new semantic layer.
2. conversion steps: (2a) DONE. (2b) NEXT: the three trace steps of the design paragraph in the step 2a
   section (δ at the head of an application then β; congruence under a lambda; `conv_up_up` at an
   inductive argument), for the copy leads of `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps` (the
   index side of the key `primitive_typing_hyps` fails for the same reason); then `prim_array_hyps`
   (stacked lifts at a constructor argument). The δ of a constant whose declared type is at another sort
   than the comparison (orig leads of `type_Ind`, `type_Construct`, `type_Proj`) stays as planned, but
   those lines also need class (c).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/b/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors; recompile it first after any change of the gate files), `C3.v`, `D3.v`
(why-lines P1 to P4), `D5.v` / `D7.v` (printers of the copy leads), `E1.v` (cost and pin of the pass with
bodies), `E3.v` (index side and β key of each key), `E4.v` (ten conjuncts); `k1/c` holds the same probes
over the stage 4 environment plus `D2.v` (keys), `D6.v` (β fields, argument by argument); `t1/run.sh`
(verdicts inside the functor).

Previous RESUME HERE (steps 1a, 1a2, 1b, 2a, 1c index side of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 1c (index side), section just above, on
top of steps 1a, 1a2, 1b, 2a. Do NOT rebase, never push. Decisions in force: as before (class (c),
container universe instance, is OUT OF SCOPE: nothing imitating cumulativity for inductives, never relate
distinct instances of an inductive). The real block is measured over `mvp_elab_env_b` (bodies elaborated).
Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a), (a2), (b) DONE; (c) index side DONE.
   (c1) NEXT: a closed constant as domain annotation of a β-field redex. `mvp_wf 0`
   (`NestedMvpCompile.v`) has no `tConst` case. Plan: `mvp_wfc (x : bool) k t` = `mvp_wf` plus
   `tConst _ _ => x`, the gate using `mvp_wfc mvp_extb 0` (equal to `mvp_wf 0` when the flag is off), the
   semantic side `mvp_wfc true 0` with `mvp_wfc_wfm` next to `mvp_wf_wfm` (`wfm` has a `tConst` case), and
   monotonicity of `mvp_beta_okb` in its `aok` argument. Sites: `mvp_beta_fieldb` (`NestedMvpTarget.v`),
   `tau_ifield_certb` / `tau_spec_beta` / `tau_fd_inv*` (`ModelNestedTauCorr.v`), `tau_copy_ifield_certb`
   (`ModelNestedTauCert.v`), the two statements of `NestedMvpCtorTyping.v` that mention
   `mvp_beta_okb (mvp_wf 0)`; the closed-gate sites (`ModelNestedMvpCorr.v`,
   `ModelNestedIndexedRealization.v`) can stay. With the index side done, (c1) should make the key
   `ctx_inst` pass `mvp_container_capb_at` (to be measured).
   (c2) non-variable redex arguments (`prim_array_hyps` fields 2, 3: a new shape, `xok` is constantly
   false): needs a design here first.
2. conversion steps: (2a) DONE. (2b): the three trace steps of the design paragraph in the step 2a section
   (δ at the head of an application then β; congruence under a lambda; `conv_up_up` at an inductive
   argument), for the copy leads of `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps` (the index side
   of the key `primitive_typing_hyps` fails for the same reason); then `prim_array_hyps` (stacked lifts at
   a constructor argument). The δ of a constant whose declared type is at another sort than the comparison
   (orig leads of `type_Ind`, `type_Construct`, `type_Proj`) stays as planned, but those lines also need
   class (c).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/b/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors; recompile it first after any change of the gate files), `C3.v`, `D3.v`
(why-lines P1 to P4), `D5.v` / `D7.v` (printers of the copy leads), `E1.v` (cost and pin of the pass with
bodies), `E3.v` (index side of the β keys); `k1/c` holds the same probes over the stage 4 environment plus
`D2.v` (keys), `D6.v` (β fields); `t1/run.sh` (verdicts inside the functor).

Previous RESUME HERE (steps 1a, 1a2, 1b, 2a of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 2a (section just above), on top of steps
1a, 1a2, 1b. Do NOT rebase, never push. Decisions in force: as before (class (c), container universe
instance, is OUT OF SCOPE: nothing imitating cumulativity for inductives, never relate distinct instances
of an inductive). From now on the real block is measured over `mvp_elab_env_b` (bodies elaborated).
Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a) DONE, (a2) DONE, (b) DONE.
   (c) the β keys: classified in the step 1a2 section; (c1) a closed constant as domain annotation of a
   β-field redex (`mvp_wf 0` has no `tConst` case; the typing side `copy_beta_args_all` does not use the
   `aok` argument and the semantic side only uses `mvp_wf_wfm : mvp_wf k t -> wfm (fun _ => true) k t`,
   and `wfm` has a `tConst` case, so a wider closedness test is enough; sites listed in the step 1a2
   section), (c2) non-variable redex arguments (`prim_array_hyps` fields 2, 3: a new shape, `xok` is
   constantly false). For `ctx_inst` the index side `mvp_beta_idx_okb` is also false (`mvp_blead_okb` is a
   syntactic lead check; it needs the conversion oracle as the copy leads got in E1), so (c1) alone
   flips no conjunct on the real block.
2. conversion steps: (2a) DONE. (2b) NEXT: the three trace steps of the design paragraph above (δ at the
   head of an application then β; congruence under a lambda; `conv_up_up` at an inductive argument), for
   the copy leads of `prim_int_hyps`, `prim_float_hyps`, `prim_string_hyps`; then `prim_array_hyps`
   (stacked lifts at a constructor argument). The δ of a constant whose declared type is at another sort
   than the comparison (orig leads of `type_Ind`, `type_Construct`, `type_Proj`) stays as planned, but
   those lines also need class (c).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/b/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors), `C3.v`, `D3.v` (why-lines P1 to P4), `D5.v` / `D7.v` (printers of the copy
leads), `E1.v` (cost and pin of the pass with bodies); `k1/c` holds the same probes over the stage 4
environment plus `D2.v` (keys), `D6.v` (β fields); `t1/run.sh` (verdicts inside the functor).

Previous RESUME HERE (steps 1a, 1a2, 1b of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 1b (section just above), on top of steps
1a and 1a2. Do NOT rebase, never push. Decisions in force: as before (class (c), container universe
instance, is OUT OF SCOPE: nothing imitating cumulativity for inductives, never relate distinct instances
of an inductive). Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a) DONE, (a2) DONE, (b) DONE.
   (c) the β keys: classified in the step 1a2 section; (c1) a closed constant as domain annotation of a
   β-field redex (`mvp_wf 0` has no `tConst` case; the typing side `copy_beta_args_all` does not use the
   `aok` argument and the semantic side only uses `mvp_wf_wfm : mvp_wf k t -> wfm (fun _ => true) k t`,
   and `wfm` has a `tConst` case, so a wider closedness test is enough; sites listed in the step 1a2
   section), (c2) non-variable redex arguments (`prim_array_hyps` fields 2, 3: a new shape, `xok` is
   constantly false). Note that for `ctx_inst` the index side `mvp_beta_idx_okb` is also false
   (`mvp_blead_okb` is a syntactic lead check failing like the copy leads), so (c1) alone flips no
   conjunct on the real block.
2. conversion steps: REVISED by the finding of step 1a2. First elaborate the bodies of constants in
   `NestedMvpElab.v` (`mvp_elab_gdecl` keeps `cst_body`; untrusted pass; pin and test as for stage 4; watch
   the cost, the environment has thousands of constants and may never be bound by `Eval vm_compute`),
   then measure; expected to need δ at the head of an application followed by β for the prim leads, and
   nothing new for the `ctx_inst` leads. The δ of a constant whose declared type is at another sort than
   the comparison (orig leads of `type_Ind`, `type_Construct`, `type_Proj`) stays as planned, but those
   lines also need class (c).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/c/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors), `C3.v`, `D3.v` (why-lines P1 to P4), `D2.v` (keys), `D5.v` / `D7.v` (printers
of the copy leads), `D6.v` (β fields), `t1/run.sh` (verdicts inside the functor).

Previous RESUME HERE (steps 1a, 1a2 of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 1a2 (section just above), on top of step
1a. Do NOT rebase, never push. Decisions in force: as before (class (c), container universe instance, is
OUT OF SCOPE: nothing imitating cumulativity for inductives, never relate distinct instances of an
inductive). Order of work fixed by the coordinator, with its current state:
1. small gate gaps: (a) DONE, (a2) DONE.
   (b) NEXT: a block parameter variable as key argument in `mvp_arg_capb`. Design: new LAST disjunct
   `mvp_par_arg_okb` guarded by `mvp_extb`: `a = tRel j`, `#|caps| <= j`,
   `nth_error md.(ind_params) (j - #|caps|) = Some d`, `d.(decl_type) == T`, `closedn 0 T`,
   `mvp_ufreeb ue T`, `T` inferable by `mvp_infer` in the empty context, with
   `T := subst_instance ui p.(decl_type)`; previous text kept as `mvp_arg_e2s4_capb` with
   `mvp_arg_capb_of_e2s4`. Consumers to extend: `copy_arg_src` in `NestedMvpCtorTyping.v` (typing by
   `type_Rel`, `nth_error_app_ge`, `copy_caps_len`), `tau_arg_g` / `tau_arg_mem` / `tau_args_of_capb` in
   `ModelNestedTauSource.v` (seventh semantic form `tau_par_arg`; membership by `tau_cap_env_pars`,
   `tsat_nth` on `sndS Bs_fit`, `interp_closed`, `interp_closedu_instance`; block-freeness by
   `tau_free_of_check`), `mvp_arg_capb_none`, `mvp_arg_capb_of_e2s2`. A draft edit script exists in the
   session scratchpad (`ed/par1.py`, unchecked proofs); it is not in the repository.
   (c) the β keys: classified above; (c1) constant domain annotation, (c2) non-variable redex arguments.
2. conversion steps: REVISED by the finding above. First elaborate the bodies of constants in
   `NestedMvpElab.v` (untrusted pass; pin and test as for stage 4), then measure; expected to need δ at the
   head of an application followed by β for the prim leads, and nothing new for the `ctx_inst` leads. The δ
   of a constant whose declared type is at another sort than the comparison (orig leads of `type_Ind`,
   `type_Construct`, `type_Proj`) stays as planned, but those lines also need class (c).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/c/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors), `C3.v`, `D3.v` (why-lines P1 to P4), `D2.v` (keys), `D5.v` / `D7.v` (printers
of the copy leads), `D6.v` (β fields), `t1/run.sh` (verdicts inside the functor).

Previous RESUME HERE (step 1a of the gate gaps DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is step 1a (section just above), on top of E2
stage 4. Do NOT rebase, never push. Decisions in force: as before, plus (coordinator, 2026-11-10): class (c)
(container universe instance) is OUT OF SCOPE here (upstream work on cumulative inductives): add nothing
that imitates cumulativity for inductives, never relate distinct instances of an inductive. Order of work
fixed by the coordinator:
1. small gate gaps: (a) DONE. (a2) NEW, found by the measurement after (a): one β step in the conversion
   oracle (`T` against `tApp .. (tLambda ..) a` with `T == body{0:=a}`; sound by `conv_beta` + `conv_Sym` +
   `type_Conv`; guard it by `mvp_extb`; either re-infer the parts with `mvp_infer_app` / `mvp_check_app` or
   invert the typing of the redex) for the leads of `prim_int/float/string_hyps`. (b) a block parameter
   variable as key argument in `mvp_arg_capb` (design sketch: new last disjunct `mvp_par_arg_okb`:
   `a = tRel (#|caps| + i)`, `nth_error md.(ind_params) i = Some d` without body,
   `d.(decl_type) == subst_instance ui p.(decl_type)`, that type closed, universe-closed and block-free as in
   `mvp_cap_binder_okb`; consumers to extend: `copy_arg_src` in `NestedMvpCtorTyping.v` (typing by
   `type_Rel`, `nth_error_app_ge`), `tau_arg_g` / `tau_arg_mem` / `tau_args_of_capb` in
   `ModelNestedTauSource.v` (new semantic form, membership by `tau_cap_env_pars` + `ModelFix.tsat_nth` on
   `Bs_fit` + `interp_closed`), `mvp_arg_capb_none`, and the chain of `_of_` lemmas in `NestedMvpTarget.v`).
   (c) classify then fix the β keys refused by `mvp_beta_okb` (`ctx_inst_ass` field 6: flags
   `[fieldb; late; is_beta; single; okb; src; redb; alt] = [F; T; T; T; F; F; F; T]`, so the failing conjunct
   is the argument check `mvp_beta_okb (mvp_wf 0) ..` of the redex, and the index side
   `[index free; no beta; blead ok] = F F F`; then `prim_array_hyps` fields 2, 3).
2. conversion steps without inductive cumulativity: δ of a constant whose declared type is at another sort
   than the comparison (`mvp_delta_head`), lifts at inductive-argument positions under `cs_ind` with EQUAL
   instances (copy leads of `ctx_inst_nil/ass/def`).
3. the shape gaps older than E2, largest first (`All_local_env (fun Γ j => lift_typing typing ..)` 8 fields
   and the β-redex fields of Prod / Lambda / LetIn / App 4 fields; `All` with an applied key 5; `case_*`;
   let-in fields of `type_Case`; container inside a container; `convSpec0`): write a short design here
   before coding each, and measure first that it is the first failing subterm.
After each stage rerun the probes on the real block and update the classified table.
Scratch tools (session scratchpad, not in the repository): `mk.sh` / `mkk.sh` (bare file names), `mkall.sh`
(whole directory), `pa.sh` (assumptions of the public theorems), `k1/c/run.sh` with probes `C1.v` (ten
conjuncts, per-key vectors), `C3.v`, `D3.v` (why-lines P1 to P4), `D2.v` (keys), `t1/run.sh` (verdicts
inside the functor).

Previous RESUME HERE (E2 stages 0, 1, 1b, 2, 3, 4 DONE and the real block measured, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E2 stage 4 (sections "E2 stage 4 DONE" and
"E2 measurement on the real block elaborated by `NestedMvpElab.v`" above), on top of stage 3. Do NOT rebase,
never push. Decisions in force: as in the previous paragraph. State: the elaborator exists, is pinned and
tested; on the real block the gate is `false` on 7 of 10 conjuncts and every false line is classified in the
table above. E2 as designed is complete; what is left is NOT lift insertion. Next actions, by what they
unlock (each needs a decision, none is started):
(a) the conversion steps CONV: δ of a constant whose declared type is at another sort than the comparison
    (`mvp_delta_head`), and lifts at inductive-argument positions (a `tUp` step under the `cs_ind`
    congruence, or lift-stripping on both sides when the instances are equal). Without class (c) this
    unlocks the 3 copy leads of `ctx_inst` only; with class (c) also the 3 orig leads.
(b) class (c) (ruled out of scope here): alone it unlocks `type_Proj` field 16 and the `indexed` conjunct.
(c) R-El1 in the elaborator (head normalisation of the function type before reading the domain; needs a
    reduction in an untrusted pass): `type_Proj` field 17.
(d) the lambda case of `mvp_infer_cv` and a comparison insensitive to binder names; a block parameter as key
    argument (`mvp_arg_capb`); the β keys of `ctx_inst_ass` and `prim_array_hyps` (not classified further:
    start from `mvp_beta_okb` on `ctx_inst_ass` field 6).
(e) the pre-E2 shape gaps, which are 20 of the 28 false field lines and independent of all the above:
    `All_local_env (fun Γ j => lift_typing typing ..)`, the β-redex fields of Prod / Lambda / LetIn / App,
    `All` with an applied key, `case_*`, `convSpec0`, the let-in fields of `type_Case`, a container inside
    a container (`prim_array_hyps`).

Previous RESUME HERE (E2 stages 0, 1, 1b, 2, 3 DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E2 stage 3 (section "E2 stage 3 DONE (K1)" above),
on top of stages 2, 1b, 1, 0. Do NOT rebase, never push. Decisions in force: as in the previous paragraph,
plus the rulings of 2026-11-10 (class (c) out of scope, classify only; `mvp_orc_memo` and the stage 2
mechanism accepted; remaining closed-inference / syntactic sites generalised only on demonstrated need;
class (e) not implemented). Exact next action: (4) the untrusted elaborator `NestedMvpElab.v` with its test
file, then the per-conjunct table on the elaborated real block (scratch probes, booleans only) with the
classification of every false line.

Previous RESUME HERE (E2 stages 0, 1, 1b, 2 DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E2 stage 2 (section "E2 stage 2 DONE" above), on
top of stages 1b, 1, 0 (design document `setmodel/design/E2_TUP_DESIGN.md`). Do NOT rebase, never push.
Decisions in force: user ruling on class (c) (cumulativity for inductives is separate work, nothing of it
here); D1-D6 of the header of the design document; capture mode only, the closed gate reads no input; the
previous gate and theorems stay by name and text, extended ones beside them (`mvp_env_okb_x`, `mvp_env_okb_u`,
`checked_*_x`, `checked_*_u`). State: the capture gate takes the inputs `mvp_orc` (lift oracle + trace table);
accepted with lifts: a lifted type as index argument of a result (stage 1), a closed key argument with lifts
(stage 1b), an argument whose type equals the expected one up to outer lifts at the positions compared up to
conversion (stage 2). Measured on the prototype (section just above): K1 is REQUIRED for the elaborated block (the key of
`type_Prim` gets a lifted body and is no longer recognised), `type_Proj` fails on class (c) only, `type_Ind`
moves to accepted. Exact next action, in order: (3) K1, lifted key body (design stage 3): FIRST the
invariance lemma of the compiler (compiled target of every previously accepted block unchanged, as
`mvp_compile_ref` / `mvp_compile_g7e1_unchanged`), then `mvp_lam_body` / `mvp_beta1` / `mvp_beta_leaf` in
`NestedMvpCompile.v`, `lam_occ_arg`, `mvp_beta_key_okb`, `mvp_key_indices`, the G7c-1 case of
`NestedMvpCtorTyping.v`; (4) the untrusted elaborator `NestedMvpElab.v` (prototype
`e2/ProbeElab3.v` in the scratchpad of the design, to be recompiled: its `.vo` is stale) and the rerun of the
per-conjunct table (`e1w` probes) on the elaborated block, computing booleans only (never bind the
re-annotated environment with `Eval vm_compute`), with the candidate pairs of `mvp_env_okb_u` taken from the
lifts the elaborator emits; classify each remaining failure as class (c), class (e), a remaining
closed-inference site (section "E2 stage 1b"), a syntactic site (section "E2 stage 2", deviations), or other.

Previous RESUME HERE (E2 stages 0, 1, 1b DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E2 stage 1b (section "E2 stage 1b DONE" above),
on top of stage 1 and stage 0 (design document `setmodel/design/E2_TUP_DESIGN.md`). Do NOT rebase, never push.
Decisions in force: user ruling on class (c) (cumulativity for inductives is separate work, nothing of it
here); D1-D6 of the header of the design document; capture mode only, the closed gate reads no input; the
previous gate and theorems stay by name and text, extended ones beside them (`mvp_env_okb_x`, `mvp_env_okb_u`,
`checked_*_x`, `checked_*_u`). State: the capture gate takes the inputs `mvp_orc` (lift oracle + trace table);
the inference has the lift case; accepted with a lift: a lifted type as index argument of a result, a closed
key argument with lifts. Exact next action, in order: (2) comparison of types up to outer lifts and a lift
normal form (design stage 2: `mvp_up_norm`, `mvp_ty_eqb`, at the three check positions of `mvp_infer_app` /
`mvp_infer_cv` and in `mvp_check_up`; pinned today as rejected by the third component of `up_idx_rejected` and
`up_key_rejected`, which will flip to accepted only if the lifts compose to the expected sort); (3) K1, lifted
key body, invariance lemma of the compiler first (design stage 3); (4) the untrusted elaborator
`NestedMvpElab.v` and the rerun of the per-conjunct table (`e1w` probes) on the elaborated block; the remaining
closed-inference sites of the section above when the table asks for them.

Previous RESUME HERE (E2 stages 0-1 DONE, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E2 stage 1 (section "E2 stage 1 DONE" above), on
top of the stage-0 commit (design document `setmodel/design/E2_TUP_DESIGN.md`, section "E2 stage 0"). Do NOT
rebase, never push. Decisions in force: user ruling on class (c) (cumulativity for inductives is separate work,
nothing of it here); D1-D6 of the header of the design document; capture mode only, the closed gate reads no
input; the previous gate and theorems stay by name and text, extended ones beside them (`mvp_env_okb_x`,
`mvp_env_okb_u`, `checked_*_x`, `checked_*_u`). State: the capture gate takes the inputs `mvp_orc` (lift
oracle + trace table); the inference has the lift case; the only new acceptance is a lifted type as index
argument of a result. Exact next action, in order: (1b) lifted closed key argument (the DESIGN GAP of the
section above: `mvp_closed_arg_okb` uses the closed inference; add a capture-only alternative as a last
disjunct of `mvp_arg_capb`, by a closed inference with lifts, extend `copy_arg_src` in
`NestedMvpCtorTyping.v` and the closed-argument case of `ModelNestedTauSource.v`); (2) comparison of types up
to outer lifts and a lift normal form (design stage 2); (3) K1, lifted key body, invariance lemma of the
compiler first (design stage 3); (4) the untrusted elaborator `NestedMvpElab.v` and the rerun of the
per-conjunct table (`e1w` probes) on the elaborated block.

Previous RESUME HERE (E1 steps 1-3 DONE, E5 deferred, E2 out of scope, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E1 step 3 (section "E1 step 3 DONE" above), on top of
`23976e470` (step 2) and `b3284dcac` (step 1). Verification on this commit: see the "Verification" line of the
section above. Do NOT rebase, never push. Decisions in force: E5 deferred (the gate calls the untrusted
structural generators `mvp_delta_gen` / `mvp_cong_gen`, only the trace checker `mvp_conv_trb` is trusted; no
certificate argument, no `checked_*_tr`; `mvp_cv_table` works at every site); E2/B14, Tier 2, β/ι out of scope.
State of E1 Tier 1: every telescope check of capture mode that the design lists as "later sites" is up to
conversion (result index `mvp_indexed_capb`, occurrence index `mvp_order_capb`, copy lead and container index
context in `mvp_copy_capb`); still syntactic: `mvp_fields_okb`, `mvp_args_capb`, `mvp_beta_key_okb`,
`mvp_late_okb`, `mvp_blead_okb`. On the real typing block no table line moved in steps 1-3 and every first
failure of a telescope check is B14, so nothing more can be measured or turned green before E2. Exact next
action: decide E2 (the `tUp` elaborator, design pass in progress elsewhere) together with E5 (what the gate
takes as input); then (a) implement E2, (b) rerun `e1w/ProbeE1e.v` / `ProbeE1f.v` / `ProbeE1d.v` to see which
conversion step kinds are missing behind B14 (β/ι are the candidates not implemented), (c) only if the measure
asks for it, extend the remaining syntactic families (`mvp_fields_okb`, `mvp_args_capb`, `mvp_beta_key_okb`)
with the same pattern (cv-parametric check, monotone, previous gate by name).

Previous RESUME HERE (E1 steps 1-2 DONE, step 3 OPEN, E5 deferred, E2 out of scope, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E1 step 2 (section "E1 step 2 DONE" above), on top of
`b3284dcac` (step 1). All setmodel targets build; the full chain was NOT rerun on this commit. Do NOT rebase,
never push. Decisions in force: E5 deferred; E2/B14, Tier 2, β/ι out of scope. Exact next action: (3) the
copy-side and occurrence telescopes (`mvp_copy_lead_okb`, `mvp_orig_inst_ixb`, `mvp_ctx_check_app`) over
`mvp_infer_cv` / `mvp_inst_check_cvi`, each `old || new` (or monotone in the oracle) with the previous gate kept
by name. On the real block none of this can turn the gate green before E2.

Previous RESUME HERE (E1 step 1 DONE, steps 2-3 OPEN, E5 deferred, E2 out of scope, 2026-11-10).
Branch `setmodel-m5`; the commit carrying this paragraph is E1 step 1 (section "E1 step 1 DONE" above), on top of
`48a8415a8`. All setmodel targets build; the full chain was NOT rerun on this commit (it is rerun before the
last code commit of the E1 series). Do NOT rebase, never push. Decisions in force: E5 deferred (keep the gate
calling the untrusted structural generator, no certificate argument, no `checked_*_tr`, keep `mvp_cv_table`
working); E2/B14, Tier 2, β/ι out of scope. Exact next action: (2) congruence steps `cs_ind` / `cs_app` in the
trace format and in `mvp_conv_trb` (generalise its type index from a sort to a term; unchanged components typed
by `mvp_check_app`; soundness by `conv_Ind` / `conv_App`), with a structural congruence generator and the gate
oracle `old || new`; (3) the copy-side and occurrence telescopes (`mvp_copy_lead_okb`, `mvp_orig_inst_ixb`,
`mvp_ctx_check_app`) over `mvp_infer_cv`. On the real block none of this can turn the gate green before E2.

Previous RESUME HERE (item 6 DONE, E1 design + smallest instance DONE, E5 OPEN, E2 decided but out of scope, 2026-11-10).
Branch `setmodel-m5`: item 6 is `670859a9e`, the E1 design is `7d214e095`, and the commit carrying this paragraph
is the smallest E1 instance (section "E1 smallest instance DONE" above). The FULL chain was rerun on this commit's tree: eight directories status 0, `test-universe-state.py` and `test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails only at its known stale last check after 52 PASS lines.
`Print Assumptions checked_sprop_consistency` unchanged (same 60 names: 27 IZFU `Z.*` parameters plus primitive
Int63/Float/String). Do NOT rebase (`origin/fully-annotated-syntax` is 7 commits past the base 74c0c6d30); never
push. Decisions in force: item 6 scoped (done); E1 = option (a); E2 decided by the user (record above) but NOT
to be implemented from this branch's current scope (no `tUp` elaborator, no `tUp` case, no `leq_sort` checker).
Waiting on the coordinator: **E5** (how externally produced certificates reach the gate; today the gate calls the
untrusted structural generator `mvp_delta_gen`, see "Deviation from the letter of the E1 decision").
Exact next action, in this order: (1) extend Tier 1 to the comparison sites INSIDE inference: `mvp_infer_cv lk oki cv` (copy of `mvp_infer_app`
with `(Ta == A) || cv ..` at the argument/domain comparison and in the `tInd` / `tConstruct` argument loops),
`mvp_infer_cv_of_app` (old result preserved: same `Some T`), `mvp_infer_cv_sound`; this is where
`aname` vs `binder_annot name` and `context` vs `list context_decl` show up (small B3 of the G7e list). The
comparison sort there is the sort of the domain, which `mvp_infer_app` does not return today: take it from the
binder annotation `sA` of the `tProd` and from `decl_sort` in telescopes. (2) Add the congruence steps `cs_ind`
and `cs_app` to the trace format and to `mvp_conv_trb` (needed for `list aname` vs `list (binder_annot name)`);
their soundness needs `conv_Ind` / `conv_App`, hence typings of the arguments: check them with `mvp_infer_app`
inside the trace checker. (3) Then the copy-side and occurrence telescopes (`mvp_copy_lead_okb`,
`mvp_orig_inst_ixb`, `mvp_ctx_check_app`). Tier 2 (compiling a normalised view; β/ι; B3 + B6 proper) needs E5
and the transfer lemma and is not started. On the real block none of this can turn the gate green before E2.

Previous RESUME HERE (item 6 DONE, E1 design WRITTEN, E2 decided but out of scope, 2026-11-10). Branch `setmodel-m5`:
item 6 is `670859a9e`; the commit carrying this paragraph adds only documentation (the E2 record and the
section "E1 design" above). The FULL chain was rerun on `670859a9e`: eight directories status 0,
`test-universe-state.py` and `test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails only at
its known stale last check after 52 PASS lines. `Print Assumptions checked_sprop_consistency` unchanged (same
60 names). Do NOT rebase (`origin/fully-annotated-syntax` is 7 commits past the base 74c0c6d30); never push.
Decisions in force: item 6 scoped (done); E1 = option (a) (design above; open sub-decision E5 on how external
certificates reach the gate, needed only for Tier 2); E2 decided by the user (record above) but NOT to be
implemented from this branch's current scope: no `tUp` elaborator, no `tUp` case, no `leq_sort` checker.
Exact next action: implement the smallest instance of the E1 design, in this order: (1) new file
`NestedMvpConv.v` (in `_RocqProject.in` and `_RocqProject`): `mvp_cstep`, `mvp_delta_head`, `mvp_conv_trb`,
`mvp_conv_trb_sound`, `mvp_cv_table`, `mvp_delta_gen`, `mvp_cv_delta`; (2) `mvp_inst_check_cv` with
`_sound` and `_of_app`; (3) `mvp_res_inst_cvb` in `mvp_indexed_capb`, consumer `orig_res_inst`
(`NestedMvpCtorTyping.v`), previous capture gate kept as `mvp_nested_cap_i6_okb`; (4) tests; then the full
chain and `Print Assumptions`.

Previous RESUME HERE (item 6 DONE, E1 decided = option (a), E2 NOT decided, 2026-11-10). Branch `setmodel-m5`; item 6 is
the commit carrying this paragraph, on top of `2f14de4f0`. All setmodel targets build; `Print Assumptions
checked_sprop_consistency` unchanged (same 60 names). The FULL chain has NOT been rerun since `bc788caaa`; it
must be rerun before the last code commit of the run. Do NOT rebase (`origin/fully-annotated-syntax` is 7
commits past the base 74c0c6d30); never push.
Decisions in force (coordinator): item 6 scoped (done); E1 = option (a): an untrusted normaliser outside the
gate produces reduction traces, the gate checks the traces structurally and still accepts the ORIGINAL block,
no fuel in the gate or the proofs; E2 (B14, implicit cumulativity / `tUp`) NOT decided: implement nothing for
it (no `tUp` elaborator, no `tUp` case, no `leq_sort` checker); if E1 turns out to need it, stop and report.
Exact next action: (1) write the E1 design in this file at the level of detail of the earlier stages (trace
format, what the gate checks, which soundness lemma each layer needs, invariance on blocks accepted today);
(2) implement the smallest instance, "small B3" (δ-unfolding of abbreviations such as `aname` vs
`binder_annot name`, `context` vs `list context_decl`), on hand-built shapes, capture mode only; (3) full
chain, `Print Assumptions`, per-conjunct table if a stage could move it.

Previous RESUME HERE (G7e-1 + G7e-2 DONE, item 6 NOT DONE, 2026-11-10). Branch `setmodel-m5`: G7e-1 (E3) `a82e38741`,
G7e-2 (E4) `bc788caaa`, then the documentation commit carrying this paragraph. The FULL chain was rerun on `bc788caaa` (eight directories status 0, `test-universe-state.py` and `test-nested-universe-sharing.py` pass, `test-nested-positivity.py` fails only at its known stale last check "expected 15 PCUIC typing constructors, found 18" after 52 PASS lines).
`Print Assumptions checked_sprop_consistency` unchanged (27 IZFU `Z.*` parameters and the primitive
Int63/Float/String axioms; recipe `g7e/PA.v`, run with `g7e/one2.sh`). Do NOT rebase (`origin/fully-annotated-syntax`
is 7 commits past the base 74c0c6d30); never push.
Decisions in force: E3 done, E4 done; item 6 is a go but NOT implemented (the run stopped on its context
budget before starting it); E2 (B14) NOT decided: implement nothing for it; E1 out of scope.
Exact next action: item 6 following "Item 6 ... analysis and scoped plan" above, in this order: (1) the
syntactic lemma `mvp_infer_app lk oki Γ t = Some T -> closedn #|Γ| t` and its context form in `NestedMvpInfer.v`
/ `NestedMvpILead.v`; (2) the per-key copy check as `old || new` in `mvp_container_capb_at`; (3) the package
about `J` replacing the hypothesis `mvp_ctx_check_app .. [] bc.(ind_indices)` in Section Copy of
`NestedMvpCtorTyping.v`, with `copy_index_inst` generalised; (4) the original-side telescope in
`mvp_orig_instb`; (5) tests (`avec_param_index_rejected` flips only if its key is closed; add a rejected shape
with a block parameter in an index type); then rerun `g7e/ProbeE.v`, the full chain, `Print Assumptions`.
If the coordinator prefers the general (non-closed) version, that is a larger design; ask first. Item 6 does
not move the real typing block (see the table above): the block is held by B14 (E2) and E1.

Previous RESUME HERE (G7e-2 = E4 DONE, 2026-11-10). Branch `setmodel-m5`; G7e-2 is the commit carrying this paragraph,
on top of G7e-1 `a82e38741` and G7d-2 `44b03096c`. All setmodel targets build; `Print Assumptions
checked_sprop_consistency` unchanged. The FULL chain (eight directories and the three `tools/test-*.py`) has
NOT been rerun since G7d-2; it must be rerun before the run is declared finished. Do NOT rebase, never push.
Decisions in force: E3 done, E4 done, item 6 go as `old || new` on `mvp_copy_indices_capb` (container index
contexts in the container's parameter context, instantiated in the copy), E2 (B14) NOT decided: implement
nothing for it, E1 out of scope.
Next: item 6, then the per-conjunct table (`g7e/ProbeE.v`, run with `g7e/one2.sh`), README, full chain.

Previous RESUME HERE (G7e-1 = E3 DONE, 2026-11-10). Branch `setmodel-m5`; G7e-1 is the commit carrying this paragraph,
on top of G7d-2 `44b03096c`. All setmodel targets build; `Print Assumptions checked_sprop_consistency` unchanged
(27 IZFU `Z.*` parameters and the primitive Int63/Float/String axioms). The FULL chain (eight directories and
the three `tools/test-*.py`) has NOT been rerun since G7d-2; it must be rerun before the run is declared
finished. Do NOT rebase, never push. Decisions in force: E3 go (done), E4 = option (iii) with the `max` sort
guarded so that no compiled target accepted today changes (stop and report if the needed inequalities cannot be
obtained without a `leq_sort` graph check; do not fall back to (ii)), item 6 go as `old || new` on
`mvp_copy_indices_capb`, E2 (B14) NOT decided: implement nothing for it, E1 out of scope.
Next: E4 (B13), then item 6, then the per-conjunct table (`g7e/ProbeE.v`, run with `g7e/one2.sh`), README, full
chain.

Previous RESUME HERE (G7d DONE = G7d-0 + G7d-1 + G7d-2, 2026-11-10). Branch `setmodel-m5`; G7d-2 is the commit carrying
this paragraph, on top of G7d-1 `eb116e06c` and G7d-0 `86d24981f`. Full chain green on its sources (only the
known last check of `test-nested-positivity.py` fails), `Print Assumptions checked_sprop_consistency` unchanged
(27 IZFU `Z.*` parameters and the primitive Int63/Float/String axioms). Do NOT rebase onto
`origin/fully-annotated-syntax` (it moved by 3 commits since the base 74c0c6d30; the coordinator handles
rebases); never push. Next: the G7e design
pass below is STOPPED FOR A DECISION on B14 (implicit cumulativity of the quoted source), U1 and B13; nothing of
G7e is implemented.

Previous RESUME HERE (G7d-1 DONE, 2026-11-10). Branch `setmodel-m5`. G7d-1 is the commit carrying this paragraph, on top of
G7d-0 `86d24981f`. Setmodel builds green and `Print Assumptions checked_sprop_consistency` is unchanged (27 IZFU
`Z.*` parameters and the primitive Int63/Float/String axioms); the FULL chain was last run for G7d-0 and must be
rerun before G7d is declared finished. Do NOT rebase onto `origin/fully-annotated-syntax` (it moved by one commit,
233110be3; the coordinator handles rebases). Next: G7d-2 = move the remaining capture-mode checks to
`mvp_infer_app`/`mvp_poly_inst` (list in the paragraph above), each as `old || new` or implied by the old one,
closed gate untouched; then the G7e design pass, which must also take U1, B13 and B14 into account.

Previous RESUME HERE (G7d-0 DONE, 2026-11-10). Branch `setmodel-m5`. G7d-0 is the commit carrying this paragraph, on
top of 27457dc8c. Base `origin/fully-annotated-syntax` 74c0c6d30 at the start of the session; do NOT rebase
(process note above). Nothing is pushed by the agents.

Next action: G7d proper per D2. (1) `mvp_infer_app` in `NestedMvpInfer.v` (a `tApp` case, soundness, the
extension lemma `mvp_infer t = Some T -> mvp_infer_app t = Some T`), the closed gate keeps `mvp_infer`;
(2) `mvp_poly_inst`; (3) use both in the capture-mode checks only, each as `old || new`; (4) test shape:
a `ctx_inst`-like container indexed by a polymorphic `list nat` whose block has an applied result index,
rejected pins for a constrained polymorphic declaration and for an index type over a container parameter;
(5) measure on `ra_typing`/`ra_rest` of `NestedMvpReannotTests.v` with `g7d0/Probe10r.v`, `g7d0/Probe18r.v`.
Then the G7e design pass (B3, B6, index types over container parameters) written against the table above,
and a decision on B13.

Previous RESUME HERE (G7c-3 DONE, G7d STOPPED for a decision, 2026-11-10). Branch `setmodel-m5`, base
`origin/fully-annotated-syntax` 74c0c6d30 (0 behind). Commits of this session: fdb5e7654 (G7c-3 design),
46afa76c1 (G7c-3, full chain green), then the commit carrying this paragraph (handoff only: G7d design pass).
Nothing is pushed. Every setmodel `.vo` is fresh with respect to the committed sources (no `.v` changed since
the full chain of 46afa76c1).

Waiting for: decision D1 (who produces faithful annotations; recommendation (b), an untrusted setmodel-side
re-annotation applied before the gate, as stage G7d-0) and confirmation of D2 (G7d = Q1 `mvp_infer_app` +
Q2 `mvp_poly_inst`, capture mode only, Q3 moved to G7e); see "G7d design pass" above.
Next action once decided: if D1 = (b), write `mvp_reannot` in a new file (add it to BOTH `_RocqProject.in`
and `_RocqProject`), rerun Probe10/Probe18 on the re-annotated block and record which of the conjuncts of the
table above turn true; then G7d per D2, starting with `mvp_infer_app` and its extension lemma in
`NestedMvpInfer.v`. Then G7e, G7f, G7g (B7 data parameters), G7h (B12) as in the milestone table.
Open widenings left by G7c-3, none needed by a block accepted today: R1 (dependent telescopes), R2 (sorts up
to `eq_sort`), function fields into the block from partially applied keys (`tau_nopib`), and the unproved
glue lemma of the invariance argument (an `mvp_check`ed term does not mention an undeclared inductive).
Working notes: scratchpad `g7c3/design-notes.txt`, `g7d/notes.txt`; probes `g7c3/PC.v`, `g7c3/PS.v`,
`g7d/Probe18.v`, `g7d/Probe19.v`, `g7d/Probe20.v`.

Previous RESUME HERE (G7c-3 DONE, 2026-11-10). Branch `setmodel-m5`, base `origin/fully-annotated-syntax` 74c0c6d30
(0 behind at the time of the commit). G7c-3 is the commit carrying this paragraph, on top of the design commit
fdb5e7654; see "G7c-3 design" and "G7c-3 DONE" above. Nothing is pushed.

Next action: G7d (B4 + B4': richer index telescopes, `tApp` in `mvp_infer`), starting with a design pass in
this file (which typing-block fields does Probe10 show unlocking, which checks change, invariance plan), then
implementation. Then G7e, G7f, G7g (B7 data parameters, user decision above), G7h (B12) as in the milestone
table. Open widenings left by G7c-3, none needed by a block accepted today: R1 (dependent telescopes), R2
(sorts up to `eq_sort`), function fields into the block from partially applied keys (`tau_nopib`), and the
unproved glue lemma of the invariance argument (an `mvp_check`ed term does not mention an undeclared
inductive; would turn (b) above into a theorem).
Working notes of the G7c-3 session: scratchpad `g7c3/design-notes.txt`; probes `g7c3/PC.v`, `g7c3/PS.v`.

Previous RESUME HERE (G7c-2b DONE, G7c-3 STOPPED for a decision, 2026-11-10). Branch `setmodel-m5`, base
`origin/fully-annotated-syntax` 74c0c6d30 (0 behind at the time of the commit). G7c-2b is the commit carrying
this paragraph; see "G7c-2b DONE" and "G7c-3 probe" above.

Decision 8 (made under the stop-rule exemption, only blocks rejected before are affected): lambda keys of
indexed containers are accepted in capture mode when the lead checks hold at the β-lead (`mvp_blead_okb`), i.e.
indices of recursive fields and of the result mention only fields before the first β-field. The closed gate is
unchanged (`mvp_beta_idx_okb_none`).

Full chain on the G7c-2b tree (2026-11-10, run on exactly the sources of the G7c-2b commit before committing):
`make -k -j16` in utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0 (the
whole of setmodel had been rebuilt by `make -k -j16` just before, so the chain itself had nothing left to
compile); 342 setmodel `.v` files, no missing or stale `.vo`. `tools/test-nested-positivity.py`: 52 PASS lines,
then the known failure at its last check only (`expected 15 PCUIC typing constructors, found 18`, not ours);
`tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass. Probe10 and
`Print Assumptions checked_sprop_consistency` identical to G7c-2a (27 IZFU `Z.*` parameters, primitive
Int63/Float/String axioms).

Next action: a DECISION on G7c-3 (options (A)/(B)/(C) in "G7c-3 probe" above; recommendation (B): go to G7d
unless a typing-block field needs a container parameter of arity >= 2). Nothing of G7c-3 is implemented; the
tests `p2box_lam_*`, `pf2box_lam_*` pin today's rejection (by `mvp_fields_okb`, in both modes).
Working notes of the G7c-2 session: scratchpad `g7c2-notes.txt`; probe outputs in scratchpad `g7c2/`, `g7c2b/`.

Previous RESUME HERE (G7c-2a DONE, 2026-11-10). Branch `setmodel-m5`, base `origin/fully-annotated-syntax` 74c0c6d30
(0 behind at the time of the commit). G7c-2a is the commit carrying this paragraph; see "G7c-2a DONE" above.

Decision 7 (made under the stop-rule exemption, only blocks rejected before are affected, cheap to widen): the
field-domain accumulator records an earlier field only when it is fixed (no occurrence of the container) and is
not itself a β-field; every other earlier field enters as the dummy `tRel 0`, which no accepted domain can equal
(`mvp_wf 0`). The closed gate passes `None` and is literally the old check; the capture gate passes `Some []`
and is implied by the old check (`mvp_beta_key_okb_of_none`).

Full chain on the G7c-2a tree (2026-11-10, run on exactly the sources of the G7c-2a commit before committing):
`make -k -j16` in utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0 (the
whole of setmodel had been rebuilt by `make -k -j16` just before, so the chain itself had nothing left to
compile); 342 setmodel `.v` files, no missing or stale `.vo`. `tools/test-nested-positivity.py`: 52 PASS lines,
then the known failure at its last check only (`expected 15 PCUIC typing constructors, found 18`, not ours);
`tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass. Probe10 and
`Print Assumptions checked_sprop_consistency` identical to G7c-1 (27 IZFU `Z.*` parameters, primitive
Int63/Float/String axioms).

Next action: G7c-2b, lambda keys of indexed containers. Finding (see "G7c-2a DONE"): the conjunct
`mvp_cmd_index_freeb cmd || no β-field` of `mvp_beta_key_okb` is used only in `copy_ncc_typed` and
`copy_ncc_indices` (`NestedMvpCtorTyping.v`), because the lead checks of `mvp_copy_lead_okb` are stated for
`mvp_lead` while those proofs cut the fields at `mvp_blead`. Plan: a lead check parameterised by the lead length
in `NestedMvpILead.v`, a third disjunct `isSome fd && mvp_blead_okb k cmd` (capture gate only), the two proofs
split by `orP`. Then G7c-3 (FIRST a verdict probe that multi-binder lambda keys are rejected today by the copy
check in both modes, then the compiler change in `mvp_beta` with its invariance lemma; otherwise stop rule).
Working notes of the G7c-2 session: scratchpad `g7c2-notes.txt`; probe outputs in scratchpad `g7c2/`.

Previous RESUME HERE (G7c-1 DONE, 2026-11-10). Branch `setmodel-m5`, base `origin/fully-annotated-syntax` 74c0c6d30
(0 behind at the time of the commit). G7c-1 is the commit carrying this paragraph; see "G7c-1 DONE" above.

Decision 6 (made under the stop-rule exemption, only blocks rejected before are affected, cheap to widen): the
indexed β-reduct is typed by substitution (R2), but its provenance comes from a decidable syntactic check on the
unreduced field (`mvp_beta_clamb`: the head of the redex is a lifted key argument passing `mvp_clam_arg_mb`),
not from an inversion of the field's typing, which is not available at late fields. `mvp_beta_redb` is
unchanged; the β-field check is `old || alt`, with `alt` constantly false in the closed gate.

Full chain on the G7c-1 tree (2026-11-10, run on exactly the sources of the G7c-1 commit before committing):
`make -k -j16` in utils, common, pcuic, template, export, safechecker, setmodel, pipeline all status 0 (the
subset builds had rebuilt everything; the chain itself compiled only `NestedMvpBodyCheckTests.v`); 342 setmodel
`.v` files, no missing or stale `.vo`. `tools/test-nested-positivity.py`: 52 PASS lines, then the known failure
at its last check only (`expected 15 PCUIC typing constructors, found 18`, not ours);
`tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass. Probe10 and
`Print Assumptions checked_sprop_consistency` identical to G7b-2 (27 IZFU `Z.*` parameters, primitive
Int63/Float/String axioms).

Next action: G7c-2a as in "G7c-2 design" above (designed from the code, nothing built, no probe run). Order:
layer 4 (i) first (`tfield_link` with the membership, both transport lemmas of `ModelNestedTauCopy.v`: this is
the risk), then layer 1, layer 2 (third invariant of `copy_fields_typed`), the rest of layer 4, tests on `pbox`,
probes, full chain. Then G7c-2b (first find out why `mvp_beta_key_okb` asks `mvp_cmd_index_freeb`), then G7c-3
(confirm the determination above by a probe, then the compiler change in `mvp_beta` with its invariance lemma).
Working notes of the G7c-1 session: scratchpad `g7c1-notes.txt`; probe outputs in scratchpad `g7c/`.

Previous RESUME HERE (G7b-2 DONE, 2026-11-10). Branch `setmodel-m5`, base `origin/fully-annotated-syntax` 74c0c6d30.
Commits since the design pass a0b6204f9: 2f74c06e4 (G7a), 33bfacc24 (G7a docs), 688840e13 (G7b design),
afd26b3e0 (G7b-1), ecbffb29d (G7b-1 docs), then the G7b-2 commit carrying this paragraph and its docs commit.

Decisions recorded:

1. Order: (A) G7a (B8) -> G7b (B9) -> G7c (B1 + B10) -> G7d -> G7e -> G7f.
2. B7: DECIDED by the user on 2026-11-10: nonuniform container DATA parameters are allowed (read as an index of
   the copy; nonuniform predicate/type parameters stay forbidden). Scheduled after G7f as G7g (B7 data
   parameters, design pass first), then G7h (B12). Do not work on B7/B12 before G7f is done. (Previously:
   forbidden, decision on the "data parameters only" variant pending.)
3. P0: the faithfully annotated `typing_block` is pending; it is not needed before G7d.
4. G7b-2 capture collection: (c') (old captures first, then every earlier field free in some key argument);
   option (a) dropped. See "G7b-2 design (VALIDATED ...)".
5. Made under the stop-rule exemption (affects only blocks rejected before, cheap to widen): the dependency
   check has a strict and a weak strength; the closed gate keeps the strict one, the capture gate takes the
   weak one, and `genv_checked` discriminates on `mvp_copy_okb && mvp_deps_okb`.

Next action: G7c-1 as in "G7c design" above (the design is committed; nothing of G7c is implemented). First
validate the R2 point of layer 2 (key arguments typed in `Σt` at the β-field of the copy constructor, PCUIC
substitution lemma), then layer 1 (a), layer 2 (a), layer 4, layer 1 (b) + layer 2 (b), tests L0/L1/L2 in
`ctxbox_env`, Probe10, `Print Assumptions`, full chain. Then G7c-2 (B10), then G7c-3 (multi-binder, compiler
change in `mvp_beta`, needs its own invariance lemma).

Full chain on the G7b-2 commit e12b2ef36 (2026-11-10): `make -k -j16` in utils, common, pcuic, template,
export, safechecker, setmodel, pipeline all status 0. Every directory reported "nothing to be done": the subset
builds (`make` on the four roots `NestedEnvConsistency`, `ModelNestedEnvTests`, `NestedMvpCompileTests`,
`NestedMvpBodyCheckTests`) had already rebuilt every dependent file, and only setmodel files changed since the
full chain on afd26b3e0 (checked afterwards: 342 setmodel `.v` files, no missing or stale `.vo`).
`tools/test-nested-positivity.py`: 52 PASS lines, then the known failure at its last check only
(`expected 15 PCUIC typing constructors, found 18`, not ours); `tools/test-universe-state.py` and
`tools/test-nested-universe-sharing.py` pass.

Full chain on the G7a commit 2f74c06e4: `make -k -j16` in `utils`, `common`, `pcuic`, `template`, `export`,
`safechecker`, `setmodel`, `pipeline`, all status 0 (nothing left to rebuild after the subset chain: all 342
setmodel `.vo` files were up to date); `tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py`
pass; `tools/test-nested-positivity.py` passes its 52 checks and fails only at the known last one
(`NestedPositivitySmoke.ml` expects 15 typing constructors, finds 18; not ours). `Print Assumptions
checked_sprop_consistency`: 27 IZFU `Z.*` parameters and the primitive Int63/Float/String axioms only, identical
to the output before G7a.

Full chain on the G7b-1 commit afd26b3e0: `make -k -j16` status 0 in all eight directories (nothing left to
rebuild after the subset chain); `tools/test-universe-state.py` and `tools/test-nested-universe-sharing.py` pass;
`tools/test-nested-positivity.py` passes its 52 checks and fails only at the known last one (15 vs 18 typing
constructors). `Print Assumptions checked_sprop_consistency` identical to the output before G7a.

Build notes: `scratchpad/fastchain2.sh ROOTS` (subset chain, about 3 minutes after a change to
`NestedMvpTarget.v`), `scratchpad/rcchain.sh File ..` (single files; its `OCAMLPATH` is fixed), and
`g7/runprobe.sh FILE OUT` (shows `Eval` output; the gates live in the functor `ModelNestedEnv`, so verdict probes
must be written inside `ModelNestedEnvTests.v` or a functor over `IZFU`).
G7b-2 build helpers (scratchpad): `mk.sh Name..` (make with dependencies on `theories/<Name>.vo` in setmodel,
prints `MK_OK` / `MK_FAIL` and the first error) and `mkk.sh Name..` (same with `make -k`, every error).
Use them instead of `rcchain.sh` as soon as `NestedMvpCompile.v` or `NestedMvpTarget.v` changes (`rcchain.sh`
then fails with "inconsistent assumptions" on stale intermediate files). Verdict probes: a temporary
`Eval vm_compute in (...)` block inside the functor of `ModelNestedEnvTests.v`, read from `mk.log`.

Previous RESUME HERE (G7 design pass done, STOPPED FOR A DECISION, 2026-11-10). Branch `setmodel-m5`, base
`origin/fully-annotated-syntax` 74c0c6d30 (0 behind). No `.v` file changed since the G6b commits.

Full chain on this base (first run since the rebase): `make -k -j16` in `utils`, `common`, `pcuic`, `template`,
`export`, `safechecker`, `setmodel`, `pipeline`, all status 0; `tools/test-universe-state.py` and
`tools/test-nested-universe-sharing.py` pass; `tools/test-nested-positivity.py` passes its 52 checks and fails
only at the last one (`safechecker/tests/NestedPositivitySmoke.ml` expects 15 typing constructors, finds 18:
upstream-stale, not ours, left alone). Probe10 output unchanged up to `cumulSpec0` -> `convSpec0`.
`Print Assumptions checked_sprop_consistency`, rerun on the fully built tree (scratchpad `PA.v`): 27 IZFU `Z.*`
parameters and the primitive Int63/Float/String axioms only, as before.

Why stopped (stop rule (b) and (c)): the milestone expected first, lambda keys with captures under binders (B1),
unlocks no typing field and cannot be exercised on a typing-like shape before G4 phase 2 (B8, B9), which was not
on the blocker list; whichever milestone goes first unlocks no typing field by itself (first fields at G7d); and
`type_Case`, `type_Conv` need the forbidden B7. Decisions wanted:

1. Order. (A) G7a (B8) -> G7b (B9) -> G7c (B1 + B10) -> G7d -> G7e -> G7f, recommended; (B) B1 on index-free
   blocks first; (C) normalisation (B3) first. See "Ordering" above.
2. B7. Keep it forbidden (ceiling 22/24 fields, 16/18 constructors), or allow nonuniform DATA parameters
   (`All2i`'s `n : nat`, read as a copy index: +1 field, `type_Case` complete), or all of it (`convSpec0`, with B12).
   ANSWERED 2026-11-10: data parameters allowed (G7g after G7f), B12 separately (G7h); see "User decision on B7".
3. P0. Who produces a faithfully annotated `typing_block` (today's has `witness_*` annotations on every `tApp`);
   without it nothing from G7d on can be observed on the real block.
   NOW BINDING (2026-11-10): see "G7d design pass", decision D1; G7c-3 was the last stage observable on
   today's block.

Next action if (A): implement G7a layer by layer per "G7a design" above: (1) checks in `NestedMvpTarget.v`
(`mvp_late_fieldb` disjunct, `mvp_res_instb`, third conjunct of `mvp_indexed_okb`, late clause of `mvp_depsb`,
`_of_old` lemmas, `mvp_original_fields_rec_args`); (2) typing in `NestedMvpCtorTyping.v` (`orig_res_inst`, late
branch and `hres` of `mvp_fields_typed`, `mvp_original_ncc_indices`, `mvp_original_ncc_typed`); (3) tests
(`idx_bad_block` flips to accepted; pin the three new rejections); (4) Probe10 rerun, handoff, README. Scratchpad
`g7/Probe16.v` already evaluates the new disjuncts on `idx_bad_block`: both hold.

Build notes: use `scratchpad/fastchain2.sh` (subset chain) and `g7/runprobe.sh FILE OUT` for probes (it sets
`OCAMLPATH=<worktree>/template`; `rcchain.sh` still has the stale `template-rocq` path and must be fixed before
use).

Previous RESUME HERE (G6b DONE, 2026-11-10; gate open for capture-mode blocks).
Open key arguments (a key argument that is an earlier fixed field of the
constructor) are accepted end to end under design S1 (value translation τ):
`ctxbox (P : nat -> Type0) (n : nat) := mk : P n -> ctxbox P n` with
`node (n : nat) (h : ctxbox (fun k => Tree) n)` passes `mvp_env_okb` and is
interpreted by `nested_tau_step`. Commits of the last session, named by
subject since the branch was rebased afterwards (`git log --oneline`):
"setmodel G6b layer (i)" .. "layer (n)" (a79212211, f519878b8, ea6645634,
b675b17cc, d1324b14b, 30b584c9f), the documentation commit 9de803e94 and the
port commit 80eba3060 (see "Base" below).

The gate (`ModelNestedEnv.v`). `mvp_env_okb` accepts an inductive block when
`plain_blockb kn md || mvp_nested_okb rest kn md || mvp_nested_cap_okb rest
kn md`:
- closed mode `mvp_nested_okb`: unchanged (copy restriction `mvp_copy_okb`);
- capture mode `mvp_nested_cap_okb := mvp_nested_cap_checksb &&
  mvp_nested_transfer_okb && closedu_mindb md && closedu_mindb mt &&
  no_projsb md && tau_block_okb tg mt`, where `mvp_nested_cap_checksb` is
  `mvp_nested_block_checksb` with `mvp_copy_okb` replaced by `mvp_copy_capb`.
  `mvp_nested_okb_of_cap : mvp_nested_cap_okb -> mvp_copy_okb ->
  mvp_nested_okb` (capture mode only adds blocks whose closed copy check
  fails); `mvp_env_ok` (the `Prop` reading, `mvp_env_okbP`) has the third
  disjunct.
The interpretation is `genv_checked decls` (replaces `genv_nested` in
`nested_env_model` and in `NestedEnvConsistency.checked_model`;
`ModelNestedGenv.v` is untouched): plain blocks by `block_step`, nested
blocks with `mvp_copy_okb` by `nested_step`, the others by `nested_tau_step
g kn tg mt (mvp_caps_fn rest kn tg md) #|bodies|`. `mvp_caps_fn Σ kn tg md j`
is `0` on the originals and `#|mvp_key_caps k|` on the copies of the key `k`
(`mvp_caps_in`, `mvp_caps_in_base`, `mvp_caps_fn_original`).
The final theorems of `NestedEnvConsistency.v` keep their statements (premise
`mvp_env_okb`, now weaker, so they are stronger).

Restrictions of capture mode (all decidable, all recorded in S1.5/"G6b
progress" above; none applies to a block accepted in closed mode, so nothing
accepted before is rejected):
- `mvp_copy_capb` (`NestedMvpTarget.v`): `mvp_args_capb` (a key argument is a
  direct occurrence, closed, an (A) lambda, or a captured earlier fixed
  field), `mvp_caps_closedb` (captured field types are closed),
  `mvp_cap_sorts_okb` (capture sort propositional, `Set` or the container
  body sort), `mvp_beta_key_okb` at the capture count;
- `tau_block_okb tg mt` (`ModelNestedTauCorr.v`): `tau_nopib` (no function
  field into the block anywhere in the compiled target: v1 restriction of
  `tau_total`) and `tau_fields_okb` (the τ dependency discipline: no field
  type or constructor index of the compiled target mentions an earlier
  recursive field, and none mentions the target name outside the canonical
  recursive head).
NOT restrictions (derived from typing, no gate conjunct): `inoc` (index
types of the source do not mention the block:
`ModelTypedOccurrences.mvp_indices_nooc_typed`, through
`no_ind_occ_it_mkProd` on the typed arity), target freeness of the container
fields and indices (`tau_container_free_typed`, from `rm_closed` and the
freshness of the target name), `mvp_caps_okb` (already the first conjunct of
`mvp_copies_validb`), `caps_copies`/`caps0` (by the definition of
`mvp_caps_fn`), the copy certificate (below).

Proof layers of the last session.
- (i)-(l) `ModelNestedTauNewInd.v` (module `TauNewInd`): every field of
  `new_ind_model` over `nested_tau_step`: membership fields (i),
  branch/small/cidx (j), the induction principle `ni_rec` (k; needs the new
  conjunct `sfield_rec` of `sfield_corr := sfield_sem ∧ sfield_rec` in
  `ModelNestedTauCopy.v`, proved in `tau_sfields_corr` of
  `ModelNestedTauSource.v` with `tau_img_small_at`,
  `decompose_prods_wfm_head`, `tau_rec_arg_facts`), the remaining fields,
  `tau_new_ind_model` and
  `tau_env_model_cons : ... -> realized_env_model Σc (nested_tau_step g0 kn
  TG mt caps #|bodies|)` (l). Its hypotheses: the target step (`wf`,
  realized model of `block_step g0 TG mt`, `iblock_shape mt xpredT`), source
  monomorphic, `mvp_copy_capb`, key instance consistency, `tau_block_okb`,
  `certs` (every key's copies satisfy `tau_icopies_certb`), `caps_copies`,
  `caps0`, the gate checks, `inoc`, `mvp_closedb`.
- (m) `ModelNestedTauCert.v` (module `TauCert`): step 4, choice (i) (no
  translation validation at the gate):
  `tau_compile_icopies_certb : In k keys -> mvp_container Σ k = Some cmd ->
  mvp_icontainer_ok target k cmd -> tau_container_freeb target cmd ->
  mvp_beta_key_okb .. -> tau_nopib target mt xpredT -> tau_icopies_certb ..
  = true` (the output of `mvp_compile` satisfies the copy certificate), with
  `tau_copy_ifield_certb`/`tau_copy_ifields_certb`/`tau_compile_ictor_certb`
  and the syntactic `tau_cfields_freeb`/`tau_container_freeb`.
- (n) `ModelNestedEnv.v`: `nested_target_step_cap` (the target step from
  `mvp_copy_capb`, with the indexed shape), `tau_cfields_free_of`,
  `tau_container_free_typed`, `nested_tau_cons_checked` (every hypothesis of
  `tau_env_model_cons` from `mvp_nested_cap_okb` and the typing of the
  block), the two-mode `nested_env_model`.

Tests (`ModelNestedEnvTests.v`): `ctxtree_nested_cap_ok`, `ctxtree_env_ok`
(accepted), `ctxtree_tau_block_ok`, `ctxtree_caps_fn` (`[0; 1; 0]`),
`ctxtree_closed_rejected`/`ctxtree_copy_closed_rejected` (the closed mode
still refuses it); `*_cap` twins pin every rejection in capture mode as well:
Rose, uopen, ptree, dep_bad, idx_bad, nuvec, pbox (lambda key argument, no
captured field; NOT flipped), eqbox, vbad. Every other verdict is
unchanged.

Verification at layer (n), before the rebase: `scratchpad/fastchain.sh` green with roots
`theories/NestedEnvConsistency.vo theories/ModelNestedEnvTests.vo
theories/NestedMvpCompileTests.vo theories/ModelNestedTau.vo
theories/NestedMvpBodyCheckTests.vo theories/ModelNestedTauCopy.vo
theories/ModelNestedTauGenv.vo theories/ModelNestedTauCorr.vo
theories/ModelNestedTauSource.vo theories/ModelNestedTauNewInd.vo
theories/ModelNestedTauCert.vo`; `Print Assumptions` of
`checked_sprop_consistency`, `checked_prop_consistency`,
`checked_empty_inductive`: only the IZFU `Z.*` parameters and the primitive
Int63/Float/String axioms (same list as before G6b).
Full chain, run once at layer (n) ON THE OLD BASE c01895cfe (2026-11-10): `make -k -j16` exits 0 in
utils, common, template-rocq, pcuic, export, template-pcuic, safechecker,
setmodel and pipeline; `tools/test-universe-state.py` and
`tools/test-nested-universe-sharing.py` pass;
`tools/test-nested-positivity.py` exits 1 at its last check: every fixture and
the 18 typing constructors print PASS, then
`safechecker/tests/NestedPositivitySmoke.ml:11` fails with "expected 15 PCUIC
typing constructors, found 18". This is a stale constant of the base
(`typing` has 18 constructors, `type_Up`/`type_Raise`/`type_Lower` included;
this branch changes nothing outside `setmodel/`, and the line is the same on
origin/fully-annotated-syntax 74c0c6d30). Not touched here.

Base: origin/fully-annotated-syntax moved during the session to 74c0c6d30
("Consolidate Template and remove PCUIC conversion modes": `template-rocq`
=> `template`, `template-pcuic` => `template/translation`, `cumulSpec0` =>
mode-free `convSpec0`, `cumul_*` => `conv_*`). The branch was rebased on it
after the documentation commit (0 behind). One textual conflict (a comment in
`NestedMvpTarget.v`) and one port: `PCUICAlphaCase.alpha_cumulSpec0_closed`
=> `alpha_convSpec0_closed` in `NestedMvpCtorTyping.v` (commit 80eba3060;
the rebased commits before it do not build that file on the new base).
After the rebase: `./configure.sh local`, from-scratch subset chain green
(`scratchpad/fastchain2.sh`, same roots as above; it builds utils, common,
pcuic, template, export fully, then the safechecker and setmodel closures of
the roots), and `Print Assumptions` of the three final theorems gives the
same assumption names as before. NOT rerun on the new base: the full chain
(full safechecker and setmodel, pipeline, the three `tools/test-*.py`) and
Probe10. The untracked directories `template-rocq/` and `template-pcuic/`
are build leftovers of the old layout and can be deleted.

Possible follow-ups (none started): lift `tau_nopib` (function fields into a
capturing block: choice of `τ (a d)` plus rank preservation, see `tau_total`
above); captured field types depending on parameters or on earlier captures
(`mvp_caps_closedb` asks them closed); the native `typing` block
(Probe10, rerun after the full chain: output unchanged) is still refused by
`mvp_source_shapeb`, `mvp_fields_okb` and `mvp_deps_okb`; `mvp_copy_okb` and
`mvp_copy_capb` both hold on it, so the copy check is not what blocks it.

Previous RESUME HERE (G6b in progress: (a)+(b)+(c) done (gaps G-A/G-B below closed), (d) τ core + generic copy/source readings done, 2026-11-09
fourth session; last commit "setmodel G6b: capture checks accept
ctxbox/node"). Base origin/fully-annotated-syntax unchanged (0 behind, fetched
in the fourth session). Rebuild with
`scratchpad/fastchain.sh` (subset chain; extra roots replace the defaults:
list `theories/NestedEnvConsistency.vo theories/ModelNestedEnvTests.vo
theories/NestedMvpCompileTests.vo theories/ModelNestedTau.vo
theories/NestedMvpBodyCheckTests.vo theories/ModelNestedTauCopy.vo`); the
full chain (make in every directory, tools/test-*.py) has NOT been run on
this base and is required once before the final G6b commit. The gate is
still closed (`mvp_copy_okb`/`mvp_arg_okb` reject `tRel`), so every verdict
is unchanged.

New in the fourth session (`ModelNestedTauCopy.v`, registered after
`ModelNestedTau.v`, imported by nothing yet):
- Section TCopy: `tfield_corr`/`tfields_corr`/`tctor_corr`/`tblocks_corr`
  (semantic correspondence container constructor <-> copy constructor with
  `m` leading capture fields: `capfix`, `capfit`, `capidx`, fields) and
  `tau_copy_fwd`, `tau_copy_bwd`, `tau_copy_realization : tblocks_corr ->
  nth_error copies b = Some j -> tau_img j (cs ++ Is) ≡ iblock_original g kc
  b uc v Ks Is` (`cs` capture values, `Ks` container parameter values).
- Section TSource: `sfield_corr`/`sfields_corr`/`sctors_corr` (source
  constructor read in the source genv `gs` <-> compiled original
  constructor), `sfields_fwd`/`sfields_bwd`, `tau_source_realization :
  sctors_corr b.ctors bt.ctors -> tau_img i Is ≡ ind_sem gs md b us v (As ++
  Is)` (the τ version of `ind_sem_at`, i.e. `ni_ind`).
  Both are generic: nothing connects them to `mvp_compile` yet.

TWO GAPS in layers (b)/(c), FOUND AND CLOSED in the fourth session (probe
`ctxbox`/`node`: before, `mvp_copy_capb = false` on every capturing block,
so the layer (c) theorems were vacuous for captures; now `mvp_copy_capb =
true`, all eight conjuncts of `mvp_container_capb` true, `mvp_copy_okb =
false` since the gate is closed). Both changes only widen `mvp_copy_capb`
and `nested_mvp_itargetb`; `mvp_copy_okb`, `nested_mvp_targetb` and the gate
are untouched, every verdict test still compiles unchanged.
- G-A (closed) `nested_mvp_orig_bodyb` (NestedSupportedTarget.v) no longer
  demands `is_nil view.(nbv_captures)`: nothing downstream used it
  (`nested_mvp_ibody_weak` / `nested_mvp_body_weak` now state `True` in that
  slot, every user discarded it). The capture fields of a copy are ordinary
  leading fields of its compiled constructors, checked by `is_assumption` /
  `rec_args_ok` like the others. `nested_mvp_bodyb` (the non-indexed
  `nested_mvp_targetb`) keeps its `is_nil` conjuncts. No verdict moves:
  `mvp_copy_okb` forces capture-free keys (`mvp_copy_okb_key_caps_nil`).
- G-B (closed) `mvp_beta_fieldb m cd k q dc`, `mvp_beta_fieldsb m cd`,
  `mvp_beta_key_okb m cd` take the capture types `cd` (innermost first,
  `mvp_cap_doms caps := rev (map nb_type caps)`) and check `mvp_beta_okb
  (mvp_wf 0) (fun _ _ => false) (mvp_beta_doms cd q) X` with `mvp_beta_doms
  cd q := match cd with [] => [] | _ => repeat (tRel 0) q ++ cd end`: the
  argument of a β-redex may be a capture variable whose (closed) capture
  type is the lambda domain. The `q` earlier container fields get the dummy
  `tRel 0` (never `mvp_wf 0`), so `pbox` (redex argument bound by an earlier
  CONTAINER field) stays refused. At `cd = []` the check is definitionally
  the old one (capture-free callers pass `0 []`). Semantically
  `GR.interp_mvp_beta`'s domain hypothesis holds at the capture positions by
  `capfit`. `mvp_beta_redb (m + q)` (typing) is unaffected.
- Regression tests in `ModelNestedEnvTests.v`: `ctxbox_container_env_ok`,
  `ctxtree_key_caps` (one key, one capture), `ctxtree_copy_capb` (= true),
  `ctxtree_copy_rejected` and `ctxtree_rejected` (= false; these two must
  flip when the gate opens).

Design fixed for the rest of (d) (not yet implemented; notes also in
`scratchpad/g6d/PLAN2.txt`):
- `nested_tau_step`: `g_ind (kn,j) u v args := if j <? nb then tau_img gt tg
  mt xpredT caps u v (firstn np args) j (skipn np args) else ∅`;
  `g_ctor`/`g_branch` as `nested_step` (`ctor_val` does not depend on the
  block). `caps j` = 0 on originals, `#|mvp_key_caps k|` on the copies of
  `k`. `tau_img` is empty off `pars_fit` (its domain is `g_ind gt`), which
  gives `ni_sub`.
- τ-image genv `g'` := `gt` with `g_ind (tg,j)` replaced by `tau_img j`.
  `gs` is the `kn -> tg` renaming of `g'` (`GR.interp_rename_on` with a
  `genv_rename_on` as `GR.nested_step_rename_on`), so `interp gs t ≡ interp
  g' (rename t)`; `g'` agrees with `gt` on `tg`-free terms
  (`interp_genv_box`). `genv_ok g'` is NOT needed: instantiate universes
  (`interp_subst_instance`) on the `tg`-free container field before the key
  substitution.
- Decidable check on the compiled block, capturing blocks only,
  `tau_block_okb tg mt` (this is the recorded `mvp_tau_depfreeb` extended
  with block-freeness; it rejects nothing accepted today and nothing that
  passes positivity): per constructor, walking the fields with the mask
  `R` of `ik_rec` positions: `ik_pi` refused (`tau_nopib`); an `ik_fixed`
  field type, every `ik_rec` index term and every result index is `wfm
  (fun c => negb (c == tg))`-free of `tg` and `noccur_between i 1` for
  every `i` in `R`.
- Copy side (gives `tblocks_corr`): for a container-fixed field `tc` at
  depth `q` with target field `tt`, and `Et* := Ec` below `q`, `Et` above:
  `interp gt Ec tc ≡ interp g' Ec tc ≡ interp g' Et* (spec q tc) ≡(β,
  G-B doms) interp g' Et* tt ≡(R-free) interp g' Et tt`, then by the class
  of `tt`: fixed -> `tg`-free -> `interp gt Et tt`; rec `j it` -> unfold
  `g'`. Parameter hypothesis: `penv cmd Ks i ≡ interp g' wt (tenv caps (penv
  mt Bs) cs) (nth i (rev k.2))`. rec/rec fields: `it = mvp_cap_args m q ++
  map (spec q) ic`. `capfix`: capture fields are `ik_fixed`; `capfit`: `cs`
  satisfies the capture telescope; `capidx`: the first `m` result indices
  are `mvp_cap_args m #|args|`.
- Original side (gives `sctors_corr`): a genuine occurrence field uses
  `tau_copy_realization` with `cs` := values of the captured fields (fixed
  positions, so equal on both sides), `Ks := map (interp gs Es) (firstn npc
  args)`; `Ks_i ≡ interp g' capenv (rename (mvp_abstract cs q a_i))` by
  `interp_subst`/`interp_lift` (a non-captured field variable must not occur
  in a key argument); needs τ versions of `GR.mvp_copy_pars_fit` (a captured
  argument fits the container parameter because its capture type is the
  parameter type) and of `ST.container_field_transfer`. Every other field:
  `interp gs Es ts ≡ interp g' Es (rename ts) ≡(R-free) interp g' Et tt`.
- `ModelNestedTauNewInd.v`: `ni_ind` = `tau_source_realization`; `ni_rec` by
  `nested_lfp_ind` on `tau_rel` itself (predicate `p.1 < nb -> P p.1 (Bs ++
  p.2.1) p.2.2.2`; only direct recursive fields need an hypothesis, exactly
  as in `ni_rec_new`; `Δd = []` by `tau_nopib`), not by `rm_rec` of the
  target; `ni_small` by rank preservation (`tau_rel x y -> x ∈ 𝕍 n -> y ∈ 𝕍
  n`, lfp induction, then replacement); the remaining fields follow
  `ModelNestedNewInd.v` with the field-wise τ correspondence instead of
  equality. `tau_capdet`/`tau_injective` are not needed by this plan.

CHOICE (default (i), which needs no decision; (ii) only on the user's
decision since it may narrow the fragment): how the compiler output is known
to satisfy the copy correspondence.
(i) Prove it from the compiler definitions, as `ModelNestedMvpCorr.v` does
    for capture-free keys (`mvp_compile_icopy_certb`), with the shift `m`;
    no new restriction. Cost: a second syntactic pass of the size of
    `ModelNestedMvpCorr.v` + the `GR` ICorrespondence section.
(ii) Translation validation: state the correspondence as a boolean
    certificate on `(cmd, mt, key)` checked by the gate for capturing blocks
    only, prove only its soundness. Decidable, rejects nothing accepted
    today, but its completeness on the planned capture fragment would be
    unproved (a possible silent narrowing).
Recommendation: build the semantic layers against the boolean certificate
(soundness is needed either way), then do (i) as the last step so that the
gate carries no unproved-complete check; fall back to (ii) only on the
user's decision.

Next, in order:
1. (done) G-A and G-B closed, `mvp_copy_capb = true` on `ctxbox`/`node`.
2. (partly done, see "Session state" below) `tau_block_okb`, the τ-image
   genv, the copy certificate and its soundness (`tblocks_corr`), the
   original side (`sctors_corr`).
3. `ModelNestedTauNewInd.v` (two modes selected by `mvp_copy_okb` itself:
   true -> the unchanged `nested_step` path; false with `mvp_copy_capb` and
   the τ checks -> `nested_tau_step`).
4. Compiler output satisfies the certificate (OPEN CHOICE), open the gate,
   tests `ctxbox`/`node`, Probe10, README, Print Assumptions, full chain.

Session state (commits d49c9e0e9, 75063a562, 4c2155eff, fbe988987,
d8449002c; gate still closed, no verdict changed, all files below compile,
nothing else depends on them yet):
- `ModelNestedTau.v`: `tau_img` is now defined by separation
  (`{ y ϵ 𝕍 (lvl (siv u v) sort) ∣ ∃ x ∈ g_ind .., tau_rel .. (b,(Is,(x,y))) }`)
  so that it is a total function of the instance (needed for `genv_ok`);
  the τ definitions no longer take checker flags; `tau_rank` (τ preserves
  rank: `rel p -> p.2.2.1 ∈ 𝕍 n -> p.2.2.2 ∈ 𝕍 n`).
- `ModelNestedTauCopy.v`: the fixed case of `sfield_link` now also carries
  `a ∈ interp g wt Et tt` (captured values are typed).
- `ModelNestedTauGenv.v` (new): `tau_img_agree`, `tau_ind`,
  `tau_target_genv g tg mt caps` (the target block read by τ-images, `g'`),
  `nested_tau_step g kn tg mt caps nb` (the source genv of τ mode),
  `tau_target_genv_ok`, `nested_tau_step_ok`, `nested_tau_step_rename_on`,
  `tau_target_genv_agree`.
- `ModelNestedTauCorr.v` (new): the decidable check `tau_block_okb tg mt`
  (`tau_nopib`; per constructor, with the mask `R` of recursive fields,
  fixed field types / recursive indices / result indices are `tau_free`
  (= `wfm (fun c => negb (c == tg))`) and avoid `R`); `tau_field_interp`
  (reading of a compiled field type under `g'`); Section CopyCert: the
  boolean copy certificate with `m` captures (`tau_ifield_certb`,
  `tau_ifields_certb`, `tau_ictor_certb`, `tau_icopies_certb`; rec/rec:
  `it = mvp_cap_args m q ++ map (spec q) ic`; fixed: `tt` is `spec q tc` or
  its `mvp_beta` reduct under `mvp_beta_doms (rev capTs) q`) and its
  soundness `tau_icopies_corr : tau_block_okb tg mt -> tau_icopies_certb ->
  tblocks_corr ..` under `capTs_free`, `cs_fit`, `Ks_key`.
- `ModelNestedTauSource.v` (new): `tau_img_small` (the τ-image family is in
  `𝕍 (lvl sort)`: union of a replacement of singletons, by `tau_total`,
  `tau_functional`, `tau_rank`); Section KeyFit: `tau_arg_g` (the four key
  argument forms at capture depth `m`: direct, closed, lambda, captured
  variable) and `tau_key_pars_fit : Forall2 (tau_arg_g ui) args (rev
  cmd.params) -> pars_fit gt cmd (siv ui v) (map (interp g' wt Ecap) args)`,
  `Ecap := tau_cap_env .. m Bs cs`.
- Design notes of the session (reference facts, lemma signatures, the plan
  for the remaining steps) are in the scratchpad file
  `scratchpad/g6g/PLAN3.txt`; copy them here if the scratchpad is lost.
Remaining for step 2 (original side), in a concrete section over
`mt := mvp_compile rest kn tg md`, `gs := nested_tau_step g0 kn tg mt caps
#|bodies|`: (a) `Forall2 (tau_arg_g ..)` from `mvp_args_capb` (`tg`-freeness
of closed arguments and lambda domains by typing in `rest`:
`mvp_check_sound` + `realized_sound_in` + freshness of `tg`); (b) per field,
`interp gs w Es ts ≡ interp g' w Es tt` (non-occurrence:
`GR.interp_rename_on` + `nested_tau_step_rename_on`; occurrence:
`tau_copy_realization` + `tau_icopies_corr` with `Ks := map (interp g' wt
Ecap) key`, `cs` := the captured field values, the source key arguments
related to the abstracted key by `mvp_abstract_rel`/`interp_subst`/
`interp_lift`), then `tau_field_interp`; `mvp_depsb`'s mask `nf` is the mask
`R`; (c) induction over the fields to `sctors_corr`; (d)
`tau_source_realization`. `tau_block_okb` is intended as a gate check for
capturing blocks only; `tau_icopies_certb` must be proved for compiler
output (choice (i)).
Test target: `ctxbox (P : nat -> Type0) (n : nat) := mk : P n -> ctxbox P
n`, `node (n : nat) (h : ctxbox (fun k => Tree) n)` (probe source:
`scratchpad/g6e/Cx.v`).

Session state 2 (commits 19060ae06, 6b5f133d3, 883dab6ed; step 2 DONE; gate
still closed, no verdict changed): `ModelNestedTauSource.v` Section
TContainer (over `mt := mvp_compile rest kn tg md`, `gt := block_step g0 tg
mt`, `g' := tau_target_genv g0 tg mt caps`, `gs := nested_tau_step g0 kn tg
mt caps #|bodies|`, hypotheses `mvp_copy_capb`, `tau_block_okb tg mt`, source
monomorphic) now proves:
- `tau_args_of_capb` (the gate's `mvp_args_capb` gives the four semantic key
  argument forms), `interp_abstract`, `mvp_abstract_rename`;
- `tau_container_field_transfer`: a capturing occurrence field read in `gs`
  is the τ-image of its value-indexed copy read in `g'`;
- Section TCtor/TBody: `tau_field_corr`, `tau_sfields_corr` (fields
  induction with the capture invariant: a captured field is fixed, closed
  and its value is typed by the renamed type), `tau_sctors_corr`,
  `tau_ptel_target`, `tau_penv_transfer` and
  `tau_ind_sem_transfer : caps i = 0 -> tau_img gt tg mt xpredT caps [] v Bs
  i Is ≡ ind_sem gs md b [] v (Bs ++ Is)`.
  These are stated under two SEMANTIC hypotheses still to be discharged:
  `certs` (every key's copies satisfy `tau_icopies_certb`; step 4, choice
  (i)) and `caps_copies` (`caps j = #|mvp_key_caps k|` on the copies of `k`;
  by the definition of `caps` chosen in step 3), plus the gate checks
  `mvp_deps_okb`, `mvp_fields_okb`, `mvp_bounded_okb`, `mvp_caps_okb`,
  `mvp_indices_okb`.
Remaining: step 3 (`ModelNestedTauNewInd.v`: every `ni_*` over
`nested_tau_step`; reuse `sfields_fwd`/`sfields_bwd` of
`ModelNestedTauCopy.v` to move telescopes between `gs` and `gt`; `ni_rec` by
`nested_lfp_ind` on `tau_rel`), step 4 (certificate for compiler output,
two-mode gate, tests, Probe10, README, Print Assumptions, full chain).

Previous RESUME HERE (G6 (A) done, 2026-11-09). Lambda key arguments with Π-bound
β-fields are accepted end to end (`pfbox (fun _ => Tree)`). Deferred G6 (A)
extensions: closed redex arguments (`P 0`, needs an `xok` oracle in
`mvp_beta_okb` and the gate), multi-binder lambdas, lambda keys with indexed
containers, and redex arguments bound by earlier fields (`pbox`). Next: G6b/G6c
(typing-block route: open key arguments, δ-unfolding of `lift_typing`) or
the deferred B2 rework; ask the user.

Previous RESUME HERE (G6 (A) layer 1 done, 2026-11-09; B2 skipped by the user's choice B2b).
B2 is skipped (B2b). Deferred: `eqbox Tree`-style keys cannot be compiled
because the copy arity would mention the block, and closed-key index
substitution needs the per-key index rework described under B2 findings.
State: branch rebased onto origin/fully-annotated-syntax 9b2008b03 ("Group
checker implementations and proofs by algorithm"). Full chain rebuilt green
(utils, common, template-rocq, pcuic, export, template-pcuic, safechecker
incl. untyped, setmodel, pipeline); no repair of NestedMvp*/ModelNested*
was needed (logical module names unchanged; only file locations moved).
`Print Assumptions checked_sprop_consistency`: IZFU parameters and
primitive axioms only.

(A) layer 1 (committed; all verdicts unchanged, accepted set unchanged):
- item 1 done: `lam_occ_arg`, `mvp_key_arg` (NestedMvpIContainer.v);
  `mvp_iocc`, `mvp_iocc_spec`, `mvp_iocc_split(_at)` use `mvp_key_arg`.
  Consequence: the pbox lambda key now passes `mvp_fields_okb` and is
  refused by `mvp_copy_okb` (test renamed `pbox_fields_ok` /
  `pbox_copy_rejected`; `pbox_lam_rejected` unchanged).
- NestedMvpCompile.v: `mvp_wf` (functor-free sufficient condition for
  `wfm _ k`), `mvp_beta target t` (β-reduct of a spine `Π ȳ. (fun _:A =>
  tInd (target,j) ..) x`), `mvp_beta_or`, `mvp_beta_okb aok xok doms t`
  (decidable side condition: both sorts relevant, lambda domain = app
  domain, `aok A`, x Π-bound with domain A or `xok x A`).
- ModelGenericBlockRealization.v: `mvp_wf_wfm`, Section Beta:
  `beta_arg_mem`, `interp_mvp_beta` (semantic β: interp t ≡ interp t'
  given `mvp_beta = Some t'` and `mvp_beta_okb`).
- cert (item 7, part): `nested_ifield_certb` ik_fixed case also accepts
  `Some tt == mvp_beta kt spec` when `mvp_beta_okb (mvp_wf 0)
  (fun _ _ => false) [] spec`; `nested_ifield_corr_of_cert` proves it via
  `interp_mvp_beta`. Restriction: only Π-bound redex arguments (`forall n,
  P n`); the closed-argument variant (`P 0`) needs an `xok` oracle
  parameter in Section ICertificate (closed `mvp_check` in Σ, sound via
  `mvp_closed_arg_mem`-style reasoning), which touches ~20 call sites;
  deferred.
Next, in order: item 4 (compiler: mk_fixed case uses `mvp_beta_or target`;
this breaks `copy_fields_typed` (ef) and `mvp_copy_ifield_certb`
(ModelNestedMvpCorr.v) which then need: per-key gate facts "β-field =>
mvp_beta_okb and the β-reduct satisfies `mvp_spine_below target o`
(j < o)", and "no β-field before g"), item 2 (`mvp_lam_arg_okb`), item 3
gate (per key: β-fields count as `seen` for the late check), items 5-7, 8.
For item 5, a β-field at |Ξ1| >= g can be typed as: source field by
`copy_late_typed`, then the reduct directly by type_Prod over the
(closed, late-checked) domains + `mvp_type_ind` (no SR lemma in pcuic).
(A) implementation plan, from reading the code:
1. Occurrences: `mvp_iocc` (NestedMvpIContainer.v) needs `nested_arg kn a ||
   lam_occ_arg kn a` on key arguments, with `lam_occ_arg` = `tLambda _ _ _ A _ t`
   where A is block-free and closed and `direct_occ kn t`. Downstream users of
   the nested_arg conjunct ignore it (mvp_iocc_split users all use `_`).
2. Gate `mvp_lam_arg_okb ui a p` (third disjunct of `mvp_arg_okb`). It requires:
   - `p.type@ui = tProd na sA sS A (tSort b)` with A closed, universe-free
     and `mvp_check D [] A (tSort sA)`;
   - `a = tLambda na sA sS A (tSort b) (tInd target j inst (mvp_params_at npars 1))`;
   - body j has no indices and `ind_sort = b`, and `sS = Sort.super b`.
   Restrict to one binder and a constant body; document multi-binder and
   indexed bodies as deferred. Also require that every container body is
   index-free when a lambda key is present.
3. Container fields that mention a lambda-key parameter P must have the shape
   `Π ȳ:B̄. tApp na sA sS A (tSort b) (tRel P) x`, where:
   - each B is closed, universe-free and mvp_check'ed in [];
   - x is either closed and checked against A, or a Π-bound tRel whose binder
     domain is syntactically A;
   - the sort annotations are consistent (the innermost codomain sort is b,
     and decl_sort is the product chain).
   x may NOT be an earlier field (that is the case of the existing test `pbox`
   with `pb (n : nat) (p : P n)`, which stays rejected). Reason: `ifields_corr`
   quantifies over arbitrary field values and `app_lam` needs a ∈ dom, while
   `setPi_ext`/`propPi_ext` only need equality on the domain.
4. Compiler: `mvp_copy_field`, mk_fixed case. For such fields, output
   `mvp_view_of_term` of `Π ȳ:B̄. tInd target j inst pars@(q+|ȳ|)` (the
   β-reduct). Do NOT β-reduce other fields: closed B1 lambda keys must keep
   compiling as before.
5. Typing (the main cost): `copy_fields_typed` keeps the lead context
   *equal* to the substituted source (hinv1). A β-field in the lead breaks
   this. Plan: generalize the lead length g (currently `mvp_lead C A`) to a
   parameter g <= mvp_lead C A that stops at lambda-fields. Type the
   β-fields directly with type_Prod over the closed domains plus
   `mvp_type_ind`, then weaken. The index-free requirement discharges hrec
   (`mvp_lead_instb` on an empty telescope) and hres at g.
   `copy_ncc_indices` must follow. There is no inversion or subject-reduction
   lemma in pcuic; `conv_boundary_beta` (PCUICConversionBoundary.v) types
   a reduct when the pieces are typed.
6. Key typing: in the `copy_arg_src` lambda case, use type_Lambda with the
   checked domain and `mvp_type_ind_src` in the context `md.params ,, A`.
7. Semantics:
   - pars-fit: `lam (interp A) (fun _ => Tree) ∈ setPi ..` pointwise from
     `mvp_target_arg_small` (extend `mvp_target_arg_g` and
     `mvp_copy_pars_fit` in ModelGenericBlockRealization.v);
   - cert: `nested_ifield_certb`, ik_fixed case, must also accept
     `tt = β-reduct(nested_spec_term q tc)`, using `app_lam` plus domain
     safety (`interp_subst`, `setPi_ext`/`propPi_ext`);
   - `container_field_transfer` (ModelNestedSourceTransfer.v) must follow.
8. Tests: add a container
   `pfbox (P : nat -> Type0) := mk : (forall n, P n) -> pfbox P` with
   `node (b : pfbox (fun _ => Tree))` accepted, plus a `P 0` variant. Keep
   `pbox_*` (earlier-field argument) and `eqbox_*` rejected and all other
   verdicts unchanged. Then rerun scratchpad/g3/probe/Probe10.v.
Revised estimate: 3-5 units (item 5 dominates).

RESUME HERE (G6 B1 done, B2 stopped for a decision, 2026-11-09). Closed, block-free key
arguments are accepted end to end (see "#### G6 progress" above; test `pair nat Tree`).
B2 (parameter-mentioning index types) needs a decision among (B2a)/(B2b)/(B2c) listed there:
`eqbox Tree`-style index types (key argument referencing the block) cannot be compiled
at all, and closed-argument index substitution requires reworking G5's copy-index proofs.
(A) not started. The previous RESUME HERE (G6 probe) follows for reference.

RESUME HERE (G6 stopped for a decision, 2026-11-09). The G6 probe table and design are in
"### G6: field-by-field probe and design" just above. No code changed. Waiting for the user's choice
between options (A), (B) and (C) (recommended: (B) closed key arguments + parameter-mentioning index types,
then (A) pure-lambda key arguments). The previous RESUME HERE (G5) follows for reference.

RESUME HERE (G5 stage 2 done, 2026-11-09). Uniform-parameter indexed containers are accepted end to end
(see the "G5 stage 2, step 2/3" notes under the milestone table). Next candidates: nonuniform container
parameters (G5 decision (a)), containers whose index types mention their parameters, or G6 (higher-order key
arguments), which the G13 probe points to for All / All_local_env / ctx_inst. The text below is the original
stage 2 plan, kept for reference; all its items are done.

(Original) RESUME HERE (G5 phase 6, stage 2: the gate switch). The copy side is done
for indexed containers. The gate still admits only `nested_occ` /
`nested_container`, so nothing indexed is accepted yet, and the tests and
probe are unchanged. Remaining, in order:
1. Switch the key invariant. Change `mvp_key_ok` (NestedMvpTarget ~290) to
   `mvp_icontainer cmd /\ cmd.npars = #|k.2|` (from `mvp_iocc_spec`), and
   `nested_occ` to `mvp_iocc` in NestedMvpCompile `mvp_genuine` (149) and
   `mvp_occurrence` (176), and in the lemmas `mvp_ind_npars_occ`,
   `mvp_occ_indices_occ`, `mvp_firstn_occ`, `mvp_occurrence_some/_ok/_inv`,
   `mvp_keys_ok`, and NestedMvpTarget ~580-1100. Delete
   `mvp_compile_targetb`, `mvp_keys_index_free`,
   `nested_container_body_indices` and `nested_container_index_free`, or
   restrict them to their users. Copy side, replace `copy_container` /
   `copy_body_shape`:
   - `hassum` in `mvp_copy_hyps` and the copy body check (`hnd`, `hnp`)
     come from `mvp_icontainer`;
   - `copy_args_all` (~1032) needs only the params assumption;
   - `copy_classify_*` / `copy_late_typed`: check whether they use
     nondependence (they should not).
2. Original fields whose container has indices: this is a NEW obligation
   (NestedMvpCtorTyping `mvp_fields_typed` ~800, now using
   `mvp_keys_index_free` + `mvp_type_ind`). An occurrence at depth q >= g
   (g = `mvp_first_occ`) compiles to `tInd target j uabs (params_at ++
   mvp_occ_indices t)`, in a context Ξc that is the renamed source only up
   to g. Plan, mirroring the copies:
   - add a decidable check `mvp_orig_lead_okb`: for each original field
     occurrence `tInd C ui (pars ++ idx)` at q >= g, `mvp_lead_instb D
     (md.params ,,, rev (firstn g A)) (q - g) idx (rev bc.indices@[ui]-shaped
     telescope)`, using that the leading fields are kn-free;
   - prove the original analogue of `copy_index_inst` (sound instance check
     in `(Σ0, md.univs)`, weaken to Σt, rename is the identity on kn-free
     terms, lift by the non-leading part), with the telescope given by
     `copy_target_tele`;
   - turn `hinv` of `mvp_fields_typed` into the prefix form;
   - the index typing also needs `mvp_copy_indices_okb` of the key's
     container (already in `mvp_copy_okb`).
   Index-free containers pass trivially (`idx = []`).
3. Semantic side: ModelNestedSourceTransfer `container_field_transfer`
   (~277-372) takes `nested_container` and `block_shape C cdecl xpredT`.
   Switch it to `iblock_shape` (from `mvp_icontainer`, `ibs_parameters`),
   with `Is` = the interpretation of the renamed index arguments in
   `GR.nested_compiled_iblock_realization` (it accepts any `Is`; currently
   `[]`), splitting the arguments with `map_app`. Then update
   ModelNestedEnv (~240-253), ModelNestedNewInd (~886) and
   ModelNestedMvpCorr (138 hfree, 247), and drop the two index-free
   conjuncts of `mvp_key_certb`.
4. Tests (NestedMvpCompileTests / ModelNestedEnvTests, vm_compute):
   - accepted: a `vec T n` container and a `vlist A : list nat -> Type`
     style container;
   - rejected: a nonuniform container parameter (user decision (a)), lambda
     key arguments, and an All-like container whose index type mentions
     its parameter (`mvp_copy_indices_okb`);
   - kept: GuardTree, UWTree, ulist, natbox, dep_tree, G4 indexed T
     accepted; Rose rejected.
   Then rerun the probe
   /tmp/claude-1004/-home-rocq4lean/920c3ea4-028b-4634-897e-fde0276c3331/scratchpad/g3/probe/Probe10.v
   (expected unchanged until G6).

## Ordered plan and completion gates (superseded 2026-11-07)

Superseded by "Finishing plan" above. The six-step plan (1 target statement,
2 capture feasibility, 3 semantic mutual signature, 4 signature obligations,
5 families and interpretation, 6 integration and validation) is in this
file's history at commit `3f60eaa61`. Steps 2-3 became M2-M3, 4 became M4,
5 became M5-M6, and 6 became M7.

## Proof entry points

| Area | Files and established boundary |
| --- | --- |
| Production certificates | [NestedTypedGenericEnvironment.v](theories/NestedTypedGenericEnvironment.v), `nested_kernel_environment_typed_policy`; [NestedTypedGenericBlockChecking.v](theories/NestedTypedGenericBlockChecking.v), `template_nested_typed_generic_checked_block_sound`. These reflect the repaired typed worker, rather than the separate raw generic validator. |
| Finite expansion | [NestedGenericPositivity.v](theories/NestedGenericPositivity.v) and [NestedGenericExpansion.v](theories/NestedGenericExpansion.v). Shared relations are parameterized by abstraction evidence; reduction and typed-comparison aliases coexist. Successful certificates expand structurally without a checker-termination premise. |
| Capture planning | [NestedCapturePruning.v](theories/NestedCapturePruning.v), [NestedCaptureRenaming.v](theories/NestedCaptureRenaming.v), [NestedCaptureTyping.v](theories/NestedCaptureTyping.v), [NestedCaptureOpening.v](theories/NestedCaptureOpening.v), [ModelCaptureContext.v](theories/ModelCaptureContext.v). Forward general typing strengthening and removal of required recursive captures are not proved. |
| Candidate construction | [NestedGenericCompilation.v](theories/NestedGenericCompilation.v), [NestedGenericLexicalCaptures.v](theories/NestedGenericLexicalCaptures.v), [NestedMutualDeclarations.v](theories/NestedMutualDeclarations.v), [NestedMutualTyping.v](theories/NestedMutualTyping.v). Emission, numbering, metadata, and conditional typing are proved. Audit which clients still use reduction-specialized certificates. |
| Comparison semantics | [ModelNestedComparisonAbstraction.v](theories/ModelNestedComparisonAbstraction.v), [ModelNestedComparisonGenericObservation.v](theories/ModelNestedComparisonGenericObservation.v), [ModelNestedComparisonRecursiveOpening.v](theories/ModelNestedComparisonRecursiveOpening.v). Uniformity uses conversion soundness, including proof irrelevance. Abstraction evidence lives at the container's abstract universes and is transported by [PCUICNestedPositivityComparisonInstance.v](../safechecker/theories/nested-checker/PCUICNestedPositivityComparisonInstance.v). |
| Recursive opening | `nested_comparison_recursive_application_opening` in the preceding module operates under a candidate recursive interpretation. Candidate-family invariance/smallness remain premises; it does not assume the new family already satisfies its completed model equation. |
| Signature and bounds | [ModelNestedTelescopeSignature.v](theories/ModelNestedTelescopeSignature.v), [ModelNestedTypedReconstruction.v](theories/ModelNestedTypedReconstruction.v), [ModelNestedStratified.v](theories/ModelNestedStratified.v), [ModelNestedFibres.v](theories/ModelNestedFibres.v). `telescope_checked_source_selected_equation` derives reconstruction readiness from typing, but retains signature and child-correspondence conditions. |
| Final integration | [ModelNestedChecking.v](theories/ModelNestedChecking.v), [SupportedSpec.v](theories/SupportedSpec.v), [ConsistencySpec.v](theories/ConsistencySpec.v). Existing generated-declaration model results require fully checked generated obligations; they do not prove source interpretation preservation. |

## Verification and practical setup

The current checkout is `/home/rocq4lean/wt-nested-termination`, despite its
older directory name. It uses the `rocq-dev` opam switch. Preserve any new
working-tree changes when resuming.

For a fresh checkout, configure from the repository root:

```sh
opam exec --switch=rocq-dev -- ./configure.sh local
```

The root `make setmodel` target builds the necessary dependencies. Do not use
root `make all`, which also builds UntypedSafeChecker. With dependencies built,
the focused model build is:

```sh
opam exec --switch=rocq-dev -- make -C setmodel Makefile.rocq
opam exec --switch=rocq-dev -- make -C setmodel -f Makefile.rocq -j4 all
```

For runtime checker changes, use the public environment regressions:

```sh
python3 tools/test-nested-positivity.py --environment-only
```

Register new modules in the appropriate `_RocqProject.in` and regenerate its
Makefile. Complete rebuilds before running assumption audits: simultaneous
recompilation previously produced transient inconsistent-assumption errors.
Bound individual audit processes and compare actual `Print Assumptions`
outputs against the relevant existing dependencies. Check for admissions,
new axioms/parameters, disabled checks, diagnostic commands, and whitespace.

At `4303834b9`, the full setmodel build and 45 assumption audits passed with no
additions to the existing audited dependencies. That increment changed proofs,
not runtime algorithms. At `1ec251b50`, ten extracted environment checks and
15 assumption audits passed, including unsafe nonuniform rejection, safe
nonuniform acceptance, and SProp uniformity. These are historical checks, not
evidence that the unfinished model theorem exists.

Local helper scripts/logs may still be available under `/tmp`, including
`compile_nested_model.py`, `prepare_typed_generic_audit.py`,
`audit_nested_typed_generic.py`, `nested-typed-generic-audit.log`, and
`nested-comparison-final-build.log`. They are conveniences, not tracked
dependencies; inspect them before reuse and recreate them in a fresh checkout.

## Confirmed capture-feasibility obstruction

The public nested checker accepts the following shape (the regression is
`nested_env_dead_capture` in `TemplateNestedKernelEnvironmentTests.v`):

```rocq
Inductive Box (A : Type) : Type := pack : A -> Box A.
Inductive Container (A : Type) : Type :=
  make : forall x : A, Box (let ignored := x in A) -> Container A.
Inductive Tree : Type := leaf : Tree | node : Container Tree -> Tree.
```

When opening `Container Tree`, the later Box parameter is
`let ignored := x in Tree` in a context containing `x : Tree`.
Raw lexical capture must retain `x`: `nci_dead_parameter_obstruction` proves
that every valid raw mask retains a declaration that is not block-free.
However, the parameter zeta-reduces to `Tree`, for which the all-false mask
is valid and the captured context is empty. These facts are proved in
`NestedCaptureIndependenceTests.v`; they are not a counterexample to
positivity or semantic model existence.

Consequently gate 2 cannot be discharged by proving that accepted
certificates always have block-free *raw* captures. Do not add that assertion
as a premise or reject this example. The public regression preserves its
acceptance, and also keeps the existing unsafe nonuniform examples rejected.

`capture_prune_reducts_restore` and `capture_prune_reducts_total` now justify
pruning roots after supplied positivity-reduction certificates, with
restoration up to reduction. `nested_reduced_capture_interpretation` combines
that restoration with the existing typed-reduction interpretation and the
same interpreter's renaming lemma. It inherits the existing section's
conversion-soundness parameter; it is not an unconditional model theorem.
No normalization procedure or new accessibility assumption is supplied.

Remaining work includes deriving appropriate capture representatives for
all accepted certificates (or using a semantic encoding of recursive
captures), then the signature/bounds/source-correspondence gates above.
The raw lexical compiler itself has not been changed by these lemmas.
General nested consistency is still unfinished and `only_supported` has
not been extended.

### Automatic repair for type-valued lets

`NestedCaptureZeta.capture_type_zeta` now computes leading type-let
representatives by structural recursion on the original syntax. It never
unfolds a constant, case, fixpoint, or proof body. On typed roots its sort
cache guard distinguishes types/propositions from proofs; nonsort-cache lets
are unchanged. Substitution happens after recursion, so no normalization
oracle, search fuel, or accessibility argument is involved.

Every generic head capture plan now also contains `ghcp_representatives`,
a computed `capture_type_plan` for these representatives (including ancestor
prefix roots). The old literal mask/certificates remain for the raw emitter;
its exact computation equations have not been silently replaced. The new
plan is preserved through lexical planning and numbered compilation.
`generic_representative_constructors_capture_correct` also derives scoped
translated constructors and exact restoration of their representative
instances, normalizing ancestor prefixes consistently. It needs only the
existing source abstraction scope, obtained from `gco_constructors`, not a
caller-supplied generated-support premise. The generic regression checks
the actual restored constructor as well as its computed mask.

`nested_type_zeta_interpretation`,
`nested_capture_type_plan_interpretation`, and
`nested_capture_type_prefix_interpretation` and the compiler-plan wrapper
`nested_generic_capture_prefix_interpretation` prove preservation directly from
the interpreter's substitution/renaming equations. Unlike the earlier typed
reduction bridge they need no typing, conversion-soundness, normalization,
or generated-environment premise. Tests show the accepted dead parameter
gets an empty captured context, used/protected locals remain, nested lets
are handled, and a generic plan retains required ancestor captures while
removing a dead local. A model regression instantiates the equation for the
inhabited dead-capture example for every interpretation and assignment.

This removes the concrete dead-let obstruction at the model-facing capture
interface. It does not prove all accepted nested blocks have block-free
representative captures. In particular the pass is deliberately limited to
leading type-valued lets. Converting the entire raw emitter to representative
parameters, or constructing the general source model without it, still
requires source/copy correspondence; finite signature/bounds and final
consistency integration remain unfinished. Do not read these helper results
as a completed general nested-inductive model.

## Material captures and checked unit shapes

The next continuation adds `NestedGenericMaterialReduction`,
`NestedGenericMaterialCaptures`, and `NestedGenericMaterialLexicalCaptures`.
They follow the finite expansion certificate, retaining its supplied reductions,
materialize the constructors, and prune those constructor terms rather than all
fixed parameter values. No reduction search or normalization/accessibility
premise is introduced. The lexical walk computes the parent's material mask
before passing bindings to its children. `generic_compilation_candidate` now
carries these plans in `gcc_material_plans`; the literal emitter and its original
computation equations remain unchanged. `ModelGenericHeadCaptures` derives
interpretation equations from the material plans' own support certificates.
These equations concern symbolic-head aliases, not realization of the original
container families.

Tests cover a phantom fixed value and a beta-dependent fixed value. Both source
environments are accepted by the public checker; their material plans drop the
recursive local. The model-environment extraction suite is available as
`python3 tools/test-nested-positivity.py --model-environments` after building
setmodel. It includes the existing unsafe-input rejection tests.

`ModelNestedTypedReduction` also derives an arity-stage model, unit-family typing
soundness, and telescope/constructor-shape smallness directly from a modeled
prefix and checked source block. There is no caller-supplied candidate-family
invariant, generated-constructor typing, or fibre-smallness premise.
`nested_checked_unit_application_opening` lends that derived data to the existing
comparison opening theorem. `ModelNestedUnitArityTests` instantiates these results
on checked rose/list metadata. Assumption audits of the new bounds/opening add
nothing to the existing `arities_rec_sound` assumptions.

### A remaining neutral capture is genuine

Do not replace the missing general argument with a claim that material captures
are always block-free. `NestedGenericMaterialCapturesTests` now contains a
counterexample with a neutral primitive projection. Its source shape is:

```
Capsule (A : Type1) : Type1 := { code : Set; payload : A }
Family (A : Type1) (c : Capsule A) : Set := family : code c -> Family A c
Outer (A : Type1) : Type1 := outer : forall c : Capsule A, Family A c -> Outer A
Tree : Type1 := leaf | node : Outer Tree -> Tree
```

The public checker accepts the explicitly assembled environment. All four
blocks satisfy `supported_declb`, so the ordinary independence/recursive-let
restrictions do not exclude it. Source Rocq accepts the same example with
primitive projections, matching the target metadata. It rejects the ordinary-projection version; Lean 4.34.1 rejects
the nested local parameter. `NestedSourceCaptureKernelTests` preserves both
Rocq results, an inhabitant of the accepted primitive version, and the phantom
and beta cases. Projection metadata and universe bounds are checked normally.

At the `Family Tree c` opening, the material constructor still contains the
neutral `code c`. `ngp_neutral_capture_obstruction` proves every valid
local-variable mask retains the recursive `c : Capsule Tree`;
`ngp_material_is_not_block_free` checks this for the actual computed material
plan. Thus phantom elimination and certified beta/zeta materialization do not
establish universal block-free local capture feasibility. The user explicitly
chose to preserve the Rocq-accepted primitive-projection case. The proposed rejection policy was removed without committing it; do not
reinstate it to evade this model obligation.

The remaining construction must represent the nonrecursive observations of
such values semantically (for example, shape-indexed captures retaining `code`
while recursive payloads are represented by children), and prove the source/copy
value relation. Checked unit shapes supply bounds but not that relation. The
finite-signature instantiation, source/container/constructor/case correspondence,
and extension of `only_supported`/consistency are still unproved. The general
nested model is **not finished**; no conditional model theorem in this branch
should be reported as completing it.


## Primitive-projection scope correction

Testing only ordinary record projections gave the incorrect impression that
both source kernels reject this example. With `Set Primitive Projections`, Rocq
accepts it and a concrete inhabitant checks. The user explicitly confirmed that
this Rocq-accepted case stays in scope. Public acceptance and the unsafe-input
rejection controls are preserved. Finishing the model requires the semantic
capture factorization described above; a ban on all recursive local captures
would exclude a source-kernel-supported input.


`ModelNestedProjectionCaptureTests` now verifies that factorization for the
concrete accepted fixture. `family_payload_independent` proves equality of the
source `ind_sem` sets whenever the two captured records have equal observed
codes, for arbitrary owner interpretations and payloads. The derived
`family_factors_through_code` replaces the captured record by its code and a
canonical dummy payload for interpreting this family. `observed_code_small`
derives membership of the observed code in its declared universe from membership
of the original record in the checked capsule interpretation. The proof uses
only the existing set model, not a capture-independence or normalization premise.
This discharges the concrete observation/bound calculation. General extraction
of such observations, source/copy correspondence, and consistency integration
remain open; raw compiler captures are not silently replaced by this fixture.

## Observed auxiliary family and concrete source correspondence

`ModelNestedObservedFamily` constructs the one-field auxiliary family using
`ModelNestedFibres`, with observed types as indices, one constructor kind and
no recursive positions. All signature obligations are discharged in the module;
`observed_family_small` bounds each fibre without bounding the union of all
indices in the same universe. Constructor formation, its computation rule and
dependent elimination are proved for the resulting fixed point.

The neutral-projection regression now connects this construction to source
metadata in `ModelNestedProjectionCaptureTests`:

- `family_exact_values` characterizes precisely the source constructor values.
- `observed_fibre_realizes_source` identifies the auxiliary fibre at `code c`
  with the source `Family A c` interpretation. Its only source premise is that
  `c` belongs to the capsule interpretation; `observed_code_small` derives the
  index bound from that premise.
- `observed_source_family_small` derives source-family smallness through this
  equality, without a caller-supplied capture or signature bound.
- `source_constructor_value`, `source_branch_observation` and
  `source_case_is_observed` match the original constructor encoding and canonical
  `ModelInductive` branch/case semantics. `source_case_dependent_elimination`
  transfers dependent elimination along this correspondence.

This closes the auxiliary-family calculation for the concrete primitive-
projection example, including source values, smallness and case behavior. It
preserves the source encoding rather than inserting administrative arguments.
It does not yet derive observation indices for every generic compiler plan,
construct the coupled main/container signature for every accepted block, or
extend the general consistency theorem. Those are still required completion
gates; neither raw emitter equations nor acceptance have been weakened.

Validation: `make -j8 setmodel`; all fourteen public extracted model-environment
cases retain their verdicts, including primitive projection acceptance and
unsafe nonuniform rejection. The auxiliary-family assumption audit matches the
existing box-fibre theorem; source correspondence adds only the existing
primitive type assumptions (string/int/float), with no new logical axioms.

### Computed source observations for unary leaves

`NestedUnaryObservations` now computes certified source-metadata views rather
than asking callers to unfold a particular container. The unary view recognizes
one informative constructor, one assumption field and no constructor indices.
The first-sort view recognizes a leading type-valued field with arbitrary
remaining payload. `ModelInductive` derives exact source values, original
constructor/branch/case semantics, dependent elimination and factorization across
different parameter environments from these views. The first-sort view derives
the decoded type's universe bound from ordinary source-container membership.

`generic_material_leaf_observation` selects the unary view only for a material
leaf with no owner or active-head occurrence, after accounting for quantified
residual source parameters. A residual parameter can itself be recursive; it is
not mistaken for an extra source-constructor field. Other shapes return `None` and
remain pending model cases; this is not an admission restriction. The optional
view is computed from the generic origin.
`generic_compilation_source_observations` produces a certified optional entry
for every numbered copy using its existing material plans. `ModelNestedTypedReduction`
computes its semantic index at the source universe instance and actual parameter
prefix, proves the parameter count from the origin, and derives source values,
factorization, auxiliary-fibre realization, smallness and source elimination.
The auxiliary-fibre and smallness lemmas take the scalar index bound; they do not
yet derive that bound for every possible source leaf.

`ModelNestedComputedObservationTests` exercises the actual neutral-projection
origin: its computed index is `code(c)`, its bound follows from source Capsule
membership, and its source family equals the observed auxiliary fibre. Changing
the owner interpretation and recursive payload preserves the family when this
index agrees. The earlier projection regression now uses the generic metadata
lemmas for its bound, factorization and case equation.

This closes this leaf case, not the general encoding: multi-constructor and
indexed observations, recursive/dependent telescope signatures, all source
bounds and coupled source/copy correspondence still need construction before
extending `only_supported` or the consistency theorem.

The source-observation interface also identifies primitive-projection fields
from the computed unary view: their index is the projected component of the
parameter environment. Equality of that component suffices to factor the source
family, even if the captured records differ elsewhere. When the selected record
is a member of a source family whose first field is a sort, its membership
derives the observation bound through `nested_generic_projection_index_bounded`.
For assumption-only source parameter telescopes,
`nested_generic_projection_index_argument` identifies the selected projected
value with an actual copy argument. Candidate independence requires owner
absence only for that argument; other arguments may contain recursive
occurrences. `nested_candidate_projection_shared_auxiliary` realizes both
candidate-dependent source families with one bounded auxiliary fibre. The
accepted neutral-projection regression derives the bound from source-record
membership. `ModelNestedProjectionParameterLets` also handles parameter
definitions: a source context substitution identifies the selected projection
with its substituted term, and owner absence of that term yields candidate
independence when both candidate interpretations are well formed. General
observation extraction and the coupled recursive signature remain open.

### Finite constructor observation tables

`ModelInductive` computes an observation for each source constructor by
filtering its interpreted telescope assignments through the constructor's
result-index check. Its source-values theorem retains the original constructor
number and encoded fields. `ModelNestedObservedConstructors` realizes any
finite vector of these observations as small auxiliary fibres with those same
constructor values, and proves dependent elimination and covariance when the
components grow. Empty constructor lists have empty source interpretation.

`generic_compilation_source_observations` records the source/copy constructor
count agreement. `ModelNestedConstructorObservations` connects this compiler
record to the finite table and derives component bounds from `em_small` and
source parameter satisfaction; the same bounds and auxiliary realization now
apply to arbitrary recursive candidates whose actual parameter values satisfy
the modeled source telescope, even when those values change with the candidate.
`nested_candidate_typed_auxiliary_realization` derives this fit from typed actual
parameters and typing soundness in the candidate arity stage; it retains the
existing source-universe satisfaction and semantic-environment hypotheses.
`nested_candidate_application_auxiliary_realization` obtains parameter
instantiation and source-universe satisfaction directly from typing the source
application in the arity stage, using the existing guard-correctness contract.
For the unit candidate, `nested_checked_unit_application_auxiliary` also
derives arity-stage well-formedness, semantic soundness and `genv_ok` from
the checked source block and modeled prefix.
It relates the modeled source to the auxiliary
family under the existing informative-block, instance and parameter contracts.
The semantic regression includes a two-constructor body and a separate indexed
metadata example; the latter tests interpretation and is not a source-typing
certificate. `ModelNestedCandidateObservations` additionally derives candidate
independence when all copy arguments omit the new block, and a regression uses
an actual compiler origin with an ancestor argument.

`ModelNestedObservationMonotonicity` reduces component growth to preservation
of the constructor-fit predicate. For a `postel` positive telescope it derives
that preservation from family inclusion and agreement of parameter environments,
including preservation of dependent result indices. It derives parameter
agreement from checked declarations and owner freshness, including parameter
definitions. It lifts positive telescopes to source-family monotonicity when
the interpreted actual arguments agree. A separate substitution bridge proves
monotonicity of an instantiated positive telescope when the interpreted
parameter prefix changes with the recursive candidate; it also preserves the
dependent result indices. A checked context substitution reconstructs the
source parameter environment, including local definitions. This lifts the
telescope result to constructor-fit and source-family monotonicity with
different interpreted parameter values, including parameters interpreted in an
enclosing constructor environment. The checked source block now supplies the
parameter, constructor-field and result-index scoping facts, including the empty
constructor case; callers need not assume them separately. Regressions instantiate
a parameter with the growing tree family and with a product that also refers to
an enclosing local variable. Generic constructor certificates now derive model
positive telescopes and checked source monotonicity for the existing plain
product-shaped fragment; the regression uses such a certificate directly.
The remaining general result must derive positive telescopes for nested openings
from generic positivity and connect them to the
coupled recursive families, including administrative indices and source case
correspondence. The finite-table construction alone
neither proves this monotonicity nor extends the consistency theorem.

The generic expansion certificate now records that every fresh opening marker
has inductive index zero, as produced by the generic positivity rule. The
original field and container positivity certificates can consequently be
reconstructed from expansion evidence, including nested openings. The
certificate-guided materialization also preserves generic positivity: its
proof transports witnesses across local contexts of equal length. Computed
material capture sources now carry those certificates automatically. The outer
constructor certificate is preserved as well, and yields a model telescope for
the existing plain fragment. Generic positivity also
derives the exact recursive-head shape and, with the existing independence
condition, the strong constructor-telescope shape used by reconstruction.
The checked reconstruction equation now takes those generic certificates and
derives its readiness from source typing. A canonical encoding records both
the child family and argument-list length; for bounded candidates it supplies
both child correspondence directions automatically. Bounding the candidate
preserves its interpretation. This specializes the equation to that encoding;
constructing the full nested signature, deriving its positivity and bounds,
and connecting its source semantics remain to be established.
