# Rocq4All on the Lean Kernel Arena

This folder evaluates the OCaml extraction of Rocq4All's Template checker on
the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena), using
[`rocq-lean-import`](https://github.com/rocq-community/rocq-lean-import) to
bring Lean exports into Rocq, following
[`rocq-lean-arena`](https://github.com/theostos/rocq-lean-arena).

These are the pipeline's sources only. The scripts build and run in the
working directory `/home/rocq4lean/lean-arena-pipeline` (the `P` of each
script), which also holds the clones, toolchains, extraction output and
results. `./link_workdir.sh` symlinks every tracked file here into it; rerun it
after adding a file (`ROCQ4ALL_PIPELINE` selects another working directory).

Extraction uses `/home/rocq4lean/MetaLean` by default; `ROCQ4ALL_SOURCE` selects
another built source tree. The source checkout and `rocq-dev` switch are not
patched. `extraction/out/SOURCE_REVISION` records the extracted revision.

## Pipeline

```text
Lean export (NDJSON)
  -> legacy lean-export        rocq-lean-arena's ndjson_to_lean_export.py
  -> Lean Import               rocq-lean-import; the Rocq kernel checks each declaration
  -> Rocq4All Check Library    plugin/: quote the environment to the extracted
                               Template syntax and run the extracted checker
```

`Rocq4All Check Library` collects every constant and inductive block the
current library declared, quotes them and everything they depend on with
MetaRocq's recursive quoter instantiated at the extracted syntax
(`plugin/src/ast_quoter.ml`), and forces the partial `run_template_nested_kernel_environment`
with the Template guard `direct_unguarded_template_guard`
(`safechecker/theories/environment-checker/GuardChecker/TemplateDirectUnguardedGuard.v`), which checks only the
syntactic restrictions `wf_fixpoint`/`wf_cofixpoint`; providing a verified
structural Template guard remains a separate obligation. The bounded
annotated checker and `ROCQ4ALL_CHECKER=bounded` have been retired. The current
entry point is documented in `safechecker/theories/README.md`.
The default checker and `ROCQ4ALL_CHECKER=nested` use nested positivity;
`ROCQ4ALL_CHECKER=direct` remains a compatibility alias. A completed `None`
is rejection; an interrupted or nonterminating run gives no rejection verdict.
The runtime accepts no kernel certificate; acceptance soundness assumes that
certificate separately, including guard correctness.
`ROCQ4ALL_SORT_MODE=sprop` (the default) selects the sort discipline used by
Lean imports; `ROCQ4ALL_SORT_MODE=rocq` selects ordinary Rocq `Prop`. Use the
latter when probing this repository's Rocq definitions.

## Layout

| path | what |
| --- | --- |
| `rocq4all/` | retained baseline snapshot; `build_all.sh --snapshot REV` selects a fresh snapshot |
| `extraction-plugin/` | Rocq's extraction plugin with one patch (`plugins/extraction/polyprop.patch`) |
| `findlib/` | findlib override that makes `rocq -I findlib` load the patched plugin |
| `extraction/` | `Extract.v`, `extract.sh`; output in `extraction/out` |
| `checker/compile_extracted.sh` | sanity compile of the extracted modules |
| `rocq-lean-import/` | the importer, built against `rocq-dev`, on local branch `rocq4all-arena` (upstream `2d28bbe` plus `patches/rocq-lean-import/`) |
| `plugin/` | dune project: `checker/` (extracted code as `Rocq4all_checker`), `src/` (quoter, command), `theories/Loader.v` |
| `arena-checker/` | `rocq4all.yaml` and its `build.sh`/`run.sh`, copied into the arena |
| `lean-kernel-arena/` | the arena at the commit `rocq-lean-arena` pins |
| `rocq-lean-arena/` | reference integration; its NDJSON converter is reused |
| `elan/`, `venv/` | local Lean toolchains and the arena tool's Python dependencies |
| `rocq_arena.sh` | `rocq` with all the above on its load path |
| `build_all.sh` | rebuild everything in order |

## Running

```sh
P=/home/rocq4lean/lean-arena-pipeline
./build_all.sh                          # incremental
cd lean-kernel-arena
export ELAN_HOME=$P/elan PATH=$P/elan/bin:$P/rocq-lean-arena/scripts/no-perf:$PATH
$P/venv/bin/python lka.py build-test tutorial
ROCQ4ALL_TMP_ROOT=$P/runs $P/venv/bin/python lka.py run --checker rocq4all --test 'tutorial/*'
```

`run.sh` keeps each run's `Check.v` and Rocq output in a temporary directory
and prints a `verdict:` line saying which stage decided. Environment
variables: `ROCQ4ALL_BISECT=1`
(on a rejection, name the first failing declaration),
`ROCQ4ALL_LEAN_ERROR_MODE` (`Fail` by default), `ROCQ4ALL_MEMORY_KB`,
`ROCQ4ALL_TMP_ROOT`, `ROCQ4ALL_KEEP_TMP=0`.

`ROCQ4ALL_IMPORT=direct` bypasses Lean Import and the Rocq kernel: the NDJSON
goes straight to Template syntax through Rocq4All's
`tools/lean-template-import` (build it with that directory's `build.sh`;
`ROCQ4ALL_SOURCE` selects the checkout). The default, `host`, is the path above.

## Recursive type aliases

Both the arena quoter and the standard Template quoter expose recursive type
annotations of already typed Rocq terms. They unfold the function telescope
and the declared decreasing argument's type for a fixpoint, or the result type
for a cofixpoint. Reduction follows local binders and let definitions. Original
alias dependencies and universe levels are retained; bodies and decreasing
argument indices are unchanged. The exported block still goes through the
existing recursive-shape and guard checks. This resolves aliases such as
`LevelSet.Raw.t := tree` in AVL `join` without relaxing the target theory.

The arena's sharing cache distinguishes local contexts for open terms and
continues sharing closed terms across contexts. A memoized free-variable-depth
calculation avoids expanding shared syntax into trees.

`export/theories/RecursiveAliasExamples.v` covers transparent chains, applied,
function-type and local aliases, mutual and indexed recursion, cofixpoint result
aliases, computation proofs, and identical syntax under different local aliases.
It is checked through both the arena regression runner below and the main
quotation/export/import pipeline. Coinductive elimination remains a separate
target-theory limitation; the cofixpoint tests check declarations themselves.

## Replaying repository definitions

After building the local `.vo` files, `pipeline/checker.exe`, and the arena
plugin, run the definition replay from the repository root:

```sh
python3 tools/lean-arena-pipeline/replay_definitions.py MetaRocq.Utils \
  --plugin-path /path/to/plugin/_build/install/default/lib \
  --output /tmp/rocq4all-definition-replay
```

With no library argument the script inventories all registered Rocq libraries.
Use `--jobs` to run multiple library replays concurrently.
Use an exact library name and `--definition` with a qualified declaration
name to isolate a constant or inductive and its dependencies. `--keep-exports`
retains the input for direct replay. The JSONL report records the quotation
outcome and the last checker event for each run, including timeouts and
libraries without concrete declarations. Missing libraries, stale source
artifacts, and inconsistent compiled dependencies have separate statuses.
The `assumed_native_declarations` field lists primitive operations and symbols
that quotation represents as assumptions.

`--per-root` retries each declaration and concrete sort instance separately
if the library closure fails. Each retry records its status in the library's
`root-results.jsonl`. This lets the sweep reach definitions whose dependencies
are independent of an earlier rejection.

This command follows transparent bodies, keeps opaque declaration types, and
omits their proofs by default. Add `--include-proof` to a focused
`--definition` replay to check the selected opaque proof body. The exporter
keeps other opaque proofs closed and reports an error if the selected proof
has private polymorphic universe constraints. Quotation specializes sort-polymorphic declarations,
exposes recursive annotations, and uses the kernel's arity context when
an inductive arity ends in an alias. For template-polymorphic constructors,
it exposes direct aliases to closed inductive field types and can infer the
instance of a saturated constructor from a direct result type alias. The
extracted checker validates universes.
A failed dependency can stop the checker before it reaches the requested
declaration. The Prop and SProp modes each require the entire quoted closure
to use the corresponding propositional sort.

## Repository self-checking probes

With local `.vo` files and a built plugin, run:

```sh
python3 tools/lean-arena-pipeline/selfcheck.py \
  --plugin-lib /path/to/plugin/_build/install/default/lib \
  --output /tmp/rocq4all-selfcheck --timeout 180
```

This runs aliases of the checker definition, its soundness theorem, and smaller
controls through the recursive quoter and extracted checker in Rocq mode.
Each alias brings its transitive dependencies, including opaque proof bodies.
It is not an exhaustive traversal of all repository declarations. `--case`
selects individual probes. Sources, logs, and `results.json` are retained;
rejection, quoting refusal, compilation errors, and timeouts have separate
statuses. Any non-acceptance gives the script a nonzero exit code.

Self-checking is not yet established. `Nat.add` and the Rocq `Prop` control
are accepted. `MRProd.map_pair` is rejected at its dependency
`Corelib.Init.Datatypes.fst`: the quoter emits template inductives as
monomorphic, losing the specialization used by their clients. The preceding
`prod` declaration passes after repairing its universe-level footprint.
Even the ground pair probe is rejected at its wrapper definition.

Sort-polymorphism specialization now makes the `ssr_have_upoly` probe pass.
The checker-definition and soundness-theorem probes still exceed their
180-second limits; a timeout is neither acceptance nor rejection. The
`pcuic-typing`, `pcuic-conversion`, `pcuic-wf`, and `pcuic-definitions` cases
probe the declarative theory separately; `pcuic-isarity` is a smaller control.
The last collects the 22 explicit
computational/inductive definitions and positivity instance in
`PCUICTyping.v`, rather than claiming coverage of its imported module exports
or all its lemmas. Their dependencies are quoted with proof bodies.

In the recorded run, all four larger PCUIC probes exceeded 180 seconds.
`typing` quotation itself completed in about 10 seconds. Its 2,735-declaration
closure has 334 global universe levels and 7,014 constraints; validating that
universe context alone also exceeded a 60-second diagnostic run, without
checking any declarations. The smaller `isArity` probe returned rejection:
its first failing dependency is `MetaRocq.Common.Universes.LevelExprSet.Raw.elt`,
the alias `(Level.t * nat)`. This is a dependency/universe-translation boundary,
not a reported failure of the `typing` inductive's positivity. These results
do not establish acceptance of `PCUICTyping.v`.

The `boxed-prop` probe exercises the explicit embedding
`Box@{u} : Prop -> Type@{u}` from `MRSquash`, together with its `box` and
`unbox` operations. `lift_sorting` stores its logical side conditions in
`Box`, avoiding an implicit use of `Prop` as a `Type`-valued product
component. The universe is explicit in the probe so that it does not also
request unrelated universe cumulativity.
The focused `pcuic-lift-sorting` probe checks the changed definition and its
dependency closure. It passes the separate universe-bypassed diagnostic
(335 declarations), while the normal run still stops earlier at
`LevelExprSet.Raw.elt`. Diagnostic acceptance is not a soundness claim for
the original environment. Before the compatibility layer below, the same
diagnostic passed `lift_sorting` and stopped at the external
`Equations.Prop.Classes.NoConfusionPackage`.

`MRNoConfusion` supplies a repository-local replacement for that package.
Its discrimination relation stays in `Prop`, while section/retraction laws
compare `box`ed proofs. Its elimination interface transports over `Box`,
and its derivation tactics keep propositional elimination motives boxed
until elimination is complete. The `noconf` tactic similarly boxes a
propositional motive and restores the original goal after elimination.
Repository derivation sites explicitly import this layer after Equations; the installed dependency is unchanged. The layer
supports both `Derive NoConfusion` and `Derive NoConfusionHom`, including
indexed families, without proof irrelevance or additional axioms.

The `boxed-noconfusion`, `boxed-noconfusion-derived`, and
`boxed-noconfusion-indexed` probes check the package/eliminator, an ordinary
instance with constructor injectivity, and an indexed instance respectively.
All three pass the separate universe-bypassed diagnostic. The
`boxed-noconfusion-byte` probe additionally checks `ByteCompareSpec.compare_eq`,
including its use of `noconf`; it also passes that diagnostic. Normal checking
still encounters the independent universe/template-specialization boundary;
these diagnostic results do not establish ordinary checker acceptance.
With the compatibility layer, the larger `pcuic-typing` diagnostic passes
the former package failure. Recursive annotation exposure now also gets past
`LevelSet.Raw.join`; the `pcuic-avl-join` probe accepts its full dependency
closure with the diagnostic universe bypass. Those probes next encountered
`Stdlib.PArith.BinPos.Pos.peano_ind`. The Prop-only replacement described below
gets the `pcuic-typing`, `pcuic-conversion`, and `pcuic-wf` diagnostics past it
and past `Z.strong_right_induction` with the Prop-only replacement below.
Reflexive transport reduction also gets past `RingMicromega.check_inconsistent_sound`.
The natural-induction replacements below also get past `N.bi_induction` and
`N.strong_right_induction`. Specializing transparent applications at Prop
arguments also removes the transport boundary in `RingMicromega.eval_Psatz_Sound`
and the well-founded elimination boundary in `Z.strong_left_induction`.
`ZMicromega.max_var_nformulae_mono_aux` then exposed another boundary:
its `Pos.max_case_strong` wrapper builds an equality in `Type` between `P x`
and `P y`, even when `P` returns `Prop`. The checked proof reconstruction below
gets past it. Boxed subset/equality and list-order repairs remove the following
dependency failures. Those runs next exposed proposition-valued fields in
`PCUICCumulativitySpec.conv_predicate` and
`PCUICGlobalMaps.on_constant_decl`. The universe-instance comparison and
quotient-declaration conditions now use `Box`, as does the dependent
universe-instance comparison. The `boxed-cumul-predicate` and
`boxed-constant-declaration` probes exercise these definitions; both pass
the separate universe-bypassed diagnostic.

The next boundaries, `conv_mfixpoint`, `sorts_local_ctx`, and `type_local_ctx`,
also use explicit boxes for recursive-argument, binder, and sort comparisons,
context sort equalities, and the empty-context sort-validity condition.
Mismatched context/sort lists use `Empty_set`, preserving rejection while
keeping the result in `Type`. Both `boxed-recursive-comparison` and
`boxed-context-sorts` pass the separate universe-bypassed diagnostic.
The same representation is used for relevance evidence, projection conditions,
inductive-sort conditions, nonproof evidence, and global/extension universe
validity. The `boxed-relevance`, `boxed-inductive-conditions`, and
`boxed-environment-conditions` probes expose these additional interfaces.
Empty projection metadata uses `unit`; invalid metadata shapes use `Empty_set`.
With these wrappers, the separate universe-bypassed runs accept `typing`
(2,724 declarations), `convSpec0` (2,723), and `wf` (2,793), including their
dependency closures. Checking took approximately 246–265 seconds per run,
excluding quotation. This is diagnostic acceptance, not acceptance by the
normal checker with universe validation enabled.
These focused results verify removal of particular rejection points, not
full self-checking. Universe validation remains enabled in every production
executable. The combined 22-definition probe additionally reaches the concrete
nested-positivity criterion. Its previous rejection at
`comparison_abstract_nested_constructor` came from Prop-valued occurrence
predicates supplied to Type-valued `All`. Occurrence and marker-freshness
premises now use `All` of explicit `Box` witnesses in both ordinary and
comparison-based positivity. The `boxed-positivity-premises` probe isolates
these definitions; `forallb_All_box` and `All_box_forallb` connect the new
representation to the unchanged boolean checks. The focused positivity probe
accepted 2,309 declarations under the diagnostic universe bypass. The combined
22-definition probe then accepted all 2,884 declarations: approximately 13.5
seconds for quotation and 254.2 seconds for checking. These runs do not validate
universe consistency or comparison; normal-universe acceptance remains open.
The combined probe with a freshly built normal checker reached its 600-second
limit without a verdict. This is a timeout, not rejection or acceptance.
`isWfArity` now boxes its arity-equality witness as well. Use `--no-bisect` for expensive probes when only
the initial verdict is needed; a bisection timeout must not obscure an earlier
reported rejection.
The indexed fixture disables automatically generated elimination schemes
so that the probe targets the derived package rather than unrelated SProp
schemes. Generic Equations elimination on proposition-valued hypotheses can
still introduce proposition-valued sigma fields; replacing that broader
interface is separate from this no-confusion compatibility layer.

`PartialFixpoint` derives matching local instances for external
`Partial.orec`, preserving its dependent-elimination proofs. The
`boxed-noconfusion-partial` probe records a separate earlier rejection at
`Partial.Util.hProp`, whose original definition uses equality on a
proposition-valued carrier; this external definition is unchanged.

## Propositional positive induction

`MRPositive.positive_peano_ind` is a direct Prop-only specialization of the
binary-positive induction algorithm. It keeps its motive in `Prop`, avoiding
the `Prop`-to-`Type` application in Stdlib's `Pos.peano_ind`. Its proof is
closed under the global context. `MRArith` exports it and uses it directly.

Importing `MRPositive` also registers the original and replacement constants
for both quoters. On encountering `Pos.peano_ind`, quotation retains its
name and declared type, and supplies a reference to the local proof as its
body. The quoters require a transparent, monomorphic replacement and check
that its type is convertible to the original type. The local definition is
included as a dependency and checked normally; no axiom or positive checker
verdict is substituted. Self-check results concern this translated environment,
including the replacement proof. Installed Stdlib files remain unchanged.

The `positive-induction` self-check probe exercises the local principle, the
standard-library name, and an application proving every positive reachable
by successors. It passes with normal universe checking. The production
pipeline has a corresponding `positive_induction` fixture. The quotation
regression runner additionally verifies refusal of replacements with an
incompatible type or an opaque body.

## Propositional well-founded induction

`MRWellFounded.acc_ind_prop` recurses directly over accessibility evidence
with a Prop-valued motive. `well_founded_ind_prop` uses it with a well-founded
relation, and `integer_strong_right_induction` reconstructs the statement of
`Z.strong_right_induction` using the bounded integer relation and `Z.lt_wf`.
All three proofs are closed under the global context.

`MRArith` exports this module. Its registrations select the integer replacement
in both quoters, under the same transparency, monomorphism, and type-conversion
checks as positive induction. Export regression tests verify that the quoted
standard-library constant points to the local proof; the quotation runner
also checks refusal of an incompatible integer replacement.

The `well-founded-induction` and `integer-induction` probes pass with the
**temporary universe bypass only**. Normal runs still reject at `acc_ind_prop`
and an earlier `le` dependency, respectively. This removes the Prop-motive
boundary without claiming that the independent universe/template translation
issues, or complete repository self-checking, are solved.

## Propositional induction on binary naturals

`MRNatural.natural_peano_ind` splits zero from positive naturals and uses the
Prop-only positive induction principle. `natural_bi_induction` retains the
standard statement, using the forward implication of each successor step.
`natural_strong_right_induction` uses Prop-only well-founded induction over
`N.lt_wf`. All three proofs are closed under the global context.

`MRArith` exports their registrations for `N.peano_ind`, `N.bi_induction`, and
`N.strong_right_induction`. Both quoters preserve the source name and declared
type, check the replacement's type by kernel conversion, and include its
transparent definition as an ordinary checked dependency. Export tests check
all three replacement bodies and dependencies; arena tests reject incompatible
registrations for each entry.

The `natural-induction` probe passes with normal universe checking. Normal
`natural-bi-induction` and `natural-strong-induction` runs still reject at the
local bidirectional principle and an earlier `le` dependency, respectively.
All three focused probes pass with the temporary universe bypass. These
results are diagnostic and do not establish self-checking.

## Reflexive transports

Both quoters reduce fully applied `eq_rect` when its proof weak-head reduces
to `eq_refl`. They verify kernel convertibility, preserve extra application
arguments, and leave the transported value unexpanded. Equal endpoints alone
do not trigger reduction: opaque/unknown proofs and partial applications stay
unchanged. An immediate enclosing let is removed only if the reduced body no
longer uses its binding; otherwise the binding remains.

This removes the reflexive Prop-motive transport in
`RingMicromega.check_inconsistent_sound` without treating Prop as Type or
changing the checker. Shared `ReflexiveTransportExamples.v` covers direct,
local, transparent, nested, and overapplied transports, plus data and retained
bindings. Main-quoter tests verify preservation of opaque/unknown equality
proofs, unspecialized partial applications, and distinct local proof contexts. The arena and pipeline
fixtures pass with normal universe checks; the larger PCUIC runs still require
the separate diagnostic universe bypass and do not establish self-checking.

## Transparent helpers applied to propositions

Both quoters inspect applications of transparent constants. When an argument
is a proposition or a Prop-valued family but its formal parameter expects
Type (or Set), they weak-head reduce the applied helper and check that the
result is kernel-convertible to the original term. This specializes equality
and accessibility eliminators, including partially applied recursors whose
motive is already supplied, without treating Prop and Type as convertible.
It also covers ordinary transparent helper functions at the same boundary.
Opaque helper heads and Type-valued family arguments do not trigger this
specialization.

An unknown or opaque equality proof remains the scrutinee of the specialized
match; it is not replaced by reflexivity. Arguments after the elimination are
retained, and an immediate let is removed only when its reduced body no longer
uses the binding. The exported universe context includes levels introduced by
unfolding helper bodies, even when the helper declaration itself disappears
from the dependency closure.

`ReflexiveTransportExamples.v` exercises dependent, opaque-proof, overapplied,
and local-motive transports, three well-founded interfaces, and a transparent
helper with a universe level used only in its body. Main-quoter tests check proof
scrutinees, preserved data/opaque applications, exposed accessibility recursion,
and the universe footprint. The `closed_wf` and `closed_prop_choice` production
fixtures pass normal checking. The broader `prop-transport` and
`prop-wf-application` probes distinguish the independent universe/template
boundary from these normalization tests.

## Boxed subset and decidable-equality proofs

`MRNoConfusion.NoConfusionPackage_sig` packs the subset proof field in
`Box` before using Equations' Type-valued sigma. Its discrimination relation
compares the packed values; unpacking recovers equality of the original
subset values. Explicit endpoint transports prove both inverse laws.
This replaces the generated relation that supplied `P : A -> Prop` directly
to the sigma's Type-valued family parameter.

`MRSquash.BoxedEquality` implements Hedberg's argument with boxed equalities
between paths. It derives proof uniqueness from a decision procedure; it
assumes neither proof irrelevance nor UIP. The byte no-confusion retraction,
the universe-sort comparison, list-set Leibniz equality, and nonempty-set
equality proofs use these boxed lemmas instead of
Stdlib's unboxed `eq_rect_eq_dec`/`UIP_dec` proof dependencies. The old
`uip_bool` helper is removed after replacing its sole caller. These proofs,
the subset instance, and the max-case proof are closed under the global
context.

The `boxed-noconfusion-sig`, `boxed-equality-transport`, and
`boxed-noconfusion-byte` probes pass with the diagnostic universe bypass.
The subset probe also exercises `noconf` on a subset equality.
The `boxed-level-set-equality` diagnostic accepts its 1,954-declaration
closure. `MRCompare` also explicitly selects the boxed no-confusion layer
and uses ordinary induction/inversion in its list-order proofs, avoiding
both the original Equations list instance and Prop-valued families passed
through Type-valued dependent-elimination interfaces. The focused
`boxed-list-comparison` diagnostic accepts. Full normal
self-checking remains subject to the separately documented universe/template
limitations.

## Propositional max-case proofs

`MRMaxCase.v` proves `positive_max_case_strong` directly in Prop, using
`Pos.max_spec` and propositional equality elimination. `MRArith` exports it
and registers the source/target pair for quotation. No installed library is
changed and the proof is closed under the global context.

Both quoters recognize applications of `Pos.max_case_strong` after its
predicate argument is supplied. Only a Prop-valued predicate selects the
replacement. The candidate is checked by Rocq's kernel, its type must be
convertible to the original proposition, and the replacement declaration
must be transparent and monomorphic. This reconstructs a proof of the same
statement; it does not assert that the two proof bodies are convertible.
The local proof is emitted with its body and dependencies and checked normally.
Type-valued predicates and applications missing the predicate are unchanged.

Main-quoter tests cover full/partial proof applications, unchanged data uses,
replacement-body inclusion, and export roundtrip. Arena tests refuse an
ill-typed target, a well-typed proof of the wrong proposition, an opaque
target, and a self-referential registration. The `positive-max-case` normal
probe still rejects earlier at `le`, an independent universe/template boundary;
the temporary universe-bypassed `max_var_nformulae_mono_aux` probe accepts.

## Sort specialization

The arena quoter duplicates a sort-polymorphic declaration for each concrete
quality vector reached by quotation. `__sort_P`, `__sort_S`, and `__sort_T`
encode `Prop`, `SProp`, and `Type`; names are checked against existing and
already generated declarations. Copies share universe-level polymorphism,
so different universe instances of the same quality vector reuse a copy.
Definition bodies, including opaque proofs, are specialized along with their
types. Inductive copies specialize constructor and projection metadata,
relevance, and elimination permissions; references in constructors, matches,
and projections select the same copy. Quality elimination constraints are
checked before removing quality binders. Unresolved qualities cause refusal.

An explicitly requested polymorphic root has no caller choosing its sorts,
so the adapter enumerates all constraint-satisfying concrete quality vectors.
It does not silently omit instances incompatible with the selected target
sort discipline. Consequently, a root requiring both `Prop` and `SProp`
instances may still be rejected by either target mode. Concrete dependencies
using `Prop`/`Type` or `SProp`/`Type` are tested separately. Template universe
polymorphism remains a different translation problem.

Run the adapter regressions with a freshly built plugin:

```sh
python3 tools/lean-arena-pipeline/test-sort-specialization.py \
  --plugin-lib /path/to/plugin/_build/install/default/lib
```

They cover multiple quality vectors, universe-level reuse, name collisions,
opaque definitions, mutual inductives, matches, recursive functions,
primitive projections, computation equalities, and constrained root selection.
The runner also checks the recursive-alias fixture described above.
The equality fixture uses an explicitly universe-polymorphic inductive to
avoid the separate template-polymorphism limitation.

## Historical annotated-checker comparisons

The following comparison tooling and measurements apply to older snapshots.
The current checker uses direct split conversion and does not install the
annotation-recovery conversion hook. `ROCQ4ALL_CONVERSION`,
`ROCQ4ALL_CONVERSION_LOG`, and `ROCQ4ALL_PARTIAL_TIMEOUT` no longer select a
backend. Run the historical comparison scripts only with their matching source
snapshots. The hook source and its extraction rewrite have been retired.

### Former two-algorithm setup

The extracted checker elaborates through the conversion hook. Its
one computational conversion call (`TemplateAnnotationSearch.v`) is
rewritten by `extraction/extract.sh` to go through
`plugin/checker/conversion_hook.ml`, which can also run the direct
rocq-partial comparator `isconv_template_split`
(`TemplateConversionTwoContexts.v`) on the Template translation of the same
problem:

| `ROCQ4ALL_CONVERSION` | what decides |
|---|---|
| `partial` (default) | `isconv_template_split`; the view only when it answers `None` or times out |
| `view` | `isconv_term_view` |
| `both` | the view; the partial comparator also runs, and disagreements are counted |

`ROCQ4ALL_PARTIAL_TIMEOUT` bounds one partial run (seconds, default 10),
as an operational cap. The new comparator is proved total on established
well-typed sources under the normalization and injectivity hypotheses in
`TemplateConversionTwoContextsTotal.v`. `ROCQ4ALL_CONVERSION_LOG=FILE` logs
one line per call. After checking, the plugin prints a
`Rocq4All conversion [...]` summary line with call counts and times.

```sh
./compare_conversion.sh both tutorial     # also: partial, view; perf, corner-cases
python3 summarize_conversion.py tutorial both --per-test
./phase_probe.sh perf both 90            # where each test stops (quoting, calls)
```

`compare_conversion.sh` writes `conversion-<suite>-<mode>.tsv`; the
per-test cap is `ROCQ4ALL_TEST_TIMEOUT` (default 600) and the memory cap
`ROCQ4ALL_MEMORY_KB` (default 16 GB). Set `ROCQ4ALL_RESULTS_ROOT` and
`ROCQ4ALL_RUNS_ROOT` to preserve earlier result tables and logs. The new
extraction also exports `infer_template_conversion_split`; the elaborator's
hook uses the assigned-type entry point because the conversion problem
already includes its type and sort. Each summary identifies `backend=split`.

The quoter preserves sharing: each physically shared subterm is quoted once
per declaration (`Shared` in `plugin/src/quoter.ml`), and the universe levels
of a body are collected on the DAG (`universes_of_dag`). Lean exports are
DAGs, and quoting them as trees is exponential.

### Historical split-checker rerun

The extraction is built from `e137ac7a5`. Results and source provenance are
kept in [`results-split-e137ac7a5/`](results-split-e137ac7a5/); its `REPORT.md`
summarizes the rerun. The earlier snapshot and its result tables are retained.

| suite | correct outcomes | change from baseline |
|---|---:|---|
| tutorial | 130 / 141 | unchanged |
| corner-cases | 27 / 27 | unchanged |
| perf | 15 / 30 | same 13 accepted tests; 8 cases now reach the 120 s cap |

Tutorial and corner-cases also ran in `both` mode: 809 conversion calls,
zero disagreements, and no direct `None` or conversion timeouts. Their `partial`
runs made no certified fallback calls. Perf includes three out-of-memory failures
and eight whole-test timeouts; the report identifies their stages. Its resumed
cases ran with four workers, so perf wall times are not a controlled comparison
with the earlier serial baseline.

### Earlier single-context results (snapshot `5e363ba56`)

| suite | conversion calls | view | partial | answers |
|---|---:|---:|---:|---|
| tutorial (93 tests reach Rocq4All) | 536 | 0.379 s | 0.0097 s | all `true`, no disagreement |
| corner-cases (19) | 276 | 0.073 s | 0.0051 s | all `true`, no disagreement |
| perf, `both` (11) | 1486 | 2.04 s | 1.39 s | all `true`, no disagreement |

The partial comparator never answered `None` or timed out on a call that the
view finished. The tutorial verdicts are identical in `view`/`both` and
`partial` modes (130/141 correct). Translating to Template costs about as much
as the partial comparison itself.

### Historical annotated-checker performance at fuel 1,000,000

These measurements describe the retired implementation, not the current direct checker.

The checker's fuel bounds elaboration depth (`infer_template` and the argument
walks), so at the former default of 1000 every term nested more than 1000
deep was "rejected". `run.sh` now defaults to `Rocq4All Fuel 1000000`, which
costs nothing when it is not needed (the tutorial verdicts are unchanged).
It also lifts the stack limit, which the importer overflowed on deep terms.

| perf, 30 tests | `partial` decides | view decides (`both`) |
|---|---:|---:|
| accepted | 13 | 9 |
| timed out at 120 s | 0 | 2 |

The tests the view loses are `args-before-unfold`, `beta-ladder`,
`church-numerals` and `unroll-versus-evaluate`. With the partial comparator
deciding, each is accepted in 1 to 9 s; with the view, each runs out of memory
or times out. On `folded-constant-first/last` the view takes 63–66 s and the
partial comparator 5 s.

The other perf tests stop as follows (the same in both modes):

- **Rejected by Rocq4All.** `let-fold`, `magma-list-pair-n7` and
  `magma-list-pair-n21` fail on `PProd_inst1 (α : SProp) (β : Type@{v}) :
  Type@{v}` (`ROCQ4ALL_BISECT=1` names the first failing declaration). The
  specification's constructor universe bound uses `leq_sort`, which compares
  `Type` universes but does not admit an `SProp` field below a `Type` sort.
  Constructor contexts record a separate sort for each field. The tutorial's
  `076_sortElimPropRec`, `123_accRecType` and `124_accRecReduction` have a
  different cause: large elimination of singleton propositions with data
  fields determined by their indices is rejected by `check_ind_sorts`.
- **Stopped by the Lean import.** `grind-ring-5`, `magma-list-deep-*` and
  `magma-string-*` fail on `UInt32.toBitVec`, where Rocq does not identify
  `Fin UInt32_size` with `BitVec 32`. The unmodified importer fails the same
  way. `app-lam` and `fueled-chain` exhaust 16 GB while Rocq's kernel
  typechecks the DAG.
- **Both comparators blocked.** `proj-cheap-struct` and `proj-stuck-struct`
  block in the same conversion in both algorithms: the partial run does not
  finish in 100 s and the view runs out of memory.
- **Unexplained.** `shared-subterm`, `irrelevance-refutes` and
  `proj-lazy-struct` still end without a verdict and have not been examined.

The remaining tutorial false rejections, `055_reduceCtorParam.mk`,
`119_reduceCtorParamRefl.mk` and `120_reduceCtorParamRefl2.mk`, fail on an
inductive whose constructor argument is positive only after unfolding a
constant (`constType`).

## Things to know

- **Extraction needed a patched plugin.** In this Rocq master, `prod` is
  template polymorphic, and OCaml extraction refuses any instance of it at
  `Prop` (`True * True`), which the checker uses throughout; only Haskell
  extraction is allowed to handle them (`polyprop`). The patch enables the
  same handling for OCaml: such a pair is erased to `__`. The patched plugin
  is built at the same relative path with the same flags as the switch's, so
  its unchanged modules are binary identical and `rocq-equations` still links
  against it.
- **Rejections usually come from Rocq, not Rocq4All.** `Lean Import` adds each
  declaration through the Rocq kernel, which rejects ill-typed ones before
  Rocq4All sees them, and Rocq has no way to add a declaration unchecked. So on
  `outcome: reject` tests the arena measures the importer and Rocq's kernel;
  the `verdict:` line in the log says which. Rocq4All decides every accepted
  test, and the reject tests Rocq wrongly accepts (for instance
  `089_projProp6` per `rocq-lean-arena/docs/tutorial-gaps.md`).
- **Impredicative `Prop` is rejected by the checker.** Rocq4All targets Lean,
  whose `Prop` `rocq-lean-import` translates to `SProp`; Rocq-side `Prop`
  declarations (`Axiom A : Prop`, the `_ind` schemes) are rejected, in Rocq
  (`vm_compute`) and in the extraction alike.
- **Historical bounded verdicts.** The retired annotated checker reported
  exhaustion as rejection. The direct checker has no algorithmic budget.
- The executable uses `accept_all_guard` with
  `direct_unguarded_template_guard`: recursive-block shape is checked, but
  termination and productivity are not.
- Sort polymorphic universes cannot be quoted; such inputs are declined.

## Results on `tutorial`

The [current failure analysis](results-split-e137ac7a5/TUTORIAL_FAILURES.md)
locates the eight failures outside positivity, with fresh rerun logs and
diagnostic examples. Three concern indexed singleton elimination, three
stop at Rocq's missing eta for types with no fields, one loses a projection
restriction during import, and one reflects a different singleton reduction
rule.

The arena clone is at `315f24d`, the revision arena.lean-lang.org shows (141
tests, generated with Lean v4.34.1). The earlier run on the 133 tests of
`4ce4d51`, the revision `rocq-lean-arena` pins, gave 116 correct; its results
are kept in `lean-kernel-arena/_results.4ce4d51`.

Run 7 (`runs7/`, `run-tutorial7.log`): **130 correct, 11 incorrect.**

| outcome | stage | count |
| --- | --- | --- |
| correct | accepted by Rocq4All | 85 |
| correct | rejected by the importer or Rocq's kernel | 32 |
| correct | rejected by the NDJSON converter (no verdict line) | 13 |
| incorrect | rejected by Rocq4All (good test) | 6: `055`, `076`, `119`, `120`, `123`, `124` |
| incorrect | accepted by Rocq4All (bad test) | 2: `094_projProp6` (importer, below), `100_ruleKbad` (expected divergence, below) |
| incorrect | rejected by the importer or Rocq's kernel (good test) | 3: `075_typeSingletonRecReduction`, `108_unitEta1`, `109_unitEta2` |

Run 6, before `Nat` was declared at `Set+1`, gave 129 correct; it rejected
`103_natLitEq`.
Run 5, before matches on records were quoted with projections, gave 124
correct; it rejected the `PUnit` family (`042`, `068`, `089`, `091`, `110`)
and, for the same reason, `094_projProp6`.

Every new reject test of `315f24d` (`nonTypeAxiom`, `selfProof`, `ruleKAcc`,
`indexedUnitEta`, `indexedStructEta`, the duplicate-name tests,
`misnamed_rec_user`, `falseFromUnsafe`, `falseFromPartial`) is rejected
before Rocq4All runs, by the converter or by Rocq, so none of them exercises
the checker.

**Expected divergence: `100_ruleKbad`.** Rocq4All's singleton guard
transports along the motive, as Rocq's definitional UIP does
(rocq-prover/rocq#22150): a match on a proof of a singleton family reduces
when the motive applied to the stored indices is convertible to the motive
applied to the constructor's indices. Lean's rule K asks instead that the
indices themselves be convertible. With the constant motive of `ruleKbad`
(`Eq.rec (motive := fun _ _ => Bool) a h = a` for `h : true = false`) both
motive applications are `Bool`, so Rocq4All reduces and accepts where Lean
rejects. This is the intended rule, kept deliberately: the arena counts the
test incorrect, but it is not a checker bug.

**Importer gap: `094_projProp6`.** Lean forbids any projection out of a
proposition that comes after a dependent data field. `rocq-lean-import`
declares such a structure as an ordinary inductive (it has relevant fields,
so it cannot be a primitive record in `SProp`) and translates the projection
to a `match` into `SProp`, which is legal in Rocq and in Rocq4All alike:
`fun x => match x with PropStructure_mk _ _ _ _ _ f => f end`. The check is
lost in translation before any checker sees the term; Rocq accepts it too
(`rocq-lean-arena/docs/tutorial-gaps.md`). Run 5 rejected it only because
the environment also contained the `PUnit` recursor below.

**Matches on records.** Rocq4All gives eta to a type with one constructor,
no indices and a projection for each field, which includes a structure with
no fields such as `PUnit`, and forbids matching on it. Rocq's recursor
builder already writes a match on a primitive record with projections
(`Inductiveops.make_case_or_project`, the compatibility layer), but Rocq has
no primitive record without fields, so the importer must keep the match for
`PUnit`, which Rocq's kernel needs. The quoter
(`plugin/src/quoter.ml`, `eta_record_projections`) therefore applies the same
rewrite when it hands a term to Rocq4All: such a match is quoted as its
branch, each field replaced by the projection of the scrutinee and each let
by its body. For `PUnit` this is the branch alone, which Rocq4All types
through unit eta.

**`Nat` and universes.** The importer reads Lean's `Sort (n+1)` as
`Type@{Set+n+1}`, naming a global level `Lean.Set+1.0` for `Set+1`, and leaves
the gap to Rocq's cumulativity. `Nat` is the one type it does not import: its
`Lean.v` predeclares it for literals, and Rocq lowered that declaration to
`Set`. A term such as `eq@{Lean.Set+1.0} Nat …` was therefore well typed only
up to cumulativity, which Rocq4All, like Lean, does not have. `Lean.v` now
declares `Nat : Type@{lean_set1}` with `Set < lean_set1`, the importer adopts
that universe as its `Set+1` level (`predeclared_set1` in
`rocq-lean-import/src/lean.ml`), and the quoter decodes it as `Set+1`
(`plugin/src/ast_quoter.ml`). Both repositories' changes are local to this
folder.

The checker answers `None` without a reason, so a rejection's cause has to be
found by hand. `./debug_case.sh NNN_name` reruns one case and keeps its files.

## Importer patches

`rocq-lean-import/` is upstream `master` (`2d28bbe`) plus four commits on the
local branch `rocq4all-arena`, exported to `patches/rocq-lean-import/`:

1. **Nat at Lean's `Set+1`** (see "Nat and universes" above).
2. **Shared subterms translated once**, backported from
   [theostos/rocq-lean-import](https://github.com/theostos/rocq-lean-import)
   `8816ac7` (branch `importer/survey-mode`). Each declaration caches the
   translation of every physically shared Lean subterm, keyed on the part of
   the context its loose variables reach. `fueled-chain` now imports (70 s,
   11 GB, then Rocq4All rejects it in 0.02 s), where it previously exhausted
   16 GB; `app-lam` still times out inside Rocq's own typechecking.
3. **`UInt32` on `BitVec`**, the kernel-independent part of `20a53ab` from the
   same branch: `BitVec`, `UInt32.ofBitVec`, `UInt32.toNat`,
   `UInt32.isValidChar`, predeclared `Nat.add/mul/pow/pred/sub`, and
   `String.ofList` when `String.mk` is absent. This removes the
   `Fin UInt32_size` vs `BitVec 32` error, but `grind-ring-5` and the
   `magma-*` tests then time out in the import at `Char.ofNatAux` /
   `isValidChar_UInt32`, presumably because their proofs need literal
   arithmetic up to `2^32` (not confirmed). That branch evaluates such
   arithmetic with `kernel.peano_nat_*` registrations, which
   need a patched Rocq kernel that `rocq-dev` does not have; they are left
   out.
4. **Projections out of propositions**: as in the Lean kernel, a projection out
   of a structure in `Prop` must be a proof field, and no earlier data field
   may occur in the type of a later field. This rejects `094_projProp6`, which
   the Rocq kernel would otherwise accept once translated to SProp.

With all three, the tutorial verdicts are unchanged (130/141, same 11
incorrect tests).
