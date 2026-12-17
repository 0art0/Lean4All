# Fast checker

Lean inputs use the same structural recursion guard as the extracted
`pipeline/checker.exe`. The detected dialect selects the guard, including
when `--lean` is omitted. No guard flag is needed. The guard checks direct
descent as well as constructor cases and recognized list callbacks. The
additional nested cases still need a general typing certificate.
Rocq exports retain the self-checker's shape-only guard.

The [single-worker benchmarks](../../tools/benchmarks/unified-fast-20261217/README.md)
record timings, declaration counts and checksums for CSLib, Mathlib and
GRH using the same [fast executable](#build-and-run).

Set `FAST_CHECKER_TESTS=1` when running `build.sh` to check that the
executable accepts a decreasing Nat recursor and rejects one which calls
itself on the original successor. The suite also checks a nested export.

## Implementation

- **Template-first replay.** `pipeline/checker.exe --lean --template-first`
  validates and translates the complete Lean export before checking declarations.
  Translation reuses one program and its annotation skeletons. Replay uses the
  final universe environment and retroknowledge, seals checked opaque bodies,
  and emits a verdict and phase timings.
- **Compact Lean importer.** Template-first parsing reads a private buffered
  snapshot and stores dense expression IDs and their DAG skeletons in paged
  arrays. Sparse IDs use a hash table. Common exporter records have a
  specialized scanner. Other records use the extracted JSON decoder.
- **Inductive checking.** A staged inductive reuses the already checked
  environment. Staged lookups account for pending signatures and local
  extensions. Nested positivity uses indexed, binary declaration ranks and
  prepares its universe model on demand.
- **Optional native checker.** A separate build adds a native locally nameless
  (LN) worker for ordinary constants, a carried declaration index, and optional
  LN inference and cumulativity for judgments used by inductive checking and Nat
  registration. The experimental native worker and carried index have no
  correctness proof.

## Full CSLib benchmark before compact parsing

The Dec 3, 2026 run completed in **1h 39m 50s**, a **3.64× speedup** over the
preceding Template-first native-checker run. Both runs used
`OCAMLRUNPARAM=o=120` and the same CSLib export
(`b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada`). Both returned `ACCEPT`
and checked all **539,647 declarations** in the same order, translated from
**409,596 source records**. All **533,103 ordinary constants** used the fast
path, with zero fallbacks in either run.

| Phase | Previous full run | Dec 3 run | Reduction |
|---|---:|---:|---:|
| Parsing | 19m 46.2s | 19m 43.2s | 0.3% |
| Translation | 45m 43.2s | 44m 06.9s | 3.5% |
| Replay | 4h 57m 49.8s | 36m 00.3s | 87.9% |
| **Wall time** | **6h 03m 19s** | **1h 39m 50s** | **72.5%** |
| Peak RSS | 19.93 GiB | 19.89 GiB | 0.2% |

The 6,540 inductive blocks fell from **13,217.9s to 8.1s** combined, accounting
for about **84% of wall time saved**. Ordinary constant checks fell from
**4,646.1s to 2,135.7s** combined, and now dominate replay. Parsing and
translation together account for about **64%** of elapsed time.

Inductive blocks taking longer than one second dropped from 2,324 to zero.
For ordinary constants, the median stayed near 0.85 ms and the 99th
percentile fell from 290 ms to 45 ms. One outlier went the other way:
`LinearPMap.coe_smul` (`@0`) took 44.3s, up from 10ms.

A separate A/B test over the same 58,286-declaration prefix reduced inductive
time from **210.1s to 9.0s** by reusing the checked environment in staged
checks. The full-run comparison measures the combined effect of that change,
the other inductive optimizations, the carried index, and the LN hooks. The
reported runs used snapshots based on `4542ae5d0`. The compact importer and
the update to the base branch came after the measured runs.

## Compact parser benchmark

On a prefix with 30,817 source declarations, the compact importer cut parsing
from **65.5s to 7.2s** with `OCAMLRUNPARAM=o=120`. Both importers produced
structurally identical environments with 58,286 translated declarations.
Peak RSS for parsing and translation was about 2.24 GiB in each run.

A separate parse-only probe processed the full 2.56 GB export in **106.3s**
and recovered all 409,596 source declarations, with **5.99 GiB** peak RSS.
The probe ended after parsing and post-parse garbage collection.

## Full CSLib run with the compact parser

The compact-parser build completed the full export in **1h 10m 51s**, saving
**28m 59s (29.0%)** against the 1h 39m 50s run above. Both returned `ACCEPT`
and checked all **539,647 declarations** in the same order, including **533,103**
ordinary constants on the native path with zero fallbacks. The ordered name
SHA-256 was `13029a8f4258014cb6b05e9ba573e6eed0d2d0d1370e29565c073587dc14b77e`.

| Phase | Before compact parsing | Compact-parser build | Reduction |
|---|---:|---:|---:|
| Parsing | 1,183.181s | 101.643s | 91.4% |
| Translation and replay preparation | 2,646.945s | 2,425.043s | 8.4% |
| Replay | 2,160.337s | 1,724.724s | 20.2% |
| Wall time | 5,990s | 4,251s | 29.0% |
| Peak RSS | 19.894 GiB | 19.896 GiB | |

Both runs used `--lean --template-first`, `OCAMLRUNPARAM=o=120`, all three
native flags below, and export SHA-256
`8a259f93afcf27f4f6e2d970cdd3f2399b04cb465d7fd50f9ada91ace1daa97f`.
The profiled checker was built from `3185c3939` on upstream `f0a9f7358`. The
archive used an older upstream base and extraction and had no CPU sampler.
Parsing accounts for 62% of the measured wall-time reduction. Translation and
replay timings compare the complete builds.

### Profile of the compact-parser run

- **Translation takes 57% of wall time.** Two intervals, sources
  250,001–260,000 and 340,001–350,000, took 316s and 373s and together account
  for 28% of translation. Their leaf samples highlight structural comparison
  and generic hashing, respectively. Per-source timing and caller attribution
  are needed to identify the responsible operations.
- **Skipping annotation for invariant subtrees is the strongest measured
  translation candidate.** On 30,817 sources it reduced translation from
  88.1s to 68.5s and total time from 174.1s to 150.7s at essentially unchanged
  peak RSS. Import-only environments and ordered replay matched. The
  [experimental extraction patch](../../tools/benchmarks/cslib-compact-full/annotation-shortcut.patch)
  marks canonical applications whose children are annotation-invariant and
  returns them early in the annotator. Context-sensitive terms, including
  encoded projections, still use the ordinary annotation path. The full
  run below includes this shortcut. Its Rocq proof remains open.
- **Binder relevance can use a sort-family query.** With the annotation
  shortcut enabled in both arms, this reduced translation from 69.8s to
  62.6s on 30,817 sources and produced a structurally identical environment.
  The query follows a product's codomain or a reference's signature and
  falls back to full inference when it cannot decide.
  [Experiment and proof sketch](../../tools/benchmarks/cslib-compact-full/README.md#binder-relevance-without-full-type-inference)
- **Replay costs are spread across ordinary constants.** The native worker's
  timers account for 1,676.6s of the 1,724.7s replay. The slowest 100 checks
  account for 12.8% of logged check time. Hash-table operations, structural
  hashing and comparison, and weak interning recur in the samples. The
  34.3s logged for `List.reverse_attach` coincided with heap compaction.

The [benchmark tools](../../tools/benchmarks/cslib-compact-full/README.md)
document the reproduction commands, archived artifacts, and the annotation
prototype's control and treatment.

## Full CSLib run with subtree shortcuts

The Dec 4 run finished in **41m 33s**, with **12m 28s** in translation,
**27m 32s** in replay, and **17.33 GiB** peak RSS. It accepted the same
539,647 ordered declarations. The build used the compact parser, sort-family
query, annotation and transform shortcuts, reference weak interning, and
the bounded native replay memo. The [benchmark build](../../tools/benchmarks/cslib-compact-full/README.md#build-and-run)
used for current Mathlib and CSLib runs includes those shortcuts.

- [Historical comparison](../../tools/benchmarks/cslib-compact-full/README.md#full-run-with-subtree-shortcuts)
- [Proof handoff](../../tools/benchmarks/cslib-compact-full/PROOF-HANDOFF.md)

## Full CSLib runs with translation indices and compact memos

The candidate translated the full export in **10m 19s to 10m 57s** across two
runs, down from **12m 28s** in the archived control and **15m 23s** in the
fresh control. Both candidate runs accepted all **539,647 declarations**
in the same order, with zero native checker fallbacks and **17.32 GiB**
peak RSS. Wall time was **40m 39s** and **47m 24s**. Replay accounted for
most of that variation between runs of the same candidate binary.

The [benchmark guide](../../tools/benchmarks/cslib-compact-full/README.md#full-runs-with-translation-indices-and-compact-memos)
describes the historical configurations and both control comparisons.

A separate experiment stored [integer memo keys](../../tools/benchmarks/cslib-compact-full/README.md#integer-memo-keys)
when stamps are assigned. It cut translation from 86.8s to 74.9s on
60,000 CSLib source records, with structurally identical output. The
full-export timing above predates this change.

## Build and run

Run these commands from the repository root with the Rocq switch described
in the [build instructions](../../README.md#building).

```sh
./configure.sh local
make -j 4 fast-checker
ulimit -s unlimited
OCAMLRUNPARAM=o=120 /usr/bin/time -v \
  pipeline/fast_checker.exe --lean --template-first INPUT.ndjson
```

This target enables native LN inference, cumulativity and the carried
declaration index. It runs the cache, GCD, typed eta, hidden arity and
structural guard tests before installing the executable. Use this same
command for CSLib, Mathlib and GRH. The executable requires Template-first
mode and returns a verdict without a serialized environment. Phase
checkpoints report elapsed time and declaration counts. A custom build
with LN inference disabled also supports incremental replay.

The translator exposes abbreviated index telescopes and adds a checked
identity declaration for each exposed arity. Its type and body require
checking the original and exposed domains for convertibility. The native
build preserves expression sharing through projections, local definitions,
casts and universe substitution. Annotation reuse accounts for the types
and bodies of transitively referenced locals. Unsupported dependency sets
use the full context.

For matching abbreviations the worker checks whether one unfolding already
gives identical terms. When comparing applied projections, it tries argument
congruence first if the receivers and parameters are identical and the
operands have matching heads. This affects comparison order only.
The native optimizations and the general nested guard typing condition
still lack an end-to-end correctness proof.

Use the same native build with `--rocq --prop --template-first INPUT.ndjson`
for a rocq4all export in Prop mode. Use `--sprop` for an SProp export.
The Rocq parser prepares the complete Template environment directly. Replay
uses the same LN declaration worker, native inference and cumulativity hooks,
and carried checked-prefix index as Lean. Parsing and replay have separate
checkpoints. The `translated` checkpoint marks the replay boundary for both
dialects.

For Rocq exports that require the encoded checker fallback, build with
`FAST_CHECKER_CARRY_INDEX=1` and leave `FAST_CHECKER_LN_INFERENCE` and
`FAST_CHECKER_LN_CUMUL` unset. This keeps the native constant worker and the
carried index and enables the encoded checker fallback for constants the
native worker cannot check.

Set `FAST_CHECKER_CARRY_INDEX=1` when invoking `build.sh` to test a carried
name and positivity-rank index in Template-first replay. Each accepted
declaration extends one native hash table. Temporary extensions of the
current checked prefix use the entries they prepend and then the table.
Other prefixes use the existing extracted indexes. This option patches only
the copied extraction and has no correctness proof. It reports direct,
temporary-prefix and fallback lookup counts at the end of replay.

Set `FAST_CHECKER_LN_INFERENCE=1` when invoking `build.sh` to test strict LN
inference in `--template-first` mode. The copied extraction routes arity,
field, index, constructor-type and Nat-registration inference through LN.
Template conversion, structural, positivity, universe and primitive
declaration checks retain their existing workers. The experiment opens
Template contexts into typed LN variables and reuses inference answers
within a declaration and one typing configuration. Reentrant Nat
registration uses a separate LN arena. Both arenas clear at scope exit.
The executable reports bridge requests and inference cache hits and misses.
A failed native judgment rejects and an unsupported operation declines,
with no fallback to a backup checker.

Add `FAST_CHECKER_LN_CUMUL=1` to route the copied extraction's
`direct_check` comparisons through native LN cumulativity too. This covers
checks of local definitions, dependent arguments and constructor indices,
as well as Nat registration. The comparison shares the active inference
arena when the declaration prefix and universe model match. The existing
inductive worker still checks the structure of the block, performs
positivity and variance checks, and exposes heads where necessary.

The experimental worker has no global reduction fuel or arena cap. It uses
declaration-local LN caches, the upstream checked views, registered Nat
arithmetic shortcuts, and checks typed native strings against their canonical
expansion before lowering them to it. The default build uses the upstream
encoded LN worker after a failed or unsupported fast attempt, and the
upstream inductive and registered primitive workers. The experimental
worker has no correctness proof.

`ROCQ4ALL_PROGRESS_FILE` enables per-declaration JSONL progress.
`ROCQ4ALL_FAST_LOG` records outcomes and fast and fallback times for
ordinary constants. Neither setting changes the checking result.
