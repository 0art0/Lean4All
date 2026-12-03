# CSLib checking on top of `fully-annotated-syntax`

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

## Full CSLib benchmark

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

## Build and run

Run these commands from the repository root with the Rocq switch described
in the [build instructions](../../README.md#building).

```sh
./configure.sh local
make -j 4 pipeline
out=$(mktemp -d)
FAST_CHECKER_CARRY_INDEX=1 FAST_CHECKER_LN_INFERENCE=1 FAST_CHECKER_LN_CUMUL=1 \
  prototype/fast-checker/build.sh "$out"
ulimit -s unlimited
OCAMLRUNPARAM=o=120 /usr/bin/time -v \
  "$out/fast_checker" --lean --template-first INPUT.ndjson
```

The build script copies the rewritten extraction and replaces the ordinary LN
constant worker in the copy. A build with LN inference disabled also supports
`fast_checker --incremental --ln --lean INPUT.ndjson`.

Use `fast_checker --template-first --lean INPUT.ndjson` to translate the
complete Lean export before checking. This mode builds the same translation
and annotation skeletons, releases the input and translator state before
replay, and uses the LN declaration worker with the final universe environment
and retroknowledge. Checked opaque bodies are sealed under the same
retroknowledge condition as in incremental LN mode. Phase checkpoints report
elapsed time and declaration counts. This mode returns a verdict without a
serialized environment.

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
