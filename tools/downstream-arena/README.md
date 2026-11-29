# Downstream Lean arena

This runner uses the coordinated source and Lean toolchain in
[`../lean-template-import/cslib-source.json`](../lean-template-import/cslib-source.json).
It builds/exports actual proof bodies and runs the current extracted checker;
there is no accessibility axiom or proof-erasing compatibility mode. The legacy
`tools/lean-arena-pipeline` integration is separate and remains available.

Requirements: POSIX/Linux, Python 3.10+, Git, Elan on `PATH`, enough storage for the
coordinated Lake artifacts, and a built `pipeline/checker.exe`. No Python packages
are required. `prepare` reuses `prepare_cslib.py` and its checked-in package
selection, package overrides, artifact-cache configuration and irreducibility
patch. It never switches to an unpinned downstream master.

From the Rocq4All repository root:

```sh
python3 tools/downstream-arena/arena.py prepare /data/downstream \
  --storage /data/downstream-storage --cache --build

# Start with a small, genuine proof closure, including raw replay with per-declaration deadlines.
python3 tools/downstream-arena/arena.py suite --checkout /data/downstream \
  --results /data/arena-results --case fixpoint-equation

# Reuse one cached full export for a prefix or a full check.
python3 tools/downstream-arena/arena.py suite --checkout /data/downstream \
  --results /data/arena-results --case cslib-1000
python3 tools/downstream-arena/arena.py suite --checkout /data/downstream \
  --results /data/arena-results --case cslib-full
```

The default suite also contains `matrix-universes`. Omit `--case` to run every
case, or repeat it to select several. Each target declaration check has a **180-second budget**, reset for every
declaration, with **no global timeout**. A timeout is a failed run, **not** a
checker rejection or acceptance. Use `--definition-timeout` to change that
budget. `--timeout` is an optional overall limit; it is unset by default. `--memory-gib`
defaults to 24 and limits each child process's address space. The runner raises
its child's stack soft limit to the existing hard limit.

An already-prepared checkout can use `--exporter /path/to/rocq4all-exporter`;
`prepare --storage ... --build` records this location automatically. `ELAN_HOME`
and `LAKE_CACHE_DIR` are respected, so a shared artifact cache can avoid duplicate
downloads. Lean/Lake use eight threads by default; set `LEAN_NUM_THREADS` to override.
Preparation/export failures retain logs and do not publish a partial
export. The source checkout, tracked package overrides and pinned toolchain must
match. Export caching includes the revision, module, requested declarations and
patched exporter hashes; cached bytes are hash-verified before reuse.

## Existing inputs and individual exports

```sh
python3 tools/downstream-arena/arena.py export --checkout /data/downstream \
  --module Cslib --declaration WellFounded.fixF_eq \
  --results /data/arena-results --output /data/fixF_eq.ndjson

python3 tools/downstream-arena/arena.py run /data/cslib.ndjson \
  --prefix 1000 --replay --results /data/arena-results
python3 tools/downstream-arena/arena.py run /data/cslib.ndjson \
  --definition-timeout 180 --results /data/arena-results
```

`--prefix` counts **source declaration records**, which may translate into a
different number of checked target declarations. Source input bytes are never
modified. Exported artifacts are stored once; the `export` command creates a
symlink and metadata beside the requested output and refuses to overwrite it.
`--replay` writes the accepted environment and checks it through the kernel-equivalent incremental raw
checker, also with per-declaration deadlines. Without `--replay` or `--checked-output`, no checked-output file is
requested. The current checker still constructs its output internally; this
runner does not remove that serialization cost. Full checked environments can
be much larger than their Lean input.

## Results and live progress

Every run has a unique directory containing `result.json`, stdout/stderr,
`progress.jsonl` heartbeats and `declarations.jsonl` events. Suite results also
include `results.json` and `summary.md`. Receipts record the actual argv, input
SHA-256 and metadata, binary SHA-256, checker revision/dirty state, wall time,
exit/verdict, resource limit, sampled process memory and optional checked-output
hash/replay. A source pin is established by generated export metadata; an
arbitrary existing input is not silently attributed to the default source pin.

The current incremental Lean checker supports optional telemetry through
`ROCQ4ALL_PROGRESS_FILE`, which the runner sets. Each normal prefix extension
emits its actual declaration label, start/completion/rejection, elapsed time and
**checked-prefix length**. A stuck declaration is visible before it finishes.
This counts target declarations, including generated specializations, rather
than source definitions. Registration-triggered full-prefix rebuilds also use the observed declaration
checks. Raw incremental replay is observed as well. Heartbeats continue during
import and final serialization; there is no global wall-clock cap on these phases. Other
checkers without compatible telemetry report the count as unknown and need their
own per-declaration enforcement; the runner cannot infer their boundaries. `completed_attempts`
can include repeated checks and is not a unique-definition count. Memory is a
sampled process high-water mark, not an aggregate or guaranteed peak for all
child processes.

The observer is definitionally the original partial computation in Rocq and has
an exactness lemma. Its extracted wrapper returns precisely the observed result;
it cannot authorize acceptance. Enabling telemetry adds file I/O to the existing
extraction/runtime trust boundary. It is absent when the environment variable is
unset. Progress file errors fail the invocation rather than fabricate a verdict.

To compare checker versions, copy `suite.json` and add named checker entries.
Commands are argument arrays, with `{repository}`, `{input}` and `{output}`
placeholders. An exact `{output}` argument is omitted unless output/replay is
requested. `replay_command` receives the accepted file as `{output}`. No shell
interpolation is performed. The supported verdict protocol is stdout `ACCEPT`/0,
`REJECT`/1, `DECLINED`/2 or `PARSE ERROR`/2; inconsistent exits, signals and errors
are reported separately. Only an expected verdict plus successful requested replay
makes a case pass. Timeout cleanup terminates only the runner's own process group.

## Historical timeout inventory

The [2026-11-23 CSLib timeout inventory](../benchmarks/cslib-timeouts-20261123/README.md)
contains all 64 recorded timeout specializations (22 source declarations), the
original observed/assumed ledgers, source/checker provenance, classification,
representative profile evidence and an original-proof exporter generator. It is
an incomplete conditional collector run, not full-library kernel acceptance.
