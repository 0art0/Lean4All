# CSLib timeout inventory

This directory publishes the historical timeout inventory so another agent can
work from exact original declaration identifiers rather than display names.
It is **not a successful full CSLib check**: the diagnostic collector continued
after installing explicit unchecked assumptions, later reached a separate
`Lean.Elab.InfoTree.rec_4@0` rejection, and ultimately stopped at its memory guard.

- **64 timeout entries, 22 source declarations**. Different `@0`–`@3` suffixes
  are universe/sort specializations and are recorded separately.
- **57 fresh 600-second deadlines, seven seeded prior timeouts**. A seeded
  entry's near-zero duration is its skip/installation cost, not a proof time.
- Input: matched downstream CSLib revision
  `adace974e353c9a5b430b42827969b08a337a675`, Lean
  `nightly-2026-11-17`. The unchanged original full export SHA256 is
  `217ec37c79424b964b6cd8d57f3e8103d9ee5833387ce278cd7bba593aa5bf20`.
- The collector's source revision and the newer profiling revision are distinct;
  both are pinned in `manifest.json`. These observations are historical: a later
  fix must remeasure an original proof and cannot assume that the same timeout
  remains on every newer checker.

Start with [FINDINGS.md](FINDINGS.md), [classification.csv](classification.csv)
or [classification.json](classification.json). The JSON includes representative
source DAG sizes, controls, confidence/caveats and profile metrics. Tree-family
attribution extends representative profiles to siblings; it is not an individual
600-second recheck of all 64 entries. Inclusive/nested context-validation times
must not be summed. The no-native list-count and parity controls are diagnostics,
not proposed removal of validators.

The complete small original ledgers are `timeouts.jsonl` (observed deadlines)
and `assumed-timeouts.jsonl` (canonical original views successfully installed as
unchecked assumptions). Original proof bodies were retained. `configuration.json`,
`assumptions-summary.json` and `result.json` preserve run semantics and failure
receipts. Absolute `/home/...` paths in these archived files describe the original
machine; they are provenance, not bundled source inputs. No large proof dumps,
translated-environment Marshal snapshots or multi-gigabyte corpus are included.
`manifest.json` hashes the archived artifacts.

## Export original proofs for a new investigation

Use `tools/lean-template-import/prepare_cslib.py` and the pinned matched exporter
as described in that tool's README; preserve sibling Lake package overrides.
Generate a Lean driver from the 22 deduplicated original names:

```sh
python3 export_targets.py > /tmp/ExportTimeouts.lean
# In the prepared downstream cslib package, with its patched exporter on LEAN_PATH:
LEAN_ABORT_ON_PANIC=1 lake env lean -j2 --run /tmp/ExportTimeouts.lean > /tmp/Timeouts.ndjson
```

This exports **original proofs**, not the collector's assumed replacement views.
Use a memory-limited process and inspect exporter exit/stderr before checking.
The regular checker can then check the resulting source with
`checker.exe --incremental --lean /tmp/Timeouts.ndjson`. For large groups, use the
per-declaration and memory safeguards in `tools/downstream-arena/arena.py`.
A timeout is not proof rejection; diagnostic imported-dependency body profiles
are not complete dependency-proof validation.

## Subsequent parity and tree measurements

The 2026-11-23 context-prefix/structural-view follow-up in `NATLIT_LOG.md`
records original even/odd helper bodies at23.7s/11.8s and the large
`balance!_eq_balanceₘ` body at25.3s. Those are imported-dependency body benchmarks,
not a new successful full-CSLib replay. Two balanceL controls did not improve;
rotation and link helpers remain unresolved. The archived timeout records remain historical; later follow-ups do not revise
those records.

The 2026-11-24 WHNF-sharing follow-up is recorded separately in
[`whnf-followup.json`](whnf-followup.json). Original operations and balancing
groups, including their dependency proofs, now return ACCEPT. It lists exactly
which prior timeout specializations were checked, without changing historical
ledgers or claiming a full-CSLib result. The optimization shares only original
successful head observations inside a fixed execution body; it does not cache
inferred types or conversion answers.
