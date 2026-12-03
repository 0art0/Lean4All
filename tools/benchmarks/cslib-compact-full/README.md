# Compact-parser CSLib benchmark

The [results and optimization notes](../../../prototype/fast-checker/README.md#full-cslib-run-with-the-compact-parser)
cover the Dec 3, 2026 run. The checker uses the published compact importer and
native LN replay. The full run used eager annotations and the existing term
interner.

## Reproduce the run and reports

Build the [native checker](../../../prototype/fast-checker/README.md#build-and-run)
with all three native flags. Run these commands from the repository root with
the paths for your checkout and the pinned export. Sampling requires Linux
x86-64, a C compiler, and an unstripped checker. The reports require Python
3.11+ and GNU binutils.

```sh
tools=tools/benchmarks/cslib-compact-full
ulimit -s unlimited
python3 "$tools/run.py" --sample "$checker" "$input" "$run"
python3 "$tools/compare.py" "$baseline" "$run" > "$run/comparison.txt"
python3 "$tools/profile_run.py" "$run" > "$run/profile.txt"
python3 "$tools/profile_run.py" "$run" --replay-cases > "$run/replay-cases.txt"
python3 "$tools/source-window.py" "$input" 250001 260000 > "$run/slow-window.tsv"
```

The runner creates a new run directory. It records binary and export hashes,
the verdict and exit status, phase checkpoints, ordered progress, native
worker timers, GNU time statistics, and RSS samples at 20s intervals. The
comparator requires two completed `ACCEPT` runs and checks the ordered
declaration names, kinds, and input digest. The sampler records leaf instruction pointers
at 10 ms CPU intervals. It attributes time to phases, source intervals,
and slow replay events. OCaml page-table lookup appears in work such as
hashing and comparison as well as in GC.

The original full runs are under these shared-workspace paths:

- Compact parser and reports: `/home/rocq4lean/artifacts/cslib-compact-full.NCNK4U`
- Baseline: `/home/rocq4lean/artifacts/cslib-ln-cumul-full.E1VhtR`
- Pinned export: `/home/rocq4lean/cslib-downstream-data/b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada/cslib.ndjson`

## Annotation shortcut for review

[annotation-shortcut.patch](annotation-shortcut.patch) is the measured prototype
against generated `pipeline/_build` sources from `3185c3939`. Review or apply
it in a copy of the extraction with `patch -p1`. Rebuild the extracted archive
and link a native checker before running it. The original prototype build,
scripts, environment comparisons, and native logs are in
`/home/rocq4lean/artifacts/efficient-cslib-annotation.6Wkroi`.

The prototype uses a spare AST metadata bit for annotation-invariant
applications. Review the extent of the identity predicate against
`step_annotate`, `amemo`, and the mutual-inductive annotation override.
Also check the metadata mask and preservation of exact interning. The
prefix A/B used `CSLIB_MARK_ANNOTATION=1` in both arms and enabled
`CSLIB_SKIP_ANNOTATION=1` only in the treatment. Use the same settings for
a full-export comparison so both arms construct the same metadata.

The separate whole-theorem fusion experiment increased elapsed time from
444.6s to 518.4s on 60,000 sources with matching raw and checked environments.
Its prototype and parity logs are in
`/home/rocq4lean/artifacts/efficient-cslib-whole-theorem.9WibBk`.

## Binder relevance without full type inference

[relevance-shortcut.patch](relevance-shortcut.patch) adds an experimental
sort-family query to the extracted translator. Apply it after the annotation
shortcut and rebuild the archive and checker as above. The existing
`annotate_name` infers the full type of a binder domain, reduces it to a sort,
and discards everything except whether the sort is `SProp`. For relevance,
a product inherits that answer from its codomain. A variable, constant, or
inductive application can also answer directly when its signature has exactly
enough syntactic products and ends in a literal sort. Argument substitution,
lifting, and universe instantiation preserve that head and sort family.
Other shapes still use the original inference. Rocq's
`get_sort_quality_or_set_of` in `pretyping/retyping.ml` uses the same
codomain-first principle.

Run both arms with `CSLIB_MARK_ANNOTATION=1 CSLIB_SKIP_ANNOTATION=1`.
Use `CSLIB_RELEVANCE=fast` for treatment, leave it unset for control, and set
`CSLIB_RELEVANCE_STATS=1` to count hits and fallbacks. `CSLIB_RELEVANCE=verify`
also invokes the original routine on each hit and checks agreement.

| Sources | Original relevance | Shortcut | Shortcut hits |
|---|---:|---:|---:|
| 10,000 | 12.786s | 11.810s | 285,526 of 286,240 |
| 30,817 | 69.793s | 62.564s | 1,360,328 of 1,362,892 |

These are import-only translation timings with `OCAMLRUNPARAM=o=120`.
Both pairs produced structurally identical translated environments. On the
larger prefix, minor allocation dropped from 9.05 to 7.21 billion words.
Verification runs on both prefixes agreed with the original sort query on
every hit. The 182 incremental and 10 compact-parser differential cases passed.

The strict native replay comparison on 30,817 sources used the same binary,
with carried indexing, native LN inference, and native LN cumulativity.

| Metric | Original relevance | Shortcut |
|---|---:|---:|
| Translation | 71.224s | 63.233s |
| Total wall time | 158.08s | 145.39s |
| Peak RSS | 1,694,864 KiB | 1,456,916 KiB |

Both runs accepted the same 58,286 declarations in order, and all 56,637
ordinary constants used the native worker with zero fallbacks. Replay time
and peak RSS also differed in this pair. Repeat the run before attributing
those changes to the shortcut.

An additional 10,000-source trial used the same query for ordinary constant
declarations and reused the successful theorem sort check when assigning
declaration relevance. That trial reduced translation from 11.777s to
11.443s relative to the binder shortcut alone, with structural parity.

The prototype computes relevance for terms that the checker subsequently
validates. It can skip a diagnostic the translator would otherwise emit
while inspecting a malformed product domain. [RelevanceSketch.v](RelevanceSketch.v)
proves that products inherit the `SProp` test from the codomain and that
lifting, substitution, and universe instantiation preserve a syntactic
signature's answer. Connecting those facts to the translation contract and
settling diagnostic behavior are open. Code and logs are in
`/home/rocq4lean/artifacts/efficient-cslib-relevance.B4ttAC`.
