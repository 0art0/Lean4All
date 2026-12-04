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

## Full run with subtree shortcuts

The Dec 4 full run accepted all 539,647 declarations from 409,596 source
records, in exactly the same order as both previous full runs. All 533,103
ordinary constants used the native worker with zero fallbacks. All 2,854
native LN cumulativity calls succeeded.

| Metric | Previous combined run | Subtree shortcuts |
|---|---:|---:|
| Parsing | 99.619s | 93.529s |
| Translation | 1,867.772s | 747.528s |
| Replay | 2,239.260s | 1,651.781s |
| Wall time | 1h 10m 06s | 41m 33s |
| Peak RSS | 21.144 GiB | 17.328 GiB |

The full comparison reflects the joint effect of subtree shortcuts, reference
weak interning, and the bounded native replay memo. The CLL translation
window dropped from 803.9s to 32.9s. The four tensor-quotient replay checks
dropped from 457.3s to 1.45s combined. In an isolated comparison with reference
interning on both sides, the reconstructed CLL window dropped from 211.6s
to 37.6s. Both arms produced the same 12,130 declarations and matched every
one of the 12,090 shared declarations in the archive.

Build the regular pipeline first, using the repository's Rocq and OCaml
toolchain. The experimental builder copies the extraction to a new directory,
applies the annotation shortcut and the transform workers, and links a separate
strict native checker. The reference weak interner is used throughout.

```sh
tools=tools/benchmarks/cslib-compact-full
bench_build=/absolute/path/to/new-build-directory
ulimit -s unlimited
bash "$tools/build-experiments.sh" "$bench_build"
OCAMLRUNPARAM=o=120 CSLIB_TRANSFORM=skip "$bench_build/exact_sharing_tests.exe"
OCAMLRUNPARAM=o=120 CSLIB_TRANSFORM=skip "$bench_build/transform_edges.exe"
CSLIB_MARK_ANNOTATION=1 CSLIB_SKIP_ANNOTATION=1 CSLIB_TRANSFORM=skip \
  python3 "$tools/run.py" --sample "$bench_build/fast_checker" "$input" "$run"
python3 "$tools/compare.py" "$baseline" "$run" > "$run/comparison.txt"
python3 "$tools/profile_run.py" --exact-symbols "$run" > "$run/profile.txt"
```

In this binary, `CSLIB_TRANSFORM=depth` threads the integer cutoff
without skipping subtrees. Leaving `CSLIB_TRANSFORM` unset selects the
original transform workers. The source branch already includes the Rocq
sort-family query. The earlier extracted relevance patch is an archive
of its prototype and is unnecessary for this build.

The original full run used the extraction at `492df41b6` with the annotation
and transform rewrites and the bounded replay memo applied. The branch now
also includes the proved staged carrier from `3d99e61d5`. The measured run
and profiles are in
`/home/rocq4lean/artifacts/cslib-transform-full.E135l2`.
The pinned export SHA-256 is
`8a259f93afcf27f4f6e2d970cdd3f2399b04cb465d7fd50f9ada91ace1daa97f`.
The ordered declaration digest is
`13029a8f4258014cb6b05e9ba573e6eed0d2d0d1370e29565c073587dc14b77e`.

See the [proof handoff](PROOF-HANDOFF.md) for the open correctness work.

## Full runs with translation indices and compact memos

The [translation index patch](translation-index.patch) adds hash indices for
the fixed symbol and skeleton maps, a mirror of the current completed-name set,
and bounded reuse of generated kernel names. The driver clears those indices
at the end of translation, including on exceptions. The patch also replaces
the per-root translation memo and the nested annotation term memo with
persistent Patricia tries. Wide stamps use the original `ParseTable`.

| Metric | Archived control | Fresh control | First candidate | Candidate repeat |
|---|---:|---:|---:|---:|
| Parsing | 93.529s | 109.147s | 94.938s | 93.945s |
| Translation | 747.528s | 923.262s | 657.445s | 618.594s |
| Replay | 1,651.781s | 1,988.703s | 2,090.947s | 1,725.933s |
| Wall time | 2,493.160s | 3,021.490s | 2,843.770s | 2,438.840s |
| Peak RSS | 17.328 GiB | 17.319 GiB | 17.320 GiB | 17.320 GiB |

Both candidates translated faster than both controls. Translation took
12–17% less time than the archived control. The first candidate and repeat
used the same binary and configuration, and replay differed by 365s.
The controls also used the same binary and differed by 528s in wall time.
The size of the end-to-end gain therefore remains uncertain.

All full runs accepted the same 539,647 ordered declarations and kinds
from the pinned 409,596-source export. All 533,103 ordinary constants
used the native worker with zero fallbacks, and all 2,854 LN
cumulativity calls succeeded. The prefix import-only comparison also
produced structurally identical 58,286-declaration environments, with
translation decreasing from 48.497s to 39.649s. A 60,000-source test
cross-checked the scoped indices against the reference lookups and
matched all 98,124 translated declarations structurally.

Use the optional builder flag after building the regular pipeline. In
this build the compact memos are active in every mode. `CSLIB_LOOKUP=all`
enables the name indices, and `CSLIB_LOOKUP=verify` additionally checks
index answers against the reference operations. Build the control without
the optional flag to retain the original memos as well as the original
lookups.

```sh
tools=tools/benchmarks/cslib-compact-full
bench_build=/absolute/path/to/new-build-directory
ulimit -s unlimited
bash "$tools/build-experiments.sh" --translation-index "$bench_build"
CSLIB_MARK_ANNOTATION=1 CSLIB_SKIP_ANNOTATION=1 CSLIB_TRANSFORM=skip CSLIB_LOOKUP=all \
  taskset -c 11 python3 "$tools/run.py" --sample "$bench_build/fast_checker" "$input" "$run"
python3 "$tools/compare.py" "$baseline" "$run" > "$run/comparison.txt"
```

The Dec 4 full measurements used the historical subtree-shortcut extraction
described above, with this patch applied to the candidate. Their reports
are in `/home/rocq4lean/artifacts/cslib-translation-index-full.0dfRVp`
and `/home/rocq4lean/artifacts/cslib-translation-index-repeat.mBNdgU`.
The [proof handoff](PROOF-HANDOFF.md#5-translation-indices-and-compact-memos)
records the remaining refinement obligations.

## Integer memo keys

The [integer memo keys patch](integer-memo-keys.patch) stores a machine
integer when an expression or annotation context receives its stamp.
The Patricia tries use that integer directly. Stamps outside the machine
range retain their exact positive representation and use `ParseTable`.

| CSLib source records | Translation index control | Integer memo keys |
|---:|---:|---:|
| 30,817 | 41.650s | 36.707s |
| 60,000 | 86.753s | 74.905s |

Both experiments used the compact parser, scoped name indices,
annotation and subtree skipping, reference weak interning, and
`OCAMLRUNPARAM=o=120`. Each pair ran sequentially on one core, and the
30,817-source pair ran the integer-key variant first. The 60,000-source
pair produced structurally identical 98,124-declaration environments.
The full runs above used the earlier memo representation.

Use `--integer-memo-keys` in place of `--translation-index` in the
command above. The builder applies the translation index patch first.
The 60,000-source and reverse-order prefix results are in
`/home/rocq4lean/artifacts/cslib-memo-stamps.0dI0iJ/summary.txt`.
