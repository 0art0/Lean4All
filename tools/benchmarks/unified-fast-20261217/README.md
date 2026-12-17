# One fast Lean checker for CSLib, Mathlib and GRH

On 17 December 2026 the same executable built from [ec85116ee](https://github.com/MetaRocq/Rocq4All/commit/ec85116ee98fdc598ef0c402cb8a6654a24efbda)
returned `ACCEPT` for all three full exports. Each run used one worker.
The runs were sequential.

| Library | Source declarations | Checked | Fast constants | Parsing | Translation | Checking | Wall time | Peak GiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| CSLib | 409,596 | 430,894 | 426,376 | 00h01min13s | 00h06min46s | 00h12min04s | 00h20min04s | 12.98 |
| Mathlib | 731,671 | 763,645 | 756,354 | 00h02min36s | 00h17min13s | 00h30min09s | 00h49min59s | 34.58 |
| GRH | 204,579 | 210,114 | 207,660 | 00h01min26s | 00h11min34s | 00h23min24s | 00h36min24s | 26.10 |

Translation includes setup between the parsing and translation checkpoints.
Wall time includes process startup and shutdown. Times are rounded independently
to the nearest second. Peak memory is the maximum resident set size.

## Checks

- Every translated declaration had a matching start and successful completion
  in the progress log. All ordinary constants used the native worker.
  The carried index reported zero fallbacks on each export.
- The checker validated 32 additional arity certificates for Mathlib and
  12 for GRH. CSLib required none. After excluding these certificates from
  the comparison, both the declaration names and the constant names matched
  the previous replays in order.
- All five GRH targets had theorem bodies in the export and completed checking.
  The export contained three axioms, `Classical.choice`, `Quot.sound` and
  `propext`. Lean reported those three dependencies for each target.

| GRH theorem | Position in checked declarations |
|---|---:|
| `riemannHypothesis` | 210,105 |
| `riemannZeta_eq_zero_re` | 210,106 |
| `LFunction_ne_zero_of_half_lt_re` | 210,107 |
| `LFunction_eq_zero_re` | 210,112 |
| `LFunction_eq_zero_re_of_isPrimitive` | 210,114 |

The [driver](../../../pipeline/Driver.v) selects
[`lean_template_guard`](../../../safechecker/theories/template-typechecker/GuardChecker/TemplateLeanGuard.v)
for Lean. After exposing recursor rules, it uses
[`list_template_guard`](../../../safechecker/theories/template-typechecker/GuardChecker/TemplateDirectListGuard.v).
This tries `template_structural_fix_guard` first and then `DirectList.guard`
for supported constructor paths and list eliminators. The build tests include
a well-typed Nat recursor that repeats its argument and must be rejected.
The general typing certificate for the additional nested cases and an
end-to-end correctness proof for the native optimizations remain open.

## Reproduction

The machine used an Intel Xeon CPU at 2.80 GHz, OCaml 4.14.2 and Rocq
9.4+alpha. The three NDJSON exports used lean4export 3.1.0.

- CSLib and Mathlib used [downstream-lean4 at b0acc7a5e](https://github.com/leanprover/downstream-lean4/tree/b0acc7a5e2eaf68d5fc97ae71a631b65c9536ada)
  and Lean `4.37.0-nightly-2026-11-17`.
- GRH used [grh-compact at 72fead102](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
  and Lean 4.35.0.

From the configured repository root, set `INPUTS` to the directory containing
the exports. Adjust the CPU number and temporary directory for the host.

```sh
set -eu
make -j 4 fast-checker
ulimit -s unlimited
export TMPDIR=/dev/shm OCAMLRUNPARAM=o=120 R160NATBIG=256
results=$(mktemp -d)
for lib in cslib mathlib grh; do
  export ROCQ4ALL_PROGRESS_FILE="$results/$lib.jsonl"
  export ROCQ4ALL_FAST_LOG="$results/$lib.tsv"
  /usr/bin/time -v -o "$results/$lib.time" taskset -c 11 \
    pipeline/fast_checker.exe --lean --template-first "$INPUTS/$lib.ndjson" \
    > "$results/$lib.verdict" 2> "$results/$lib.log"
  grep -x ACCEPT "$results/$lib.verdict"
done
```

SHA-256 digests recorded before replay

```text
eedff4effb1b9d9f73ff193c20cb6ffb877b0ef7398debcdf74609fe2c79dcf6  pipeline/fast_checker.exe
8a259f93afcf27f4f6e2d970cdd3f2399b04cb465d7fd50f9ada91ace1daa97f  cslib.ndjson
abd8102532783ffa0401346884de311982188f24f9460f40c27f55c114d3664c  mathlib.ndjson
e4e38359ab72d85b9ac058c768ca98c20b0538c9c99e23998e8748fa64b8297a  grh.ndjson
```
