# Carrier integration on fully-annotated-syntax

This integration selects Yannick Forster's standalone WP1 commit
`7ffd26c61eb8f72172f14c78671aa89f25b0fa2d` from `natlit-pr-fas`.
It supplies the binary carrier, operation specifications, Zarith realization
and differential tests. Literal AST nodes, operation registration and checker
acceptance changes remain separate; no prototype admissions are imported.

The shared directives now live in `pipeline/NatLitExtract.v`, which is loaded
by both `Driver.v` and `NatLitNative.v`. `NatLitRef.v` extracts the Rocq
reference separately. The test target needs only utils/common and the OCaml
Zarith package, and is included in `make all-local`:

```sh
opam exec --switch=rocq-dev -- ./configure.sh local
opam exec --switch=rocq-dev -- make natlit-tests
```

On the integration tree, the standalone differential suite passed 447,734
checks. All 29 carrier lemmas and reflection instances are closed under the
global context. The historical WP1 notes and validation below refer to the
original upstream commit.

# NatLit implementation log

## WP1 — carrier and extraction

Done:
- `common/theories/NatLit.v` (220 lines, registered in `common/_RocqProject.in`):
  `natlit := NatLit (n : N)`, `to_N`/`of_N` with round-trip and injectivity
  lemmas, the operations through `N` (`succ add sub mul div modulo gcd land
  lor lxor shiftl shiftr pow eqb leb`, each with its `to_N_*` lemma),
  `pred_view` with its spec, `bits := N.size`, the caps (`nat_max_bits = 2^30`,
  `nat_max_count = 2^32`, `fits`), `nat_op` (14 binary operations, NoConfusion,
  EqDec, `ReflectEq`), `nat_result`, `nat_op_eval`, `succ_checked`,
  `nat_op_checked`, and `nat_op_checked_spec`, `succ_checked_spec`,
  `shiftr_large`. No axioms or admits.
- `pipeline/Driver.v`: `Extract Inductive NatLit.natlit => "Z.t"` plus 19
  `Extract Constant` directives (Zarith directly for succ/add/mul/gcd/land/
  lor/lxor/eqb/leb, `pipeline/natlit_glue.ml` (69 lines) for to_N/of_N
  (linear, no stack growth), sub (truncated), div/modulo (by 0 gives 0 / x),
  shiftl, shiftr (0 when the count is at least the number of bits), pow,
  pred_view, bits).
- `pipeline/Inputs.v` extracts the NatLit functions as well; `pipeline/Makefile`:
  `PKGS` gains `zarith`, `SHELL_ML` gains `natlit_glue.ml`, new targets
  `extracted_ref/natlit_ref.ml` and `natlit_tests.exe`, the latter run by
  `make test`.
- Differential test: `pipeline/NatLitRef.v` (16 lines, does not load
  Driver) extracts the same functions plainly into `extracted_ref/`;
  `pipeline/natlit_tests.ml` (196 lines) compares all 19 realized functions
  plus `fits`, `succ_checked`, `nat_op_checked` (all 14 ops) with the
  reference on 0, 1, 2, 2^32-1, 2^32, 2^63-1, 2^63, 2^64, 2^100 and 120 seeded
  random values (all pairs), plus shift/pow counts up to 257; against the
  mathematical value for div/mod by 0, truncated sub, gcd 0 0, shifts by
  2^32..2^100, pow of 0/1 to huge exponents, and the caps at their exact
  boundaries (2^30-bit numbers). 447734 checks, 0 failures, ~20 s.
  Mutation check: breaking `modulo x 0`, `shiftr` large counts, or `bits`
  in the glue gives 1008 / 1443 / 134 failures.

Deviations:
- The plan speaks of both "15 ops incl. succ" and a "14-element
  enumeration". `nat_op` has the 14 binary operations; `succ` is the
  constructor and has its own cap, `succ_checked`.
- `pipeline/NatLitRef.v` registered in `tools/check-build-coverage.py`
  (the coverage check rejects unregistered .v files).
- Extracted names: positives are `Rocq_xI/Rocq_xO/Rocq_xH`, N is `rocq_N`;
  `land/lor/lxor` extract as `rocq_land/rocq_lor/rocq_lxor`.
- The plain extraction makes `natlit` a type alias of `n` (singleton
  inductive), so the reference really computes with `N`.

Build: `make -k -j24 all` exit 0; `make -k -C pipeline test` exit 0
(runtime tests, natlit_tests, run_tests.sh failures: 0, streaming
differential PASS); checker.exe links libgmp (zarith).
