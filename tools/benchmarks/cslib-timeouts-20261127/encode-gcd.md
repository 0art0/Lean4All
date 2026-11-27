# Checked coefficient-gcd decisions in the UTF-8 encoding proof

Implementation `10414f4c29024da78884fe9cfa1b1a12fb4c4fff`, on upstream beta-spine change `c1ee66e5d`, checks original
`String.utf8EncodeChar_eq_utf8EncodeCharFast._proof_1_12@0` without spending its
600-second deadline in Omega normalization. The original proof has 814 distinct
nodes and 17,153 expanded occurrences. `Omega.normalize?` tests a coefficient gcd
against zero and one; ordinary evaluation expands list folds, signed coefficient
arithmetic and the recursive logical `Nat.gcd` implementation.

Only closed `Nat.beq (Lean.Omega.Coeffs.gcd ...) 0/1` requests gain the new
scheduling hint. The existing checked Boolean-head proposal validates the exact
context, actual datatype metadata, original source typing with the real recursion
guard, registered rules and evaluated value. Its existing soundness/totality proof
establishes the exact nullary Boolean reference head. All other requests and
failures retain the old behavior. Previous integer decisions retain their path.
No positive natural constructor fields are replaced. No new native primitive,
extraction override, mathematical axiom, guard relaxation or SProp proof evaluation was
introduced. The pulled beta-spine optimization batches ordinary application
substitution and has its own checked reduction proofs.

## Original proof validation

Frozen baseline source `735fa2bd8` exceeded 600s on this same original export
(600.000918s). The new original-body diagnostic took
47.544932s; cache-verified diagnostic
53.433764s. Those diagnostics
use canonical dependency views, not independent dependency-proof acceptance.

The genuine original dependency replay ACCEPTed in 76.11s;
the target itself checked in 49.725140s. No declarations
were skipped or assumed after timeouts. Memo hit verification was enabled.
The exact original export includes original `String.instInhabited` to select the
preexisting standard string/comparison import mode of full CSLib; no importer
change or proof substitution was made.

All seven genuine replay families (encoding, assemble4, Char, earlier decoders,
UTF-8, DTreeMap operations, exponential) ACCEPTed, with unchanged input/binary
hashes and independent memory watchdogs. Semantic controls reject an incorrect
Boolean answer and ill-typed coefficients, and preserve open-request fallback.
Both ordinary native tests and the additional memo-check suite passed.

## Existing hotspot timings

Three alternating baseline/new runs per original body, identical raw
input/cache within each comparison; every RESULT explicitly accepted. These
compare the integrated beta-spine+gcd change and are samples, not a universal
performance guarantee. The investigation also records separate private beta-only
and beta+gcd controls.

| Original declaration | Before | After | Change |
| --- | ---: | ---: | ---: |
| `Complex.exp_zero@0` | 0.6961 | 0.6427 | -7.67% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0` | 0.3462 | 0.2036 | -41.21% |
| `Char.utf8Size_eq_three_iff@0` | 0.1012 | 0.0725 | -28.31% |
| `Std.DTreeMap.Internal.Impl.link2._proof_24@0` | 11.1397 | 6.0377 | -45.80% |
| `Std.DTreeMap.Internal.Impl.link2._proof_40@0` | 8.2316 | 4.2673 | -48.16% |
| `Std.DTreeMap.Internal.Impl.link._proof_19@0` | 15.4716 | 8.6969 | -43.79% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1@0` | 29.3619 | 15.9463 | -45.69% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleR._proof_1_2@0` | 30.8099 | 16.5966 | -46.13% |
| `Char.toLower._proof_1@0` | 0.0361 | 0.0251 | -30.38% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_2@0` | 0.5480 | 0.3398 | -38.00% |
| `ByteArray.utf8DecodeChar?.assemble₃._proof_6@0` | 14.1450 | 8.1622 | -42.30% |
| `ByteArray.utf8DecodeChar?.assemble₄._proof_4@0` | 0.2194 | 0.1129 | -48.53% |
| private sine proof | 6.5420 | 3.5680 | -45.46% |

The existing frozen full-CSLib run was not modified or restarted; these results
do not claim its completion or remove existing checker trust conditions.
Commands, input/checker hashes, safety receipts and timings are in
[encode-gcd.json](encode-gcd.json), and reproducible semantic controls are in
[encode_gcd_probe.ml](encode_gcd_probe.ml).
