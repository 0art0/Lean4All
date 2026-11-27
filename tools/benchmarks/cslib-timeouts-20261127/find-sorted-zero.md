# Checked zero heads in the USize binary-search certificate

Implementation `03e1a5323fbb404807d4384ef603454b87468683` checks original `Lean.findSortedByName?._proof_3@0`
without enumerating the platform-size power in `(0+0) * 2^System.Platform.numBits`.
The original exported platform constant specifies64. Ordinary natural
multiplication recurses on the huge second operand. The frozen original body
exceeded its600-second deadline (600.002259s).

Only closed projected-multiplication requests with a nominated zero left operand and a
power on the right gain this proposal. Syntax/name observations supply no
semantic evidence. The proposal independently validates the exact context,
actual datatype metadata, original Nat source typing using the real declaration
recursion guard, registered arithmetic laws and evaluated value. The actual value
must be zero. Its checked soundness/totality and reduction proof establish the
exact nullary zero head of the original computation. Positive lazy constructor
fields remain unchanged, and failed checks retain the previous proposals and
reference fallback. No new primitive, extraction override, mathematical axiom,
guard relaxation or SProp proof evaluation was introduced.

## Original proof validation

The ordinary original-body diagnostic accepted in
2.289025s; the cache-verification
variant in4.866358s.
Those diagnostics use canonical original dependency views, not dependency-proof
acceptance. The genuine original dependency replay ACCEPTed in
30.93s; target kernel check
3.359301s. Every original dependency was checked,
without timeout assumptions or skipped proofs, with memo-hit verification.
The original export includes original `String.instInhabited` to select the
preexisting standard full-CSLib import mode; no importer or proof was replaced.

All eight genuine replay families (findSortedByName, encoding, assemble4, Char,
decoder, UTF-8, DTreeMap operations and exponential) ACCEPTed. Semantic controls
certify the original zero, reject equality with one and an ill-typed zero
nomination, and preserve positive/open-request fallback. Both ordinary native
tests and the additional memo-check suite passed. Existing checker guard,
normalization, injectivity and extraction trust conditions remain.

## Existing hotspot timings

Three alternating frozen-baseline/new samples per original body, identical
input/raw cache within each comparison, every RESULT explicitly accepted.
Both versions include the preceding beta-spine and encoding fixes. These are
samples, not a universal performance guarantee.

| Original declaration | Before | After | Change |
| --- | ---: | ---: | ---: |
| `Complex.exp_zero@0` | 0.6959 | 0.6841 | -1.70% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0` | 0.2223 | 0.2267 | +1.98% |
| `Char.utf8Size_eq_three_iff@0` | 0.0809 | 0.0810 | +0.13% |
| `Std.DTreeMap.Internal.Impl.link2._proof_24@0` | 6.5383 | 6.4373 | -1.55% |
| `Std.DTreeMap.Internal.Impl.link2._proof_40@0` | 4.5918 | 4.6043 | +0.27% |
| `Std.DTreeMap.Internal.Impl.link._proof_19@0` | 9.3155 | 9.4166 | +1.09% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1@0` | 16.8888 | 17.3327 | +2.63% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleR._proof_1_2@0` | 18.0617 | 18.3016 | +1.33% |
| `Char.toLower._proof_1@0` | 0.0267 | 0.0266 | -0.31% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_2@0` | 0.3686 | 0.3678 | -0.22% |
| `ByteArray.utf8DecodeChar?.assemble₃._proof_6@0` | 9.3421 | 9.5016 | +1.71% |
| `ByteArray.utf8DecodeChar?.assemble₄._proof_4@0` | 0.1175 | 0.1221 | +3.88% |
| `String.utf8EncodeChar_eq_utf8EncodeCharFast._proof_1_12@0` | 45.6970 | 46.2231 | +1.15% |
| private sine proof | 3.7947 | 3.8316 | +0.97% |

Full CSLib remains stopped at the user’s request. Exact commands,
hashes, configurations, results and memory-watchdog receipts are recorded in
[find-sorted-zero.json](find-sorted-zero.json); tested reproducible controls are
in [find_sorted_zero_probe.ml](find_sorted_zero_probe.ml).
