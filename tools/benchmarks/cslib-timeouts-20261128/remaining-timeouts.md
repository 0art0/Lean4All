The 38 known remaining specializations pass the rebuilt checker

Implementation: `b9521049ea4ae699883e7f0fbdcb309ab2cc5885`. All 38 original type/body cases accepted within the unchanged 600-second declaration limit. Six complete public-kernel replays checked the ordinary translated syntax, including requested CEnsure masks, every original dependency body, and no canonical dependency assumptions. All six accepted with the unchanged 600-second declaration limit and no skipped proofs, timeout assumptions or memory stops. The UTF-8 complete-environment replay uses production cache settings; its additional recompute-every-hit attempt reached that deadline, and the unsuccessful verification receipt is retained. The other five complete-environment replays enable cache-hit recomputation. Both native suites, including cache verification, and the new EnvExtension complete replays passed.

The EnvExtension bottlenecks combined ordinary reduction of closed zero/power arithmetic, already-unfolded positive Nat fields, and repeated integer-case comparison. Closed arithmetic is evaluated only with independently checked source typing and operation laws. Closed Nat islands are replaced only after exact reconstruction and independently checked typing of the surrounding hole body; substitution congruence proves the conversion. The traversal uses only independently evaluated arithmetic atoms; unknown projected terms keep their original form instead of entering ordinary reference reduction at each candidate. Exact source/head recovery runs separately at an eligible typed Nat comparison. Exact original candidate heads, checked successor injectivity and a second typed-hole step recover the later lazy successor fields. Positive Nat WHNF fields are not replaced. Native fallback checks remain, and unrelated comparisons retain their previous frontend.

The complete-environment executable differs from production only by timing observation around the original declaration checker. Original exported-input and raw-cache hashes, exact masks, executable hashes, guard limits and all results are in [the machine-readable record](remaining-timeouts.json).

| Exact original specialization | Body test seconds | Complete kernel replay seconds |
|---|---:|---:|
| `Array.extract_append_extract._proof_1_1@0` | 113.118 | 271.466 |
| `Array.extract_append_extract._proof_1_1@1` | 110.861 | 268.930 |
| `Array.extract_append._proof_1_1@0` | 145.716 | 284.015 |
| `Array.extract_append._proof_1_1@1` | 147.739 | 286.858 |
| `Complex.log_inv_eq_ite._proof_1_3@0` | 2.631 | 293.657 |
| `Lean.findSortedByName?._proof_1@0` | 0.919 | 1.227 |
| `Lean.findSortedByName?._proof_2@0` | 2.757 | 3.238 |
| `Lean.findSortedByName?._proof_3@0` | 3.836 | 4.909 |
| `Lean.findSortedByName?.goUSize._unary._proof_5@0` | 14.643 | 22.107 |
| `Lean.findSortedByName?._proof_5@0` | 7.973 | 11.483 |
| `Lean.findSortedByName?._proof_6@0` | 14.660 | 19.902 |
| `Lean.findSortedByName?._proof_7@0` | 10.080 | 13.456 |
| `Lean.findSortedByName?.goUSize._unary._proof_9@0` | 19.283 | 26.825 |
| `Lean.findSortedByName?.goUSize._unary._proof_9@1` | 18.298 | 26.045 |
| `Lean.findSortedByName?._proof_7@1` | 10.533 | 12.916 |
| `Lean.findSortedByName?._proof_6@1` | 14.841 | 19.379 |
| `Lean.containsSortedName._proof_1@0` | 0.883 | 1.079 |
| `Lean.containsSortedName._proof_10@0` | 0.277 | 0.368 |
| `Lean.containsSortedName._proof_11@0` | 0.193 | 0.250 |
| `Lean.containsSortedName._proof_13@0` | 0.184 | 0.222 |
| `Lean.containsSortedName._proof_2@0` | 2.629 | 3.064 |
| `Lean.containsSortedName._proof_3@0` | 3.709 | 4.794 |
| `Lean.containsSortedName._proof_4@0` | 7.591 | 11.457 |
| `Lean.containsSortedName._proof_5@0` | 14.274 | 19.798 |
| `Lean.containsSortedName._proof_6@0` | 9.975 | 13.174 |
| `Lean.containsSortedName.goUSize._unary._proof_5@0` | 14.418 | 21.427 |
| `Lean.containsSortedName.goUSize._unary._proof_9@0` | 18.735 | 26.024 |
| `Lean.findSortedByName?._proof_1@1` | 1.021 | 1.163 |
| `Lean.findSortedByName?._proof_2@1` | 2.615 | 3.099 |
| `Lean.findSortedByName?._proof_3@1` | 3.765 | 4.800 |
| `Lean.findSortedByName?._proof_5@1` | 8.349 | 11.017 |
| `Lean.findSortedByName?.goUSize._unary._proof_5@1` | 14.697 | 21.664 |
| `HasFTaylorSeriesUpToOn.shift_of_succ@7` | 38.273 | 44.502 |
| `hasFTaylorSeriesUpToOn_succ_nat_iff_right@7` | 31.344 | 34.562 |
| `String.utf8EncodeChar_eq_utf8EncodeCharFast._proof_1_12@0` | 45.591 | 44.065 |
| `ByteArray.utf8DecodeChar?.parseFirstByte_eq_oneMore_iff@0` | 148.662 | 136.662 |
| `ByteArray.utf8DecodeChar?.parseFirstByte_eq_twoMore_iff@0` | 288.671 | 297.055 |
| `ByteArray.utf8DecodeChar?.parseFirstByte_eq_threeMore_iff@0` | 438.308 | 460.826 |

Both ordinary native tests and cache-verification tests passed. Positive, unequal-value and malformed-source controls passed. Three alternating baseline/new samples were recorded per existing hotspot; these are measurements rather than a guarantee for every declaration.

| Existing hotspot | Median change |
|---|---:|
| `Complex.exp_zero@0` | +2.09% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0` | +5.55% |
| `Char.utf8Size_eq_three_iff@0` | -0.45% |
| `Std.DTreeMap.Internal.Impl.link2._proof_24@0` | -0.99% |
| `Std.DTreeMap.Internal.Impl.link2._proof_40@0` | +0.02% |
| `Std.DTreeMap.Internal.Impl.link._proof_19@0` | -2.24% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1@0` | -1.56% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleR._proof_1_2@0` | -1.86% |
| `Char.toLower._proof_1@0` | -1.49% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_2@0` | -0.84% |
| `ByteArray.utf8DecodeChar?.assemble₃._proof_6@0` | -0.13% |
| `ByteArray.utf8DecodeChar?.assemble₄._proof_4@0` | +3.73% |
| `String.utf8EncodeChar_eq_utf8EncodeCharFast._proof_1_12@0` | +0.05% |
| Sine certificate | +0.63% |

The existing guard, normalization/injectivity, primitive and extraction/runtime contracts remain. Forward Lean translation is still outside the verified typing theorem. No new native primitive, extraction override, unchecked typing/conversion cache, axiom, admission, guard relaxation or SProp proof reduction was introduced. The previously stopped full CSLib collection was not restarted; this evidence covers the known cases and their complete dependency environments, not future unseen declarations.

The [semantic probe](remaining_timeout_probe.ml) is the exact tested diagnostic main. It accepts original NDJSON, a matching current-AST-ABI raw environment cache, and NUL-separated exact specialization names; body acceptance uses canonical dependency views. The [complete replay main](raw_environment_replay.ml) instead loads ordinary translated raw syntax and calls public `Driver.accepts` on every declaration. The [observer patch](raw_declaration_observer.patch) only emits original per-declaration construction/completion events and returns the original result, allowing the independent supervisor to enforce the 600-second limit. These diagnostics do not change production source checking.

`Print Assumptions` for the checked-comparison and successor-origin correctness lemmas completed successfully with the same 34 existing global primitive/proof-irrelevance declarations as the earlier root query. The [query output](remaining-timeouts-assumptions.txt) is retained; kernel-certificate requirements remain explicit theorem parameters.
