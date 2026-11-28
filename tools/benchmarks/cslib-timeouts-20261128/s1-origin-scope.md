Restrict exact-source recovery to its machine-word certificate workload

Implementation: `1744c2a11d918605a87e922fdc524aa512c0d239`. Original S1.r5 and its complete original dependency environment ACCEPTed. The declaration checked in 98.180 seconds, with no skipped proof, timeout assumption or memory stop. The separate original-body diagnostic accepted under a 150-second case limit, and the additional cache-recomputation diagnostic accepted under its 600-second limit. Body diagnostics use canonical dependency views; the complete environment replay checks every original body.

The regression was repeated exact-source recovery on ordinary predecessor comparisons: 99999, 99998, etc. A same-build trace measured 2,705 attempts in 30 seconds, all outside a USize context. Disabling only origin recovery accepted in 73.94 seconds; disabling integer islands alone still timed out after 120 seconds. Restricting origin recovery to its intended machine-word certificate context accepted in 70.57 seconds. These diagnostic controls held the original input and translated syntax constant.

The production correction requires a syntactically nominated USize binder before dispatching the independently checked exact-origin proposal. The proposal, context and operand typing, arithmetic/source/head certificates and original fallback are unchanged. No arbitrary positive-natural WHNF replacement, new cache, native primitive, axiom, admission, guard relaxation or SProp proof evaluation was added. The latest upstream literal-iota translator change was pulled before the final build; all source/checker/input hashes and exact commands are retained in [the machine-readable record](s1-origin-scope.json).

All 38 known previously timed-out exact specializations accepted again at the unchanged 600-second declaration limit. Six complete ordinary CImport/CEnsure dependency environments accepted through public Driver.accepts, with no canonical dependency assumptions, skipped proofs, timeout assumptions or memory stops. The five non-UTF8 environments enabled cache-hit recomputation; UTF8 used normal production cache settings. Both ordinary and cache-verification native suites passed. Positive, unequal-value and malformed-source controls passed.

| Existing hotspot | Three-run median change |
|---|---:|
| `Complex.exp_zero@0` | -1.24% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0` | +12.13% |
| `Char.utf8Size_eq_three_iff@0` | +7.71% |
| `Std.DTreeMap.Internal.Impl.link2._proof_24@0` | -2.56% |
| `Std.DTreeMap.Internal.Impl.link2._proof_40@0` | +0.63% |
| `Std.DTreeMap.Internal.Impl.link._proof_19@0` | -3.06% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1@0` | +9.30% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleR._proof_1_2@0` | -4.47% |
| `Char.toLower._proof_1@0` | +13.50% |
| `ByteArray.utf8DecodeChar?.assemble₂._proof_2@0` | -1.48% |
| `ByteArray.utf8DecodeChar?.assemble₃._proof_6@0` | -1.25% |
| `ByteArray.utf8DecodeChar?.assemble₄._proof_4@0` | -25.63% |
| `String.utf8EncodeChar_eq_utf8EncodeCharFast._proof_1_12@0` | +2.66% |
| Sine certificate | -10.55% |

The initial parallel-load sweep showed several slowdowns, so five alternating samples were repeated on the affected groups after all six large raw replays finished. The right-balancing helper is retained as a control. Initial measurements are preserved above and in JSON.

| Follow-up hotspot | Before median (s) | After median (s) | Change |
|---|---:|---:|---:|
| `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0` | 0.231698 | 0.231566 | -0.06% |
| `Char.utf8Size_eq_three_iff@0` | 0.079739 | 0.081656 | +2.40% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1@0` | 18.207369 | 18.695199 | +2.68% |
| `Std.DTreeMap.Internal.Impl.balanced_doubleR._proof_1_2@0` | 19.476654 | 19.752868 | +1.42% |
| `Char.toLower._proof_1@0` | 0.027247 | 0.029472 | +8.17% |


These are sampled timings rather than a guarantee for every declaration. The [original source](S1-origin-bench.lean) and [unchanged r5 export](s1-r5-original.ndjson) are retained for reproduction. The inherited checker recursion-guard, normalization/injectivity, primitive, extraction/runtime and forward-Lean-translation boundaries remain. This validation did not start, stop or modify another agent’s full CSLib run.
