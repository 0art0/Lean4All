# Checked Int32 range and signed-minimum comparisons

Implementation: `09265bfb3341fda3230a6e0c47b4d335b7accef5`. The checker retains its existing recursion-guard, normalization, injectivity, extraction and translation contracts.

All three requested original declarations and all original dependencies pass complete kernel checking, with cache-hit recomputation enabled and no skipped declarations or timeout assumptions. The unchanged per-declaration deadline is 600 seconds.

| Original declaration | Complete-kernel seconds |
|---|---:|
| `Int32.instRxcHasSize_eq@0` | 0.015640 |
| `Int32.toISize_ne_minValue._proof_1_3@0` | 13.245476 |
| `Int32.instRxiHasSize_eq@0` | 0.010680 |

Open signed-word range arithmetic now retains lazy conversion instead of eagerly unfolding huge subtraction. Closed computations and other contexts retain their previous execution policy. The signed-minimum certificate additionally uses independently typed data substitution: infer and sort a candidate data carrier, check its original source with the actual recursion guard, evaluate with the existing certified arithmetic evaluator, require exact reconstruction, and check the surrounding body under the original local definition. Typed substitution congruence proves the replacement. Failed nominations and nonpositive final comparisons retain the prior frontend.

This adds no primitive, extraction override, axiom, guard relaxation, positive-natural WHNF replacement, unchecked structural congruence or SProp proof evaluation. Natural-index and nonsigned comparisons stay on the preceding frontend.

Correct data equality is accepted; unequal data and an ill-typed constructor field are declined in the separately executed semantic probe. The original S1.r5 environment, ordinary native suite, cache-verification suite and alternating existing-hotspot comparisons pass. Print Assumptions reports no global axioms beyond the existing root checker query; explicit kernel-certificate premises remain theorem parameters.

| Existing hotspot | Before median (s) | After median (s) | Change |
|---|---:|---:|---:|
| `["Complex","exp_zero"]@0` | 0.653061 | 0.669987 | +2.59% |
| `["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₂","_proof_1"]@0` | 0.205815 | 0.205194 | -0.30% |
| `["Char","utf8Size_eq_three_iff"]@0` | 0.070805 | 0.071283 | +0.68% |
| `["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link2","_proof_24"]@0` | 6.036760 | 6.173695 | +2.27% |
| `["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link2","_proof_40"]@0` | 4.300380 | 4.460498 | +3.72% |
| `["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link","_proof_19"]@0` | 8.733686 | 9.038563 | +3.49% |
| `["_private","Std","Data","DTreeMap","Internal","Balancing",0,"Std","DTreeMap","Internal","Impl","balanced_doubleL","_proof_1_1"]@0` | 16.204714 | 16.817291 | +3.78% |
| `["_private","Std","Data","DTreeMap","Internal","Balancing",0,"Std","DTreeMap","Internal","Impl","balanced_doubleR","_proof_1_2"]@0` | 16.820668 | 17.454065 | +3.77% |
| `["Char","toLower","_proof_1"]@0` | 0.025044 | 0.024763 | -1.12% |
| `["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₂","_proof_2"]@0` | 0.332306 | 0.342978 | +3.21% |
| `["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₃","_proof_6"]@0` | 7.643143 | 7.703518 | +0.79% |
| `["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₄","_proof_4"]@0` | 0.112335 | 0.115543 | +2.86% |
| `["_private","Init","Data","String","Decode",0,"String","utf8EncodeChar_eq_utf8EncodeCharFast","_proof_1_12"]@0` | 43.022473 | 43.305529 | +0.66% |

Three alternating samples per version are measurements, not a universal performance guarantee. Body diagnostics use canonical dependency views and do not replace the complete original-environment replays above. The raw Marshal cache used by the reproduction probe contains syntax only and must match the current extracted AST ABI.

[Machine-readable receipts](int32-comparisons.json) · [Tested probe](int32_data_probe.ml) · [Proof assumption queries](int32-assumptions.txt)

These validation jobs did not start, stop or modify a full CSLib run.
