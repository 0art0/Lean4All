# Checked arithmetic indices in Char.toLower

Implementation `0df58f2cec3a69de89f54fe5e8326578f1f95ec6` fixes `Char.toLower._proof_1@0`, which exceeded 600 seconds in the full CSLib run on `80dee35da`. The original declaration checks in 0.046747 seconds; its complete original dependency export ACCEPTs in 3.13 seconds, with reference/argument/oracle memo verification enabled and no skipped proofs or timeout assumptions.

The proof compares a closed natural index containing UInt32 subtraction modulo 2^32 with a specialized `OfNat` numeral. The new frontend nominates the matching natural carrier and invokes the existing independently checked typed oracle before expensive inference/WHNF. It validates context, actual recursion guard, original operand types, arithmetic rules and values. Only a positive certified comparison is used; all other outcomes retain the previous inference probe. Existing arithmetic selections keep priority. Specialized non-natural numerals do not start redundant natural-number type checks; legacy @0 nominations retain their old policy.

For subsequent open `HMod.hMod` and `UInt32.toNat` applications, execution selection permits existing lazy function-head comparison before eager WHNF. Closed arithmetic and Fin projection execution remain available. The original split body/executor is unchanged; probe agreement and readiness are proved. There is no positive-natural WHNF replacement, Boolean-WHNF bridge or SProp-proof evaluation.

## Validation

Five genuine original dependency replays ACCEPT: Char, both prior decoder fixes, earlier UTF-8 fixes, DTreeMap operations and exponential. All use 600 seconds per declaration, no global deadline, independent memory watchdogs, no proof skips/compatibility assumptions and memo verification. The ordinary native suite passes. Correct index, incorrect index and forged numeral-instance controls are tested at the actual early frontend, then the original body is checked.

Three alternating runs per version check the existing original-body hotspots against the same canonical dependency views. These timings are diagnostics rather than dependency acceptance, and are not a guarantee for every declaration.

| Original hotspot | Baseline median, s | New median, s | Change |
| --- | ---: | ---: | ---: |
| exp-zero: Complex.exp_zero | 0.7184 | 0.7200 | +0.22% |
| utf8: assemble₂._proof_1 | 0.3510 | 0.3553 | +1.23% |
| utf8: Char.utf8Size_eq_three_iff | 0.1148 | 0.1042 | -9.27% |
| operations: link2._proof_24 | 11.3176 | 11.5334 | +1.91% |
| operations: link2._proof_40 | 8.4868 | 8.3873 | -1.17% |
| operations: link._proof_19 | 16.5237 | 16.2917 | -1.40% |
| balancing: balanced_doubleL._proof_1_1 | 30.6436 | 30.8771 | +0.76% |
| balancing: balanced_doubleR._proof_1_2 | 32.2860 | 32.3636 | +0.24% |
| sine proof | 6.3937 | 6.3999 | +0.10% |

## Import mode and limits

The actual full CSLib input enables the existing checked string-comparison importer bridge. The small replay includes original `String.instInhabited` to select that same standard mode; every dependency is checked. Structural comparison confirms Char's translated type/body and the relevant arithmetic declarations match the larger original UTF-8 environment. No importer code was changed.

A Char-only export without strings retains a separate inline closed `by decide` witness and still exceeded its deadline in the first implementation. That failure is preserved in the JSON and is not claimed fixed.

The existing guard/normalization/injectivity and extraction/cache contracts remain. The previous full CSLib run used the older frozen checker and was stopped at the user’s request at 79,575 declarations. Its logs and recorded assumptions remain intact; it has not been restarted. Machine-readable evidence is in [char-lower.json](char-lower.json); [char_lower_probe.ml](char_lower_probe.ml) records the independently checked positive/negative probe.
