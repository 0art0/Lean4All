# Exact multiplication recovery for decoder certificates

The original private `ByteArray.utf8DecodeChar?.assemble₂._proof_2@0` and
`assemble₃._proof_6@0` both exceeded the 600-second declaration limit on source
`320c83982b8031793d694f6d025b18a13911da40`.

Their Omega certificates reach `Int.subNatNat` and natural zero tests
`1984 − 55296` and `61440 − 1114112`. The left operands are partially reduced
multiplications; the right operands include actual `1 * bound` expressions.
The previous zero scheduler could not nominate their values, so execution
entered ordinary recursive natural arithmetic.

The new nomination recovers multiplication sources while preserving their
original first arguments, including `Nat.succ 63` and `Nat.succ 4095`.
An independently typed source must have the nominated value, and its unchanged
reference WHNF must equal the original operand exactly. A convertible compact
literal in place of the preserved successor can produce different lazy fields
and is rejected by that exact-head check.

Existing raw-numeral and addition-origin checks run first. Only their decline
tries the multiplication origin. Named arithmetic remains decomposed into
operations for the independent evaluator. The shortcut returns an exact
nullary zero constructor only after independent validation; positive results
retain ordinary lazy reduction.

Validation used the original pinned downstream
`adace974e353c9a5b430b42827969b08a337a675` and implementation
`84f4ee2b07bb839249f2d691d08de7813d0f4945`:

- The complete original decoder dependency closure ACCEPTed in 69.18 seconds,
  with no proof skips or timeout assumptions and reference-cache verification
  enabled. The original target proofs checked in 0.873150 and 21.323261 seconds.
- Original type/body diagnostics took 0.601070 and 16.642358 seconds; independent
  verified-cache diagnostics took 1.684877 and 23.410163 seconds. These diagnostics
  use canonical dependency views and do not themselves prove dependency acceptance.
- Complete original exponential, previous UTF-8 and tree dependency replays all
  ACCEPTed with reference-cache verification enabled, 600 seconds per declaration,
  no global deadline, no skips and independent 4 GiB AS / 3 GiB RSS watchdogs.
- The ordinary native suite and additional cache-verification suite passed.
  All runs used `opam exec --switch=rocq-dev --`.
- Independent source/head controls accept the preserved successor sources and
  reject forged values, a convertible beta-redex and compact-source replacements
  whose lazy heads differ. Empty-environment refusal and family/bound regressions
  are also checked by Rocq.

Existing-fix timing checks used the same original bodies/harness with three
repetitions before and after. These are medians in seconds:

| Existing declaration | Before | After | Change |
| --- | ---: | ---: | ---: |
| `Complex.exp_zero` | 0.768823 | 0.754020 | -1.93% |
| `assemble₂._proof_1` | 0.356096 | 0.363237 | +2.01% |
| `Char.utf8Size_eq_three_iff` | 0.117605 | 0.115691 | -1.63% |
| `DTreeMap.link2._proof_24` | 13.243587 | 12.719701 | -3.96% |
| `DTreeMap.link2._proof_40` | 8.774725 | 9.024421 | +2.85% |
| `DTreeMap.link._proof_19` | 17.905101 | 18.015187 | +0.61% |

Observed median changes range from about 4% faster to 3% slower; these small
sample counts establish a focused regression comparison, not a guarantee about
all declarations. The checked model/executor, recursive guard, positive lazy
constructor behavior and inherited soundness assumptions are unchanged.

Detailed inputs, hashes, receipts, timings and probe code are in
[decoder-recovery.json](decoder-recovery.json) and
[decoder_zero_recovery_probe.ml](decoder_zero_recovery_probe.ml).
The full CSLib collection remains stopped at the user's request.
