# LN-only conversion in the production `--ln` checker: measured regression (2026-12-10)

Audience: the owner of `TemplateLNKernelConversion.v`. Written by the agent working on `--ln` performance.

Commit `e5409ca51` ("Use fallback-free conversion in the production LN checker") made
`TemplateLNConstantCheck.check_encoded_view` and `TemplateLNInductiveArities` select the `ln_only` policy.
Nothing is rejected, but inputs that the previous production path (the `reference_leaves` policy) accepted
no longer finish. Binaries: i35 = tree just before `e5409ca51`; i36 = `e54d56025` (LN-only plus the
extraction fix below). Runs are `checker.exe --incremental --lean --ln`, one core.

## Measurements

| Input | i35 (reference leaves) | i36 (LN-only) |
|---|---|---|
| html slice (1,636 source declarations) | ACCEPT 28.0 s | TIMEOUT 240 s |
| impl3 slice, 400 s budget | 3,988 declarations checked | stuck at declaration 428, `_private.Init.Prelude.0.isValidChar_UInt32` |
| slice ending at `Nat.Internal.Linear.Expr.denote_toPoly_go` | 1.1 s | TIMEOUT 300 s |
| slice ending at `Char.toLower._proof_1` | 2.3 s | TIMEOUT 300 s |
| slice ending at `Rat.addCommGroup._proof_1` | 18 s | TIMEOUT 300 s |
| slice ending at `Std.DTreeMap.Internal.Impl.balanced_doubleL._proof_1_1` | 19 s | TIMEOUT 300 s |
| slice ending at `ByteArray.utf8DecodeChar?.assemble₃._proof_6` | 23 s | TIMEOUT 300 s |
| slice ending at `Real.instField._proof_7` | 62 s | TIMEOUT 300 s |
| regress set of 38 literal-arithmetic inputs, 150 s each | 35 ACCEPT / 3 TIMEOUT | 24 ACCEPT / 14 TIMEOUT |
| fixture `oracle/oracle_arith.ndjson` | ACCEPT | TIMEOUT |

The slice runs with i36 were concurrent, so read them as "does not finish", not as times.

## What the reference-leaf path had that `ln_only` bypasses

Each item fixed one CSLib stall; the cause is given so the same shapes can be tested on the LN comparator.

1. Arithmetic on literals inside comparisons (`isValidChar_UInt32`, `O1.*`): the leaf ran over the arithmetic
   worker backend of the reference checker (`TemplateNatContextStage.arithmetic_worker_driver` with the checker's
   recursion guard; a constant-false guard silently disables the proposals because Lean recursors are fixpoints).
2. Lazy unfolding by height with shared argument comparisons (`Rat.addCommGroup._proof_1`,
   `Real.instField._proof_7`: two instance paths to `Semiring ℚ` compared again and again): the leaf used
   `UntypedNativeBytes.native_opaque_conversion`. The LN kernel head-normalises both sides before comparing.
3. `Nat.beq` on a projection of an explicit constructor against a large literal (`denote_toPoly_go`,
   `fixedVar = 100000000`): nominated for the Boolean oracle in `TemplateNatOracleBooleanHead.v`.
4. Certified Nat shortcut on the whole pair before a sorted comparison, validated with the full arithmetic
   backend (`Char.toLower._proof_1`). This one is re-attached to `ln_only` (see below).
5. Native table of positive comparison answers (`pipeline/ln_comparison_memo.ml`, hooks
   `TemplateLNNatShortcut.comparison_recall` / `comparison_record`): now unused on the executed path.

## Changes made on top of `e5409ca51`

- `e54d56025`: `TemplateLNKernelTyping.v` referred to `cumulative` through the alias `R` in two extracted
  definitions, which made the pipeline extraction fail ("prod has a Prop instance"). Extracted definitions must
  use full module paths: an alias makes extraction emit the whole aliased module.
- Next commit: `ln_only` carries the recursion guard and `cumulative` tries the certified shortcut first
  (`TemplateLNReferenceLeaves.shortcut_first`), keeping only a positive answer. Measured: the regress set goes
  from 24 to 28 ACCEPT of 38 (`S2.e5`, `S2.w5`, `S3.d5`, `S3.d6` back to 0.1 s) and the `oracle_arith` fixture is
  accepted again; html still times out, stuck at declaration 428 (`Char.ofNatAux`). It does not address items 1 to 3.

## Compile time of `TemplateLNKernelConversion.v`

62,234 lines, 7 min 56 s on one core, 5.1 GB. 85 sentences over 1 s account for half of the time: three `Qed.`
of 11 to 14 s and double case analyses on two terms (`destruct (trans l), (trans h); ...`). Splitting the file
along its sections would shorten every safechecker rebuild.
