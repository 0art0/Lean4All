# Original UTF-8 proof replay

The arithmetic worker now retains its certified executor beneath exposed projections. It can also return the exact zero constructor after independently validating a natural subtraction and its result. Partially reduced operands containing inline fixpoints are recovered from independently checked sources only when their original reference weak heads match exactly; the rejecting arithmetic guard remains unchanged.

The complete original dependency closure of these two declarations passed in 30.11 seconds, with no skipped proofs or timeout assumptions and with reference-cache verification enabled:

- Private `ByteArray.utf8DecodeChar?.assemble₂._proof_1@0`: 0.605315 seconds. The same-input baseline exceeded its 600-second declaration deadline.
- `Char.utf8Size_eq_three_iff@0`: 0.115127 seconds.

The original tree-operations dependency closure also passed, in 77.97 seconds. `utf8-fixes.json` records pinned source/input/checker hashes, replay configurations and receipts. The existing guard, normalization, injectivity and extraction contracts are unchanged.

`utf8_zero_head_probe.ml` checks actual zero answers, preserves the small-arithmetic and positive-result paths, and rejects a merely convertible head or a forged value. Its canonical dependency views are diagnostic; the separate original dependency replays establish dependency acceptance.

Two other bodies exceeded a 60-second isolated probe, whose harness does not create the production declaration scope for reference sharing. The extended production replay checked three formerly timed-out decoder proofs in 0.403264, 27.008709 and 0.476664 seconds, then reached the 600-second declaration limit on private `ByteArray.utf8DecodeChar?.assemble₃._proof_6@0`. It stopped without skipping that proof; later declarations were not reached. The fresh full CSLib collection checks the remaining declarations under the production scope. The full collection starts without seeded assumptions, records new ten-minute timeouts explicitly, and continues conditionally with an independent memory watchdog.

Both `make -C pipeline -j2 test` and `make -C pipeline test-whnf-memo-check` passed. The latter recomputes every reference-cache hit and rejects any mismatch.
