# Complex.exp_zero execution routing

The added arithmetic execution route now applies to exposed `Fin` projections.
General record projections keep argument-first conversion, avoiding the rational
computation exposed by the former broad route. Proposal scheduling, independent
validation, the executor and conversion checks are retained.

Implementation: `72d735e9063f48a97ebf7bdbe011bf2bc0a1841a`, integrated with
upstream `976418c915b690cf59154230bc3664db559a17f4`.

The original `Complex.exp_zero@0` checks in **0.788353 s** in normal production
mode, after its complete original dependency closure: **20,803 declarations**,
ACCEPT in 724.46 s. The same closure with reference/oracle cache verification
also ACCEPTs (1040.58 s); the target takes 0.753614 s. Neither replay skips
proofs or installs timeout assumptions.

A controlled original-body diagnostic restores only the broad execution
selector in the same rebuilt program. That version times out at 50 s; the
narrow route accepts in 0.739163 s. Body diagnostics use canonical dependency
views; dependency acceptance is established by the separate original replays.
The earlier full CSLib collector recorded a 600 s timeout.

The genuine UTF-8 dependency regression ACCEPTs in 43.07 s: the decoder proof
checks in 0.475088 s and character-size proof in 0.125004 s. The original tree
operations dependency closure ACCEPTs in 133.84 s. All three verified closures
recompute and compare reference-cache hits and enable oracle memo verification.

Production proof compilation, routing regressions, native extraction and
`make -C pipeline -j2 test` passed. The standard suite includes the 119-case
Rocq incremental and 182-case incremental-verdict checks. An additional
`test-whnf-memo-check` fixture sweep is running at publication; its eventual
result is written to `/home/rocq4lean/cslib-exp-zero-fix-20261125/native-tests-result.json`.

All replays use the original pinned downstream revision
`adace974e353c9a5b430b42827969b08a337a675`, ten-minute per-declaration limits,
no global deadline, 4 GiB address-space / 3 GiB RSS limits and independent memory
watchdogs. Existing full CSLib collection remains on its frozen checker.
Input/checker hashes, original receipts and controlled timings are recorded in
[exp-zero-routing.json](exp-zero-routing.json).
