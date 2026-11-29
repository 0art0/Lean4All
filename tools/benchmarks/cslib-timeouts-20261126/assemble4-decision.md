# Checked Boolean decision before assemble₄ arithmetic reduction

Implementation `249035ca614f234b844201df1018530d8776a46b` avoids the long positive subtraction in original
`ByteArray.utf8DecodeChar?.assemble₄._proof_4@0` by evaluating the closed Boolean
decision used by `Int.max 1114112 65536`. Ordinary reduction descends through
`Int.subNatNat` and `1114112 - 65536`, building a deep recursive predecessor
computation. The shortcut computes the Boolean branch, preserving positive
natural heads and their original lazy fields.

Only closed exported `Decidable.decide`/`Int.decLe` requests with both nominated
magnitudes at least 65536 select this path. These observations are scheduling
hints. The proposal independently validates the exact context, Nat/Bool family,
original source typing with the declaration's actual recursion guard, registered
arithmetic laws and computed Boolean. Soundness derives the exact nullary Bool
head and original reference WHNF graph; totality and the staged backend/source
contracts are proved under the existing checker assumptions. Declines retain
the previous proposal/reference fallback. There is no new primitive, extraction
override, mathematical axiom, guard relaxation or SProp proof evaluation.

## Original proof and dependency validation

The frozen baseline checked the same original body in
543.395472s. The new ordinary diagnostic took
0.343952s and the cache-verified
one 0.796515s.
These body diagnostics use canonical dependency views and do not establish
independent dependency acceptance.

The genuine original dependency replay ACCEPTed in
45.52s; the target itself checked in 0.493058s.
It checked every exported dependency, with no skipped proofs or timeout
assumptions. Reference/oracle/argument memo verification was enabled. Its original
export includes original `String.instInhabited` to select the preexisting standard
string/comparison import mode used by full CSLib; no importer change or proof
replacement was introduced by this fix.

Genuine original Char, earlier decoder, UTF-8, DTreeMap operations and exponential
dependency replays also ACCEPTed with cache verification enabled. Ordinary native
`opam exec --switch=rocq-dev -- make -C pipeline -j2 test` passed, including runtime
cache tests and streaming/incremental/verdict checks. The semantic probe checked
both Boolean outcomes, rejected a forged proposition and kept open requests on
the old fallback, then accepted the original body.

## Existing hotspot timings

Three alternating baseline/new runs for each original body, using identical raw
input/cache within each comparison. Every row explicitly ACCEPTed. Seconds are
medians; these samples do not guarantee unchanged performance on all inputs.

| Original declaration | Before | After | Change |
| --- | ---: | ---: | ---: |
| ["Complex","exp_zero"]@0 | 0.7214 | 0.7166 | -0.67% |
| ["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₂","_proof_1"]@0 | 0.3532 | 0.3552 | +0.56% |
| ["Char","utf8Size_eq_three_iff"]@0 | 0.1037 | 0.1041 | +0.41% |
| ["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link2","_proof_24"]@0 | 11.4815 | 11.2379 | -2.12% |
| ["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link2","_proof_40"]@0 | 8.3586 | 8.5105 | +1.82% |
| ["_private","Std","Data","DTreeMap","Internal","Operations",0,"Std","DTreeMap","Internal","Impl","link","_proof_19"]@0 | 16.1265 | 15.9857 | -0.87% |
| ["_private","Std","Data","DTreeMap","Internal","Balancing",0,"Std","DTreeMap","Internal","Impl","balanced_doubleL","_proof_1_1"]@0 | 31.3465 | 30.5773 | -2.45% |
| ["_private","Std","Data","DTreeMap","Internal","Balancing",0,"Std","DTreeMap","Internal","Impl","balanced_doubleR","_proof_1_2"]@0 | 33.1194 | 32.9502 | -0.51% |
| ["Char","toLower","_proof_1"]@0 | 0.0391 | 0.0384 | -1.73% |
| ["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₂","_proof_2"]@0 | 0.6176 | 0.5987 | -3.05% |
| ["_private","Init","Data","String","Decode",0,"ByteArray","utf8DecodeChar?","assemble₃","_proof_6"]@0 | 16.0474 | 15.8770 | -1.06% |
| private sine proof | 6.3021 | 6.2411 | -0.97% |

Full CSLib remains stopped at the user's request. These tests do not claim a
completed full-CSLib run or remove the checker guard/normalization/extraction
trust conditions. Exact hashes, commands, resource guards, receipts and results
are in [assemble4-decision.json](assemble4-decision.json). Reproducible original-body
and negative controls are in [assemble4_boolean_probe.ml](assemble4_boolean_probe.ml).
