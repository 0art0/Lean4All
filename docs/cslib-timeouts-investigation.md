# CSLib timeouts: independent root-cause investigation

Date: 2026-11-23. Input: `tools/benchmarks/cslib-timeouts-20261123/` (64 timeout
entries, 22 source declarations, 5 families). This report goes one level below
the published symptom classification (`FINDINGS.md`) and names the checker
definitions responsible.

Every claim carries one of these marks:

* **[M]** measured by me on this branch (tip `308247a1b`), with an instrumented
  copy of the extracted checker;
* **[R]** read in the code (file and line given);
* **[I]** inferred, not directly tested;
* **[Q]** quoted from `FINDINGS.md` or `classification.csv`, not re-measured.

Paths of Rocq files are relative to `safechecker/theories/` unless they start
with another package name. Raw profiles, scripts and a running log are in
`/tmp/claude-1004/r141/` (`NOTES.txt` is the log).

## 0. What could not be reproduced or measured

* No hardware profiler: `perf` is disabled on the machine
  (`perf_event_paranoid=4`), and there is no `gdb` or `eu-stack`. All numbers
  come from in-process instrumentation: a `SIGPROF` sampler plus dynamic region
  counters patched into a copy of the extracted OCaml (`-g -inline 0`, so
  absolute times are somewhat pessimistic compared with production).
  A plain stack sampler is useless here because the checker runs inside a
  trampoline (`PFix.orec_inst`); dynamic regions were needed.
* Only one representative per family was profiled, with 60 to 240 s budgets,
  not the 600 s deadline: `link2._proof_40` (tree_omega),
  `balance!_eq_balanceₘ` (tree_equivalence),
  `List.count_offDiag_eq_mul_sub_ite._proof_1_3`, `Nat.even_add._proof_1_1`,
  `Complex.sin_bound._proof_1_4`. The 16 other tree_omega declarations and
  `Nat.odd_add._proof_1_1` were not run; they are assigned to the same
  mechanism by family only **[I]**.
* The dependencies of each target are not proof-checked in my harness (same
  protocol as the other agent's `profile_bench.ml`), so the "environment-size
  amplification" hypothesis of `FINDINGS.md` and the report that isolated
  balance helpers pass in 268 to 504 s but time out in the full run were not
  tested.
* The count of distinct weak-head requests keys a request on the hash and
  size of the term only, not on its local context. For open terms this
  overestimates what a context-aware memo would hit; the factor quoted in
  section 4 is an upper bound on the gain of a whnf memo, not a prediction.
* No Lean kernel timing was taken. Statements about Lean's kernel are from
  memory of `type_checker.cpp` and from `lean-comparison.json` **[I]/[Q]**.
* No fix was implemented. Gains quoted for fixes are either measured with an
  experimental memo table in the scratch copy (stated each time) or inferred.
* The checker binary `pipeline/checker.exe` turned out NOT to be stale: every
  `.vo` it depends on is older than `pipeline/extracted/.stamp`, the diff
  between `06a74bff8` and the tip is a notation rewrite, and `pipeline/` is
  unchanged **[M]**. No Rocq rebuild was needed. The original exported proofs
  were reused from the other agent's prepared groups (copied, read-only
  source), so no re-export was needed either.

## 1. Summary

The five families reduce to three mechanisms.

| Mechanism | Families | Entries | Nature of the fix |
|---|---|---|---|
| A. Whole-context re-validation at every firing of an arithmetic proposal, nested in two layers | list_count_linear, parity_linear, tree_equivalence (about 65% of its time), tree_omega (about 18%) | 7 fully, 56 partly | proof change: thread context evidence; a verdict memo is the implementation-only stopgap but contradicts the caching policy |
| B. No Nat operation rule in weak-head reduction: any closed operand that the syntactic recognizers do not know makes the operation run in unary against a literal | sine_certificate, and a share of tree_omega | 1 fully | proof change in the reduction core (or accelerated candidate verification as a partial step) |
| C. Plain reduction and inference without any cache (no whnf memo, no infer memo on shared subterms, no conversion memo) | tree_omega (the bulk), tree_equivalence (the rest) | 56 + 4 | implementation-only for whnf and infer memo, in the style of `Syntax_sharing` |

Main disagreements with `FINDINGS.md`:

1. tree_omega is NOT primarily a context validation problem. With validation
   made free (experimental memo), `link2._proof_40` still times out at 170 s,
   with 72.6 M reduction steps outside every arithmetic region **[M]**. The
   "context evidence fix" in progress will not unblock the 56 tree_omega
   entries.
2. tree_equivalence is NOT primarily "unfolding/transport order". About 65% of
   its time is context validation triggered by a trivial probe,
   `Std.DTreeMap.Internal.delta =?= 3`, fired 4470 times **[M]**. With
   validation memoized the declaration is accepted in 70 s **[M]**.
3. The sine certificate is correctly described as missing scalar recognition,
   but the problem is more general than projections: any operand that is a
   recursor call stalls the same way **[M]**, and the verification of a
   proposed numeral is itself done by the unaccelerated reference conversion
   **[R]**.

## 2. Mechanism A: whole-context re-validation

### 2.1 The code

* `template-typechecker/TemplateNatContextValidation.v:21`,
  `arithmetic_context_with_backend`: runs `direct_context` (the full typing of
  a local context, `TemplateDirectDeclarationCheck.v:171`) on the WHOLE context
  and then compares codes with `arithmetic_context_same` **[R]**.
* `template-typechecker/TemplateNatStagedContext.v:23`,
  `arithmetic_stage_context`: the production validator, the function above
  with the previous arithmetic layer
  (`TemplateNatWorkerBackend.arithmetic_worker_driver`) as its backend **[R]**.
* `template-typechecker/TemplateNatArithmeticBackend.v:29`,
  `arithmetic_context_validate`: the same shape under the default backend
  (inner layer) **[R]**.
* Every proposal of the outer layer
  (`template-typechecker/TemplateNatContextStage.v:152-383`:
  `arithmetic_compare_proposal`, `arithmetic_boolean_proposal`,
  `arithmetic_boolean_head_proposal`, `arithmetic_local_boolean_head_proposal`,
  `arithmetic_closed_certificate`, `arithmetic_worker_compare_proposal`, ...)
  starts, once its syntactic test passes, with
  `direct_bind (arithmetic_stage_validate ... context)`. The inner layer has
  the same pattern at `TemplateNatArithmeticBackend.v:56`,
  `TemplateNatBooleanBackend.v:26`, `TemplateNatWorkerBackend.v:33`,
  `TemplateNatLocalBooleanHeadProposal.v:52`,
  `TemplateNatBasicBooleanHeadProposal.v:57`,
  `TemplateNatClosedCertificate.v:94`,
  `TemplateNatCharacterBooleanHeadProposal.v:28`,
  `TemplateNatBooleanHeadProposal.v:55` **[R]**.
* The proposals are chained by fall-through, so one request can validate the
  same context several times **[R]**.
* `utils/theories/CertifiedShortcut.v:14`, `shortcut_body`: the extracted code
  builds `proposal a` twice per selected request (once for `.defined`, once for
  `.value`), so the eager prefix of each proposal (reification, request tests)
  runs twice **[R]**; confirmed by counters: proposals built = 2 x proposals
  forced (230,730 against 115,365 on the list-count helper) **[M]**.

### 2.2 The complexity

Let n be the length of the local context, V(n) the cost of typing it, and k
the number of arithmetic firings in the proof. The cost is k x V(n) instead of
V(n) once, and it is nested: while the outer layer types the context, each
arithmetic request met in a hypothesis type fires an inner proposal, which
re-validates the context PREFIX with `arithmetic_context_validate`. So one
outer validation costs about sum over the k' inner firings of V(prefix), and
V itself is far more expensive than typing the same hypotheses in the proof,
because inside validation the hypothesis types are checked under the inner
drivers, whose own proposals again validate. Nothing is memoized: the same
context (physically the same OCaml value) is validated again and again.

### 2.3 Evidence **[M]**

Region names: S2 = `arithmetic_context_with_backend` (outer), S1 =
`arithmetic_context_validate` (inner). Budgets are per body check.

| Target | Budget, result | Time in S2 | S2 calls (distinct contexts) | Context length | S1 calls (distinct) |
|---|---|---|---|---|---|
| list-count `_proof_1_3` | 60 s, timeout | 58.85 s | 49 (8) | 5 to 21 | about 1640 (7) |
| `Nat.even_add._proof_1_1` | 60 s, timeout | 58.08 s | 10 (4) | 13 to 29 | 34 (3) |
| `balance!_eq_balanceₘ` | 60 s, timeout | 38.72 s | 1934 (44) | 23 to 44 | 2572 |
| `link2._proof_40` | 60 s, timeout | 10.92 s | 2951 (2) | 15 | 396 (1) |
| `Complex.sin_bound._proof_1_4` | 60 s, timeout | 0.74 s | 3869 (mostly empty context) | 0 | |

Controls:

* list-count with all acceleration disabled (`no-native`): accepted in 2.23 s
  (322 k reduction steps). `FINDINGS.md` gives 2.0955 s: confirmed.
* list-count with an experimental memo of validation verdicts keyed on the
  physical context: accepted in 14.35 s (S2 12.06 s over 10 distinct
  contexts). So about 1.2 s per DISTINCT context of 10 to 20 binders, against
  2.2 s for the whole proof without acceleration: a single validation is
  already too expensive, which is the nesting effect of 2.2.
* parity with the same physical memo, 150 s: still a timeout, S2 144 s over 10
  distinct contexts, S1 126 s, with 105 structurally equal contexts missed by
  the physical key. Each distinct validation of a 13 to 34 binder context costs
  over 10 s. With a structural key: accepted in 74.6 s, of which 66.8 s are
  still the outer validation of about 10 distinct contexts (112 of the 127
  calls are on one context of length 34) and 7 s are the proof proper. So for
  parity even a perfect memo leaves the declaration slow: the single
  validation is the cost, and only removing it (A1) helps.
* On the list-count helper, 5.4 M of the untyped steps happen in
  `B > S2 > A > S1` (outer proposal, outer validation, inner proposal, inner
  validation), and only 108 of about 6000 samples are outside every arithmetic
  region.

### 2.4 Verdict on `FINDINGS.md`

* list_count_linear and parity_linear: reading CONFIRMED (time is in staged
  context validation; 47.70 s and 46.67 s quoted, 58.85 s and 58.08 s
  measured here at 60 s). Refined: it is not a few expensive validations in
  sequence but the same handful of contexts validated repeatedly, with a
  second validation layer nested inside.
* tree_equivalence: published reading (unfolding and transport order)
  REFUTED as primary cause; it belongs here for about 65% of its time. All
  1934 outer validations come from conversion probes, and the compare log
  holds 4470 x `Std.DTreeMap.Internal.delta =?= 3` and 4467 x
  `OfNat.ofNat Nat 3 _ =?= 3`: the probe fires on a numeral constant, and
  each firing validates a 23 to 44 binder context (about 20 ms each).
* tree_omega: staged validation share CONFIRMED (12.36 s of 59.1 s quoted,
  10.92 s of 60 s measured) but it is not the cause of the timeout (section 4).

### 2.5 Fixes

A1. Thread context evidence (the fix the other agent has in progress). The
proposals receive a proof that the context is well formed (it has just been
typed by the caller: Lean's kernel does the same by construction, binder
domains are checked on introduction and never again) instead of recomputing
it. This removes S2 and S1 entirely. Proof change: the correctness class
`arithmetic_context_validation_correct` and each `*_sound` lemma of
`TemplateNatContextStage.v` (ProofStage0 to 8) and of the eight inner files
take the evidence as a hypothesis in place of `arithmetic_context_validated`;
the request type or the driver interface (`template_shortcut_driver`,
`TemplateCertifiedStrategy.v:7`) must carry it. Expected gain: list-count to
about 2 s, parity to at most the no-native time (40.97 s and 26.95 s quoted,
probably much less with acceleration), `balance!_eq_balanceₘ` to under 60 s
**[I]** from the memo experiments.

A2. Implementation-only stopgap: memoize the verdict of
`arithmetic_stage_validate` and `arithmetic_context_validate` per (environment,
context) at extraction, as is done for `Syntax_sharing`. Measured gains: list-count
accepted in 14.35 s, `balance!_eq_balanceₘ` accepted in 70.2 s (5797 hits for 110
computed). It needs a structural key (physical identity misses about a quarter
of repeats on parity) and it CONTRADICTS the stated policy in
`pipeline/numeral_candidate_cache.ml` ("Never cache a typing or conversion
decision"). I do not recommend it beyond an experiment.

A3. Cheap and independent: do not fire on trivial numerals. The probe selector
(`arithmetic_all_terms_selected`, `TemplateNatWorkerBackend.v:256`) excludes
small literal expressions but not a small constant such as `delta` compared
with a literal. Declining when one side is a literal at most 16 and the other
unfolds in one step to a small numeral would remove the 4470 firings of
tree_equivalence. Pure selection change; selectors are not part of soundness
**[R]**, so no proof beyond totality bookkeeping **[I]**.

A4. Build each proposal once in `shortcut_body` (bind it with a `let` in the
Rocq definition, `CertifiedShortcut.v:14`). Implementation-level refactor with
a trivial equation; halves the 7.65 M to 26 M declined-proposal overhead seen
on tree proofs (5 to 15 s per minute of run time there) **[M for the overhead,
I for the gain]**.

## 3. Mechanism B: Nat operations run in unary (sine_certificate)

### 3.1 The exact stall **[M]**

`Complex.sin_bound._proof_1_4` is a `grind` commutative-ring certificate. The
declared type checks in 0.029 s. In the body, inference stops at 278,120
inference calls (the same frozen value as in `FINDINGS.md`) and the checker
then stays in one conversion:

1. `Lean.Grind.CommRing.Stepwise.kronOk_k 6 10 0 p1 p E ls =?= true`
2. inside it, `Int.beq' (Poly.kron_k 6 10 ..) (Int.add_k ..) =?= true`
3. inside it, `Mon.code_k 10 (Mon.mult ..) =?= 100003`
4. then a countdown: `(fix ..) (Nat.mul (Power.k ..) (Nat.pow 10 ..)) =?=`
   100002, 100001, ..., one compare per unit, exactly 1128 weak-head requests
   per unit.

One monomial code therefore costs about 100003 x 1128 = 113 M weak-head
requests, about 5 minutes at the observed 380 k requests per second **[M for
the rate, I for the extrapolation]**; the certificate has several. Staged
context validation is 0.74 s (0.68 s quoted): confirmed irrelevant here.

### 3.2 Why acceleration does not fire **[R]**

* Weak-head reduction has no native Nat operation.
  `template-cumulativity-checker/TemplateConversionPartial.v:347-374`
  (`whnf_step`) and `:302` (`p_application_step`) know beta, delta, iota, fix,
  projections and quotient steps only; a literal is exposed one successor at a
  time (`template/theories/Ast.v:338`, `native_nat_constructor`).
* Acceleration exists only as proposals that intercept a request whose two
  sides REIFY syntactically. Recognition is by name and shape
  (`template-typechecker/TemplateNatArithmeticEvaluator.v:31` and following,
  `arithmetic_parse_operand_mode` at `:356`). A closed operand that is not an
  arithmetic expression must receive a numeral candidate from
  `arithmetic_computed_scalar_candidate` (`:238`), which knows `Int.natAbs`,
  `Mon.degreeOf_k`, `Mon.code_k` on syntactic numerals, four projections
  (`:331`) and wrappers whose body ends in a variable or a numeral (`:226`).
  `Power.k (Power.mk 5 1)` and the recursor hypothesis `ih` of `Mon.rec` get
  no candidate, so the request is declined.
* Even when a candidate exists (the `Mon.code_k` decoder does propose 100003),
  it is verified by `arithmetic_checked_numeral`
  (`template-typechecker/TemplateNatCheckedNumeral.v:24-31`), which calls the
  plain reference conversion `isconv_template_split` in the empty context: no
  acceleration inside the verification. That conversion unfolds `Mon.rec` to
  `Nat.add (Nat.mul pw.k (Nat.pow 10 pw.x)) ih` and falls into the unary
  recursion above.
* Each arithmetic operation node also re-validates the defining equations of
  the operation by conversion at every use
  (`TemplateNatAdditionFrameValidation.v:29`,
  `TemplateNatMultiplicationValidation.v:40`,
  `TemplateNatPowerValidation.v:40`). Measured: about 3550 repetitions of each
  of the four `Nat.ble` equations, and similar counts for `Nat.add` and
  `Nat.beq`, before the stall.

### 3.3 Minimal reproducers **[M]**

Lean files in `/tmp/claude-1004/r141/lean/` (`S1.lean`, `S2.lean`, `S3.lean`),
production checker, whole export including dependencies:

| Statement (all `:= rfl`) | Result |
|---|---|
| `Nat.add (Nat.mul 1 (Nat.pow 10 5)) 3 = 100003` (literals only) | 0.03 s |
| `Mon.code_k 10 (.mult ⟨4,1⟩ (.mult ⟨0,3⟩ .unit)) = 10003` | 25.9 s |
| the same with `⟨5,1⟩` and `100003` | timeout (60 s) |
| `Nat.mul (Pw.k ⟨4,1⟩) n = n` for n = 500, 1000, 2000, 4000, 8000 | 0.40, 0.77, 1.51, 3.15, 6.83 s |
| `Nat.add (Pw.k ⟨5,3⟩) n = n + 3` for n = 1000, 4000, 8000 | 0.20, 0.75, 1.57 s |
| `Nat.add 100000 (Pw.k ⟨5,3⟩) = 100003` (recursion on the small argument) | 0.03 s |
| `Nat.add (idn 3) 100000 = 100003` with `def idn n := n` | 0.02 s |
| `Nat.add (sumk [1,2]) 100000 = 100003`, `sumk` a `List.rec` sum | timeout (40 s) |
| `Nat.mul (sumk [1,1]) 100000 = 200000` | timeout (40 s) |

Here `structure Pw where x : Nat; k : Nat`. The cost is linear in the VALUE of
the literal (0.2 to 2.5 ms per unit depending on the operation), that is,
exponential in its size. Lean compiles each file in about 0.2 s.

### 3.4 What Lean's kernel does **[I], partly [Q] from `lean-comparison.json`**

`reduce_nat` is part of weak-head reduction and of lazy delta reduction: for a
supported head (`Nat.add`, `sub`, `mul`, `div`, `mod`, `gcd`, `beq`, `ble`,
`pow`, `log2`, bitwise and shifts) at exact arity it weak-head reduces both
operands and, when both are literals, computes with GMP. It never needs the
operand to be syntactically recognized. Rocq4All lacks exactly this rule.

### 3.5 Fixes

B1 (the real fix). A Nat operation rule in `whnf_step`: when the head is a
registered operation, weak-head reduce the operands and, if both are literals,
return the computed literal. Soundness comes from operation frames (the
defining equations already validated by the `*FrameValidation` files)
established ONCE per environment and carried as evidence, in the way
retroknowledge is. Proof change in the reduction core: soundness of
`whnf_step` and whatever depends on its case analysis (I found
`whnf_step_prefix`, `TemplateConversionDeltaFreeTotality.v:719`, by grep; the
full list was not established), plus termination or fuel accounting for the
operand reductions. Expected gain: sine accepted; it also removes the per-use
equation re-validation and makes most of the reify layer redundant **[I]**.

B2 (partial, smaller). Verify candidates with an accelerated conversion
instead of `isconv_template_split` at `TemplateNatCheckedNumeral.v:29`, and
add projection-of-constructor and recursor-step candidates. `numeral_check` is
a parameter of `arithmetic_evaluate_with` whose soundness only needs
`numeral_sound` **[R]**, and candidates are untrusted, so the recognizer part
is proof-free and the verifier part needs one soundness lemma. It does not
help the recursor hypothesis `ih` unless the evaluator recurses through
`Mon.rec` itself, so it is recognizer chasing: each new certificate shape will
need another recognizer **[I]**.

## 4. Mechanism C: reduction and inference without caches (tree_omega)

### 4.1 Evidence **[M]**

`link2._proof_40`, 60 s: 4577 of 6001 samples are outside every arithmetic
region; 20.7 M local reduction steps; only 631 conversion compares in total,
the last one at weak-head request 2.03 M, followed by more than 17 M requests
without a new compare. With validation memoized (170 s): still a timeout, S2
0.012 s, 72.6 M reduction steps at top level, inference only 213 k calls, and
26.3 M declined proposals costing 15.5 s of pure selection overhead.

The stalled conversion relates the stated and inferred types of an omega
fact: `0 ≤ LinearCombo.eval (lc1 - lc2) (Coeffs.ofList [↑(size ..), ..])`
against `0 + Coeffs.dot [0, -1, 0, ..] (Coeffs.ofList [..]) ≥ 0`. These are
OPEN terms (the atoms are tree sizes), with small integer coefficients. The
reducer evaluates `LinearCombo` and `Coeffs` operations symbolically:
`List.zipWith`, `List.foldr`, `Int.add`, `Int.mul`, `Int.neg` matchers,
`Int.natAbs`, a well-founded `Nat` recursion (1251 `WellFounded.Nat.fix`
unfoldings), and `Nat.add`, `Nat.mul`, `Nat.ble` on the literals 0, 1, 2, 3
through `Nat.rec` and `brecOn` (241 k `Nat.rec` unfoldings, 103 k literal
peelings, all of at most 3 bits). The identical sequence of about 40 delta
steps repeats with period 1074 requests.

Synthetic reproducer (`/tmp/claude-1004/r141/lean/O1.lean`):

```lean
theorem o3 (a b c : Nat) (h1 : a + 1 ≤ 3 * b) (h2 : b ≤ 3 * c + 1) :
    a ≤ 9 * c + 3 := by omega
theorem o4 (a b c d : Nat) (h1 : a + 1 ≤ 3 * b) (h2 : b ≤ 3 * c + 1)
    (h3 : c + d ≤ 5) (h4 : a + b + c + d + 1 = 3 * d) : a ≤ 200 := by omega
```

`o3._proof_1_1` alone: accepted in 4.0 s, 687 k reduction steps, 18 k
inference calls. `o4._proof_1_1` alone: timeout at 90 s, 28.0 M reduction
steps at top level, 1.28 s of context validation (2142 calls on one context
of length 9), 10.4 M declined proposals. A four-variable omega proof with one
equality is enough to exceed any reasonable budget; no tree structure is
needed. In the `o3` trace, 350,305 weak-head requests on non-values cover only
23,968 distinct terms when printed at depth 9, and 2218 terms requested at
least 20 times account for 290,879 requests: a repetition factor of about 15.

On the real helper `link2._proof_40` (40 s run, keys = hash and size of the
requested term): 12,521,117 weak-head requests for 74,038 distinct keys, a
repetition factor of 169. The distribution is extreme: 156 keys receive
4.47 M requests (over 10,000 each), 1657 more receive 5.73 M, and 54,022 keys
are requested fewer than 10 times.

### 4.2 Root cause

* No memo of weak-head normal forms. `whnf_step`
  (`TemplateConversionPartial.v:347`) is a pure function of (context, term)
  and is re-run on every occurrence. Arguments are substituted unevaluated
  (call by name), so a certificate component used m times in a fold is reduced
  m times. The hash-consed syntax (`pipeline/syntax_sharing.ml`) makes the
  occurrences physically equal but nothing exploits that for reduction
  **[R]**.
* Small-number arithmetic is deliberately excluded from acceleration
  (`arithmetic_small_request_hint`, `TemplateNatWorkerBackend.v:199`, and
  `arithmetic_all_selected`, `:250`) and anyway cannot apply to open terms in
  which the Nat operations appear under `Int` matchers. So every `Int.mul` on
  coefficients runs `Nat.mul` through `brecOn` **[R]**.
* The driver still offers every request to the proposal chain: 7.65 M (60 s)
  to 26.3 M (170 s) declined proposals, each built twice (A4) **[M]**.
* The expanded occurrence counts of `classification.csv` (0.3 to 2.2 M
  occurrences for a few thousand distinct nodes **[Q]**) are not where the
  time goes for omega helpers: inference is 213 k calls once validation is
  removed. Sharing is preserved by import, translation, lift and
  substitution (hash-consing plus memo tables in `syntax_sharing.ml`
  **[R]**); it is lost in REDUCTION (no whnf memo) and, for
  tree_equivalence, in INFERENCE (no infer memo).

For tree_equivalence the residual 54 s of the memoized run is inference:
5.50 M calls of `template_direct_infer_terms` for 31,295 distinct body nodes
**[Q]**, about 176 calls per distinct node **[M]**.

### 4.3 Verdict on `FINDINGS.md`

"Repeated cast and telescope views, stalled Nat reductions" is a fair symptom
description, and "disabling acceleration alone still exceeds 60 s" is
consistent with my memo experiment. But the stated priority 1 (thread context
evidence plus view reuse for omega) will not unblock this family: REFUTED as a
sufficient fix by the 170 s memoized run. The missing piece is a reduction
cache and native small arithmetic.

### 4.4 What Lean's kernel has that Rocq4All lacks **[I]**

* a `whnf` cache and a `whnf_core` cache keyed on the expression (pointer
  hash), valid because local variables are free variables with their own
  identity; Rocq4All: none;
* an `infer` cache keyed the same way; Rocq4All: none (hence 176 inferences
  per distinct node on `balance!_eq_balanceₘ`);
* a definitional-equality cache (union-find of proved equal terms) and a
  failure cache; Rocq4All: none (hence 4470 identical `delta =?= 3` compares
  and about 3550 repetitions of each `Nat.ble` equation);
* GMP Nat operations inside whnf for literals of any size, including the
  small ones met in omega coefficients; Rocq4All: proposals only, small values
  excluded;
* lazy delta reduction by definitional height with same-head argument
  comparison first; not investigated here.

### 4.5 Fixes

C1. Weak-head memo. Keep the verified `whnf` as the reference and substitute
at extraction a memoized version keyed on (context identity, hash-consed term),
exactly the `Syntax_sharing` pattern (`SyntaxSharingExtract.v`: reference
definition, efficient version, equality by construction of a pure function).
For closed terms the key is the term alone. It returns a term, an observation
of a pure function, so it is compatible with the caching policy. For open
terms the context must enter the key (or the memo is restricted to terms whose
free variables have no body, where the result depends on the context only
through let-bound variables) **[I]**.
Implementation-only if the driver exposes whnf as a function call; the present
request-and-trampoline structure (`Rocq_request_whnf` handled by `step`) may
need a small refactor with a proved equation so that a completed whnf result
can be recorded **[I]**. Expected gain: bounded above by the repetition
factor, 169 on `link2._proof_40` and about 15 on `o3` **[M for the factors, I
for the gain]**: many repeated requests are on values, which are cheap, so the
real gain is smaller but should still be more than an order of magnitude.

C2. B1 also applies here: with a native rule, `Nat.mul 3 1` inside `Int.mul`
is one step instead of a `brecOn` unfolding of about a thousand requests.
Together with C1 this is what Lean does.

C3. Infer memo on physically shared subterms under the same context (same
pattern as C1). Targets tree_equivalence's residual 54 s and the 0.3 to 2.2 M
expanded occurrences of the tree helpers. Implementation-only in principle
**[I]**.

C4. A4 (build proposals once) and a cheaper pre-filter before the proposal
chain: 15.5 s of 170 s on `link2._proof_40`.

## 5. Ranking

By entries unblocked per unit of effort; "unblocked" is inferred except where
a memo experiment is cited.

1. C1 whnf memo (implementation-level, moderate): targets 56 tree_omega
   entries; needed in any case. The measured repetition factor of 169 on
   `link2._proof_40` makes this the largest single lever. A prototype in the
   scratch copy (memo in the extracted `step` for `Rocq_request_whnf`) would
   confirm the gain before any Rocq work.
2. B1 native Nat rule in whnf (proof work in the reduction core, large):
   unblocks sine (1 entry) for certain, contributes to the 56 omega entries,
   and removes the need for most recognizers and for per-use frame
   validation. C1 and B1 together are the structural answer.
3. A1 context evidence threading (proof work in the arithmetic stage, medium,
   already in progress elsewhere): unblocks list_count_linear (1) and
   parity_linear (2, accepted at 75 s with a structural memo and still 67 s
   of validation, so only real threading makes it fast), and most of
   tree_equivalence (4, accepted at 70 s in the memo experiment). 7 entries, none of the 56.
4. A3 and A4 (selection and construction, small): A3 alone removes the 4470
   probe firings of tree_equivalence; A4 saves 5 to 10% everywhere.
5. C3 infer memo (implementation-level, moderate): finishes tree_equivalence
   and protects against the large-DAG tree helpers.
6. B2 more recognizers and accelerated candidate verification (small to
   medium): only if B1 is postponed.

If B1 is done, A1 loses most of its urgency for correctness of design (the
proposals that validate contexts would largely disappear), but not for these 7
entries today.

## 6. Reproduction

Everything is in `/tmp/claude-1004/r141/`:

* `inputs/<group>/Targets.ndjson` and `n0.bin` (target names), copied from the
  other agent's prepared exports;
* `instr.py` (patches a copy of `pipeline/_build`), `mk.sh lib`,
  `mk.sh exe bench`, `run.sh EXE GROUP NAMES LABEL SECONDS [ENV=..]`,
  `summ.sh LABEL`;
* environment switches: `MEMO=1` (validation memo), `PERF_DRIVER=no-native`,
  `CMP_LOG=file`, `WHNF_TRACE=N`, `DELTA_FROM=n`, `WHNF_DEDUP=1`;
* `lean/ex.sh`, `lean/chk.sh` and `lean/S1.lean`, `S2.lean`, `S3.lean`,
  `O1.lean` for the synthetic reproducers;
* `out/` for logs and profiles, `NOTES.txt` for the running log.
