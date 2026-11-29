# Classification of collected CSLib timeouts

The completed bounded-audit collection recorded **64 unchecked specializations of 22 source declarations**. Seven names were seeded from earlier real timeouts; 57 newly exhausted the 600-second deadline in this run. All 57 new timeouts are in `Std.DTreeMap`. This is a classification of the collected failures, not a completed scan of all CSLib/Mathlib declarations.

| Family | Timeout entries | Source declarations | Evidence and likely bottleneck |
|---|---:|---:|---|
| DTreeMap generated Omega helpers | 56 | 17 | Large certificate DAGs, repeated arithmetic context validation, structural type views and constructor-telescope work. Current profiles cover a rotation helper and `link2._proof_40`; extending that diagnosis to every sibling remains a family inference. |
| `balance!_eq_balanceₘ` | 4 | 1 | Large implementation/case-split equality proof: 31,295 distinct nodes, 6,913,489 expanded occurrences. Separate current profile spends substantial time in context/type traversal; declared-type check itself takes 0.000587s. |
| `Nat.even_add` / `Nat.odd_add` helpers | 2 | 2 | Arithmetic acceleration/context-validation overhead in reflected linear proofs. Current even-helper profile spends almost the entire window inside staged/nested context validation. Disabling acceleration checks its original body in **40.969849s**. Earlier independent odd-helper no-native control took26.946077s. |
| `List.count_offDiag_eq_mul_sub_ite._proof_1_3` | 1 | 1 | Same avoidable acceleration/context-validation pattern, independently measured. Current default profile exceeds60s; identical original body with acceleration disabled accepts in **2.095526s**. |
| `Complex.sin_bound._proof_1_4` | 1 | 1 | Different failure: outer inference stalls while reference `Nat` reductions keep growing. Previous actual-WHNF capture contains computed `Power.k` projection inside Nat.below recursion. Missing checked scalar/projection recognition is the best-supported lead; it is not repeated context-validation overhead. |

The suffixes `@0/@1/@2/@3` are universe-specialized translations, not64 independent mathematical lemmas. Their typing contexts differ, so acceptance cannot simply be copied across them. Six other specializations of these same tree helpers did complete, but only in582–596seconds; they are additional near-deadline cases, not fast successes.

## Current representative profiling

All new profiles use production revision06a74bff8, original exported proof bodies/types and fresh exact translated-source caches. Dependency views are imported/canonicalized, **not proof-replayed**. No original collector assumptions were inserted into exports. The old collection used5425c8e65; this work does not claim a fresh600s validation of every specialization.

* `link2._proof_40`: at59.1s, about3.27million inference constructions and26.3million local reduction steps. Staged context validation accounts for12.36s and3.14million of those inference constructions. Sampled stacks additionally show repeated pure cast views, list traversal and retained conversion. Disabling acceleration alone still exceeds60s.
* `balance!_eq_balanceₘ`: at56.9s,4.77million inference constructions. Staged validation accounts for35.39s and3.27million inferences. This proof is much larger than the standalone arithmetic helpers and needs both validation and structural-conversion work addressed.
* List-count helper: by55.2s,47.70s in completed staged validations plus an active6.38s validation; nested preceding validations overlap those times and must not be added. Its no-native control accepts in2.10s.
* Even helper: by56.3s,46.67s completed staged validation plus an active7.80s; the no-native control accepts in40.97s. This is a scheduling/validation cost problem, not evidence that native arithmetic itself is wrong.
* Sine helper: inference constructions freeze at278,120 while local steps grow from7.24million at24.5s to23.32million at59.5s. Staged validation totals only0.68s. Another context-validation tweak is unlikely to repair this one.

The tree arithmetic proofs have roughly0.3–2.2million expanded occurrences from a few thousand distinct nodes, despite small explicit source numerals. Exact AST sharing reduces memory but does not eliminate repeated typing/telescope/view work.

## Priorities

1. **Highest aggregate impact:** the56 Omega entries. Thread already-established well-formed-context evidence through the arithmetic stages, investigate exact pure cast/telescope-view reuse, and factor repeated closed certificate data through checked helpers. Preserve actual function/carrier/context validation; do not add an unproved typing/verdict cache.
2. **Clearest immediate scheduling win:** the list-count and parity helpers. Their native-bypass controls work. Develop a narrower cost/eligibility policy with existing forgery, arithmetic, Unicode and prior-regression controls; globally disabling acceleration is not a production recommendation.
3. **Large tree-equivalence proof:** investigate implementation-unfolding/transport order and shared structural views separately from the Omega leaves. Test against its full surrounding environment: isolated balance helpers previously passed268/504s yet still timed out in the full run.
4. **Sine:** follow the stalled scalar computations, add only independently checked record-projection/operand candidates, and profile the next certificate after each repair. Current evidence does not establish that one extra hint completes the whole theorem.

Minimal exports have smaller environments than the full run. The source also contains repeated linear Boolean-carrier discovery scans; environment-size amplification is a plausible additional factor to measure, not a confirmed exclusive cause from these samples.

## Separate incidents and safeguards

`Lean.Elab.InfoTree.rec_4` was rejected in0.17s, and the collector later hit its memory safeguard. Neither is one of the64 deadline entries. A newer nested-helper importer fix is already in the current branch; this classification does not claim a new full-library acceptance.

Profiles were bounded at4GiB address space,3GiB sampled RSS and8GiB host-memory reserve, with no core dumps, explicit wall/CPU bounds and process-group-only cleanup. Observed memory stayed far below the guard. Production files, retained native draft and collector results were preserved; no checker or collector was restarted or modified.

`classification.csv` lists all64 entries and their masks; `classification.json` records all22source groups, exact source DAG statistics, controls, profile samples, provenance and evidence confidence. Reproduce exports with `prepare.py`, structural analysis with `source_summary.py`, and regenerate the report data with `classify.py`.
