# R194: cost of threading the zeta-image container lookup (mechanisms A/B/C)

Measurement run only: no theory file in the repository was changed. Every experiment ran in
scratch copies of `setmodel/` (`ex1` = A1, `ex2` = A2). Archives are in `design/r194/`.
Tags: [M] measured, [I] inferred, [G] guess.
Machine during all timings: load average 2.8-3.2 on 32 cores. Other users' jobs were running;
no build of mine ran at the same time as a timing.

## Variants

- **A1** [M built]: `mvp_container` (NestedMvpCompile.v, Section Compile) becomes
  `Some (if mvp_has_letb c then match mvp_zeta_block k.1.1 c with Some c' => c' | None => c end else c)`.
  Compile gains `From MetaRocq.SetModel Require NestedMvpZeta.` There is no cycle, but Compile now
  loads PCUIC typing modules transitively [I].
- **A2** [M built]: the same, but the `has_letb` scan is an early-exit, `if`-based fixpoint
  (`r194_ex`). `existsb`/`orb` are eager under vm (call by value); this version is lazy. It is the
  cheapest lazy form at definition level. A block with no let-in is still scanned in full, so the
  common path cannot be shortened [I].
- Broken proofs were stubbed with `Proof using <HEAD's suggested list>. exact (axiom). Qed.`
  The `Proof using` list comes from compiling HEAD with `Set Suggest Proof Using`. Without it,
  the section abstraction changes and the `mvp_ag_ty` wrappers in CtorTyping break, which produced
  cascade artefacts in the first two attempts; those were discarded. Stubs affect proofs only,
  never vm evaluation. Full diff: `r194/experiment-A1.diff.txt`; A2 delta:
  `r194/experiment-A2-compile.diff.txt`.

## T1 results

(i) **Protected gate evaluation: `ModelNestedEnvTests` compile** [M]
(`r194/compile-times-envtests.txt`; 3 interleaved rounds; each variant against its own `.vo`
closure; default GC):

| variant | r1 | r2 | r3 | mean | vs head |
|---|---|---|---|---|---|
| head (worktree, HEAD de03c2ae9) | 110.90 | 110.06 | 110.33 | 110.43 | |
| A1 | 110.70 | 109.09 | 111.05 | 110.28 | -0.1% |
| A2 | 109.25 | 109.38 | 109.11 | 109.25 | -1.1% |

Peak RSS is about 2.03 GB in all three. The protected gate shows no cost within noise (well under
the 3% aim) [M]. The file compiles under A1 and under A2, so all 481 `vm_compute` assertions keep
their HEAD values [M].

(ii) long-test-cs gate parts: not measured. It would need the whole long-test tree rebuilt over a
stubbed A tree. The native line was used instead, as the brief allows.

(iii) **Native line** [M] (`r194/native-lines.txt`; `OCAMLRUNPARAM=o=120`; 3 interleaved rounds).
- Setup: HEAD real extraction (`ty-head.exe`) against `tyA1.exe`, which is the same extraction
  with `mvp_container` in `NestedMvpCompile.ml` patched to the A1 body. That is the faithful
  extraction of A1 [I].
- Both variants print the identical line:
  `gate r=true [1111111011110111111111111011111111] fails={7,12,25}` /
  `cert r=true [1111111110111111111111111111111] fails={9} nkeys=21 keyfails={}`.
  Medians: head 16.1/7.4 s, A1 16.3/7.4 s (within run-to-run spread, 16.0-16.5 s).
- **No bit moved: (A) is value-neutral on the native line [M]**, and on the 481 env tests [M].
- A2 was not built natively. OCaml's `(||)` is already lazy, so the A2 extraction behaves the same
  as A1 [I].
- Why neutral [I]: the recognisers (`mvp_iocc`, `mvp_iocc_ix`) read `lookup_global` plus
  `mvp_icontainer` directly, and `mvp_icontainer` refuses let-in constructor arguments. So the
  keys are unchanged, and every key container has no let-in, which makes the image equal to the
  raw block.

(iv) **Proof sites that break** [M count, I classes] (`r194/sites-A1.txt`). This covers only the
58-file closure of ModelNestedEnvTests. The whole real-all was not run.
17 proofs break, all of them Qed:
- Target 724 `mvp_occurrence0_ok`, 773 `mvp_occurrence_ok`, 1807 `mvp_original_field_valid`,
  2684 `mvp_orig_inst_ixb_of_old`, 8303 `mvp_copy_okb_capfree`.
- CtorTyping 1842 `mvp_key_levels`, 1890 `mvp_key_consistent`, 2386 `copy_declared`,
  4556 `orig_occ_typed_g_tb_ag_cv`, 6407 `orig_occ_typed_g_ag`.
- SourceTransfer 324 `container_field_transfer`.
- TauSource 2864 `tau_container_field_transfer_core`, 3044 `tau_inner_copy_ref`.
- Env 912 `mvp_keys_container_ok`, 915 `mvp_occ_key_certb`, 957 `mvp_occurrences_okb_bounded`,
  1061 `tau_container_free_typed`.

Classes [I], read from the error messages ("Unable to unify Some cmd with Some (if mvp_has_letb …)",
"Found no subterm matching if mvp_has_letb …", "No applicable tactic", congruence):
- **R, raw-lookup shape: 11.** Target ×5, SourceTransfer, TauSource ×2, Env 912/915/957. An
  `icontainer`/no-let fact is in scope. Each needs one rewrite lemma, e.g.
  `mvp_icontainer c -> mvp_container k = Some c <-> lookup = Some (InductiveDecl c)`, or
  `mvp_container_z_noletb`. Cheap: about 5-15 lines each [G].
- **D, declared/typing: 6.** CtorTyping ×5, Env 1061. These consume `declared_minductive` of the
  container, so they need the disjunction (`container_decl_z`) or a no-let side fact threaded in.
  Under A, the no-let fact is available wherever `icontainer` is, which may reduce them to class R
  [I]. Otherwise this is step-2 work (`mvp_zeta_on_inductive`).
- Outside the closure: R193 listed further unfold sites (BornOrc, BornHcorr ×5, BornTau ×3,
  TauSourceG ×4, BornChecks, CtorTypingIx, BornOrigIx, BornTyping, more Env/TauSource lines).
  Extrapolating from the ratio inside the closure (17 broken of the ~19 that R193 listed there),
  real-all would break about 30-35 proofs [I]. Not measured.
- Rebuild cost per edit of Compile [M]: about 320 files for real-all; 58 for the
  ModelNestedEnvTests closure.

## T2: refined estimates by reading (B, C) [I]

**(B) split the lookup env from the typing env in the born proof layer.**
- Checker code is unchanged, so it has no effect on the protected gate [I].
  `mvp_kkbx_stepchk` already passes `D := Σ0.(declarations)` to every check; `mvp_bshare_ix_old`
  reads `Σ0` separately.
- Files [M, grep/wc]: 17 files hold both `mvp_container` and the `wf Σr`/`wf (mk_global_env …)`
  typing env: BornKbxTau, BornKbxNp, BornArgs, BornInst, BornOrc, Env, BornNp, BornArgsAr, TauNp,
  TauSourceG, TauNewIndG, TauNewInd, TauSource, NestedMvpBodyCheck, BornArgsArX, BornBlock,
  BornHcorr. The wider born layer adds BornEnv, KKBornFoldIx, BornCert, BornAr, BornFold,
  BornFoldK, KKBornFold, BornPkAr, BornPass, BornWf, BornStep, BornKargs, BornCertAr, KKBorn,
  KKBornFinal, FinalU/U2/U3, BornKbx, BornGate. That is about 28-35 files and ~7.3k lines in the
  core born files (R193's "~30k lines" counted the wider set).
- Hypotheses to generalise: the section variable `rest` splits into `rest` (typing) and `D`
  (lookup).
  - `born_hk_decl/inst/free/caps/hcu` (BornOrc) get stated over `mvp_container D k`.
  - Every `hk_*` section hypothesis in BornDen/DenMv/Tau/Np/Block/KbxNp/KbxTau gets the same
    change.
  - The keys and `stepchk` facts get instantiated at `D := zenv rest` (or `D := rest` for the old
    gate).
  - A bridging hypothesis is needed: `forall k cmd, mvp_container D k = Some cmd -> container_decl_z rest k.1.1 cmd`.
- Riskiest point: each soundness lemma that turns a `D`-lookup into `declared_minductive Σr`
  through `wf Σr`. With `D ≠ rest`, `wf` says nothing about `D`. Every use of `wf Σr` for
  container facts (universe levels, consistent instances, `on_inductive` of the container) must go
  through the bridge and the zeta typing lemma. CtorTyping/BornTyping are the deep consumers.
- Size: 900-1800 lines [G]; 2-4 runs [G] (R193: 2-4).

**(C) a 22nd `mvp_hxf` switch (`mvp_zx`) read by `mvp_container`.**
- `mvp_container` gains the (already in scope) implicit `hxf`. 136 of the 140 files that use
  `mvp_container` already have `hxf` in scope [M grep]. Sites without one elaborate with the
  default `mvp_hx_off` (zx=false).
- Edits: the 23 `mvp_fx :=` instance literals in NestedMvpIContainer and 4 in ModelNestedEnv;
  9 test files declare hxf instances.
- With zx=false the definition is the HEAD one behind one boolean test, so it is value-neutral and
  costs nothing [I]. Not measured; it would be ≤ A, which is itself not measurable.
- Proof sites: the same ~17 (closure) / ~30-35 (real-all) unfold sites as A [I]. Each becomes
  `if mvp_zx then <A1 body> else raw`. Generic-in-hxf proofs get stuck and need a case split, and
  the true branch carries all of A's obligations. So C ≥ A in proof work, plus the instance edits.
- Riskiest point: lemmas that compose results computed at different hxf instances (old→new
  superset lemmas, stepchk at one instance and keys at another). They need `mvp_zx = false` side
  facts or relations between instances, and that spreads into many section signatures.
- Size: 600-1400 lines [G]; 2-3 runs [G].

## T3: recommendation table

| | perf on protected gate (ModelNestedEnvTests) | value-neutral | proof sites | lines [G] | runs [G] |
|---|---|---|---|---|---|
| A1 (unconditional zeta-or) | -0.1% (110.43 → 110.28 s) [M] | yes [M]: native line identical, 481 env tests pass | 17 in closure [M] (11 R + 6 D [I]); ~30-35 real-all [I] | 300-700 | 1-2 |
| A2 (lazy early-exit scan) | -1.1% (→ 109.25 s) [M] | yes [M] (env tests); native = A1 [I] | same 17 [M] (same sites, built with the same stubs and no new breaks) | 300-700 (+10 for `r194_ex`) | 1-2 |
| B (split lookup/typing env) | 0 [I] (checker unchanged) | yes [I] | ~28-35 files of generalised hypotheses [I] | 900-1800 | 2-4 |
| C (`mvp_zx` switch) | ~0 [I] (one bool test; not measured) | yes when off [I] | ≥ A's sites + 27 instance literals + 9 test files [I] | 600-1400 | 2-3 |

Recommendation [I]: **A1**.
- The protected gate and the native line are unchanged by measurement. A1 is the smallest proof
  change: 11 mechanical rewrites plus 6 typing sites that step 2 needs anyway.
- A2's 1% is within noise and adds a second scan definition. Prefer A1, or A2 only if a later
  gate-25 arm shows the scan on let-in blocks matters.
- Caveat: A1 makes Compile depend on NestedMvpZeta (PCUIC typing modules). Moving
  `mvp_has_letb`/`mvp_zeta_block` to an earlier, light file is an option if the compile-time or
  `.vo` size effect shows up (not measured here; the ModelNestedEnvTests timing already includes
  it).

## Not determined

- The real-all-wide count of broken proofs (only the 58-file closure was run).
- The long-test-cs gate parts under A.
- A native A2 binary.
- Compile-time effect on the ~320 rebuilt files (the Zeta import in Compile).
- Whether the 6 class-D sites can be discharged with a no-let fact instead of step-2 typing.
