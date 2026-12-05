# R193: let-in layer, step 1 (part): model consumers on `container_model`, disjunctive `hk_decl`

Tags: [B] built/proved, [M] measured, [I] inferred, [G] guess.

## Built [B] (value-neutral: no gate/cert definition touched)

1. `container_model` moved into `ModelNestedIndexedRealization.v` (after `End IBlock.`), together with
   `container_model_decl` and Section CM (`cm_iblock_fixed_point/least/rec_interp`) plus a new
   `cm_iblock_closed`. `ModelNestedContainerModel.v` is deleted: its zeta instance
   (`zt_smash_nth_rev`, Section ZCM, `container_model_zeta`) now sits at the end of
   `ModelNestedZetaBlock.v` (already in the born Include chain), together with
   - `container_decl_z Σ kn cmd := declared_minductive Σ kn cmd \/ exists cmd0, declared_minductive Σ kn cmd0 /\ zt_block_recarg_ok kn cmd0 /\ mvp_zeta_block kn cmd0 = Some cmd`;
   - `container_model_decl_z` (either disjunct gives a `container_model`; zeta case via
     `mvp_zeta_block_inv` for the universes and `container_model_zeta`).
   The Prop side conditions `zt_recarg_ok` / `zt_block_recarg_ok` moved from `NestedMvpContainerZ.v`
   to the end of `NestedMvpZeta.v` (ZetaBlock must not depend on Compile); their boolean deciders
   stay in ContainerZ. `ModelNestedEnv.v` is unchanged.
   Why no wrapper functor [M]: every extra `Include` layer in the linear born chain costs ~32 KB per
   chain `.vo` (measured with an empty wrapper), which pushed BornCorrR/BornNp over +10% under the
   default GC (GC-threshold effect; equal under any explicit `o=`). Inlining into ZetaBlock leaves
   ~10 KB/.vo.
2. Model consumers moved from `declared_c` (+ `iblock_*`) to `cm_c : container_model ...`
   (+ `cm_iblock_*`): `ModelNestedBornReal.v` (BKey, Joint; BKey also loses the now unused
   `Σ/modeled/φ/valid/instc`), `ModelNestedBornRealBwd.v` (BKeyB loses unused `declared_c`; JointR,
   `rm_rec` replaced by `cm_rec`), `ModelNestedTauCopy.v` (TCopy; `instc` dropped, it was only used
   for the declared model), `ModelNestedBornCorrR.v` (CorrR, BornFamilyReal). Callers pass
   `container_model_decl(_z) ...`: BornTau, TauSource, TauSourceG, BornDen.
3. `hk_decl` is disjunctive (`container_decl_z Σt k.1.1 cmd`) in BornDen, BornDenMv, BornTau, BornNp,
   BornBlock, BornKbxNp, BornKbxTau; `born_hk_decl` (BornOrc) proves the left disjunct. The only
   consumers of `hk_decl` are model ones (BornDen `born_fam_realization_k`, BornTau `born_tau_key`).
   Section variables, not public statements; `NestedEnvConsistency.v` untouched.

## Why the threading did not continue in this run [I/M]

The born checker reads `mvp_container` in ~100 computational definitions (NestedMvpTarget 12,
Compile 9, BornChecks 5, ShareChecks 5, ...), all over one environment `D`/`rest`, and the born proof
layer (`ModelNestedBornOrc`, `BornKbxTau`, `BornKbxNp`, `BornNp`, `BornBlock`, `BornEnv`,
`KKBornFoldIx`) uses `rest` both as the container lookup environment and as the typing environment
(`Σr := mk_global_env univs rest retro`, `wf Σr`, `B := mvp_kkbx_bshare ... rest kn md`). Only the
lower layer (BornTau, BornDen, ...) is already generic in the lookup env `Σ` vs the typing env `Σt`.
So "thread `mvp_container_z`" needs one of three mechanisms; all are large and the choice is a
design decision:

- (A) In place: redefine `mvp_container` (NestedMvpCompile.v:1423) as `mvp_zeta_or`∘lookup.
  Value-neutral while every recogniser keeps testing the raw lookup (`mvp_icontainer` refuses
  let-in ctor args, so no key has a let-in container) [I]; the ~35 proof sites that unfold
  `mvp_container` (BornOrc 224; BornHcorr 120/262/372/452/487; BornTau 144/189/263; SourceTransfer
  326/349; TauSourceG 811/1044/1048/2102; Env 904/934/996/1132; TauSource 2864/3221/3225;
  BornChecks 335; CtorTypingIx 587; BornOrigIx 253; BornTyping 189; CtorTyping 1842/1894/2412/4586;
  Target 723/787/1837/2755/8381) need `mvp_has_letb = false` from the recogniser or the
  disjunction. Rebuilds 322 files per edit (~10 min); costs one `mvp_has_letb` scan per lookup in
  vm_compute (to be measured). Step 3 (lazy `mvp_icontainer_z` in `mvp_iocc_ix`) then makes the
  compile route see zeta containers too unless its recogniser stays on the raw test.
- (B) Split lookup env from typing env in the born proof layer (BornOrc ... KKBornFoldIx), the new
  arm calling the unchanged checker on `zenv rest` for lookups. Checker code unchanged (no twins),
  proofs generalised; `mvp_kkbx_stepchk` already takes `D` for all checks but `mvp_bshare_ix_old Σ0`.
- (C) A 22nd `mvp_hxf` switch read by `mvp_container` (run 26-style); changes its signature
  (implicit `hxf`) for 140 files and all 10 instance files.

Estimate for any of them to reach step 3: in R160's 1050-2250 line range [G]; (A) looks cheapest
in proof lines, (B) safest for the old gate value.

## Verification and measurements [M]

- real-all exit 0; `-q real-all` 0; coverage 0; PA10 byte-identical to `r185/PA10.out.txt`.
- long-test-cs exit 0: 20:09 wall rebuilding the ConvSpec parts (run 192: 19:56); 33:53 when TypingAcceptanceDefs/Defs3/ConvSpecDefs were also stale and recompiled. TypingTopDefs rebuilt.
- Compile times: `r193/compile-times.txt`. The only movement outside ±1.5% is ZetaBlock, which grows by the moved content; ContainerModel.v (4.95 s) is gone.
- Native: `r193/native-lines.txt` (real re-extraction; no extracted file changed).

## Decision questions

1. Threading mechanism for `mvp_container_z`: (A) in place, (B) lookup/typing env split in the born proof layer, or (C) an `mvp_hxf` switch? (A) changes the code that the frozen `_r191` tests run (value-neutral [I], but with a perf cost to measure). (B) leaves the checker untouched but is the largest proof job.
2. If (A): the compile route (`mvp_iocc`) shares `mvp_container`. Should its recogniser stay on the raw `mvp_icontainer`, so that only the born route sees zeta containers?
3. Is a multi-run job acceptable for step 1 (my estimate is 2-4 runs for (B)), with steps 2-4 after it?
