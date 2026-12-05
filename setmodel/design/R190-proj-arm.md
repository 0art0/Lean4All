# R190: projection arm of the xok membership oracle (T1 built)

Base 808ae828f (run 189 rebased onto upstream 803dd9332). Archives are in `design/r190/` (all .txt). "ZCN" is the simulated let-in env from R188 (driver flag `z`).

## What was built

The user approved the projection arm on 2026-12-05. It is an additive, lazy arm. No existing function or statement was changed in place.

- **New file `theories/NestedMvpXOracleP.v` (199 lines).**
  - `mvp_levels_xpb`: `mvp_levels_xb` plus a `tProj` case that checks the instance, parameters, sort and scrutinee. It reads no checker flag, and `Prop` is refused. Its soundness lemma is `mvp_levels_xpb_wf` (wf_universes).
  - `mvp_xoko_gp`: the `mvp_xoko_g` oracle with two changes. The argument x0 is level-tested with `mvp_levels_xpb`, and it is checked with run 119's `mvp_check_cvpi` (NestedMvpInferP.v, the inference with the `type_Proj` case, already proved sound) instead of `mvp_check_cvi`. The domains and A are read exactly as before.
  - `mvp_xoko_p` instantiates `mvp_xoko_gp` at `mvp_wfu`.
  - `mvp_xo_strw` is the generic form of run 189's strengthening.
  - `mvp_xoko_sp` is the strengthened oracle with the projection case.
  - Proofs: `mvp_xo_strw_inv`, `mvp_xoko_gp_inv`, and `mvp_xoko_p_typed`, which has the same typing-tuple statement as `mvp_xoko_c_typed`.
- **`ModelNestedBetaInst.v`.**
  - The run 189 oracle is frozen as `born_xokc_r189`, with `born_xokc_r189_mem`.
  - The new oracle is `born_xokc := if born_xokc_r189 … then true else if mvp_is_app Y then mvp_xoko_sp rest (mvp_xo_cvu rest) ue D x A else false`. Its signature is unchanged (`{orc} {hxf}`, no `cf`).
  - `born_xokc_mem` gains one premise, `hwp`.
- **`ModelNestedTauSource.v`.**
  - The body of `tau_xoko_c_mem_mt` is factored into `tau_xoko_typed_mem_mt` (membership from the typing tuple). `tau_xoko_c_mem_mt` keeps its statement and is now a 4-line instance of it.
  - New lemma `tau_xokp_mem_mt`: membership for `mvp_xoko_p`, via `mvp_xoko_p_typed` and `mvp_xo_cvu_sound`.
  - New lemma `tau_xokps_mem_mt`: the strengthened version, using the same pattern as `tau_xokus_mem_mt`.
- **`ModelNestedBornOrc.v`.** `born_hk_xokc` discharges `hwp` with `tau_xokps_mem_mt` (+2 lines).
- **`_RocqProject.in`.** The new file is registered.
- **Size.** 199 new lines, plus 124/-20 lines in existing files.
- **Untouched.** PCUICNativeTypingData.v was not edited: the projection data `type_Proj` needs (declared_projection, proj_type, proj_sort) is already read by `mvp_infer_cvp`. No public statement changed, and no Admitted, axiom or fuel was added.

### Why this design

There were two candidate designs: a full `tProj` inference case, or an opaque abstraction of the tProj subterms.

- The full inference case is cheaper here because it already exists. Run 119 built and proved `mvp_infer_cvp` and `mvp_check_cvpi_sound`, a twin of `mvp_infer_cv` with the `type_Proj` case.
- The projection arm therefore only needed three things: a levels test with a tProj case, a copy of the oracle that calls `mvp_check_cvpi`, and the membership wrappers.
- An opaque abstraction would need new generalisation machinery: abstracting the tProj subterm to a fresh variable, typing it, and transporting the membership. That is strictly more work.
- No conversion problem came up (no cause C). The witnesses' scrutinee types match `tInd p.proj_ind u args` with the existing comparison.

## Native line (real re-extracted code, `OCAMLRUNPARAM=o=120`)

Re-extraction after the upstream change regenerated only ModelNestedBetaInst, NestedMvpXOracleP and TyExt. All other extracted modules came out byte-identical. The tests-long Defs .vo files had to be rebuilt by hand because make does not track their theory dependencies.

The before/after measurement (`r190/native-times.txt`, 3 interleaved rounds) used one binary with environment toggles (`r190/TyExt-toggles-r190.patch.txt`):
- `R189=1` turns off only the new arm, which reproduces the run 189 oracle.
- `H2` and `H3` are the r189 hacks.
- H1P is absent from this binary.

| config | gate | cert |
|---|---|---|
| pure, before (R189) | {7,12,25}, 15.9/15.9/15.9 s | {9} nkeys=21 keyfails={}, 7.3/7.4/7.2 s |
| pure, after | {7,12,25}, 15.8/15.9/15.7 s | {9} nkeys=21 keyfails={}, 7.2/7.3/7.2 s |
| ZCN, before (R189) | {7,12,15,25}, 19.8/19.8/19.7 s | {21} nkeys=37 keyfails={15,18}, 9.6/9.6/9.6 s |
| ZCN, after | {7,12,15,25}, 19.8/19.7/19.7 s | {21} nkeys=37 keyfails={15,18}, 9.6/9.6/9.6 s |
| ZCN, after, H2 | {7,12,15,25}, 19.8/19.8/20.0 s | **{} keyfails={}**, 11.7/11.6/11.8 s |
| ZCN, after, H2+H3 | {7,12,25}, 19.8/19.7/20.2 s | {} keyfails={}, 11.7/11.6/11.9 s |
| ZCN, before (R189), H2+H3 | {7,12,25}, 19.8/19.8/20.0 s | {21} keyfails={15,18}, 10.0/10.0/10.1 s |

A pristine binary (no toggles, exactly the extracted code; `r190/native-pristine.txt`) gives the same lines:
- pure: 15.6/15.6/15.6 s and 7.2/7.2/7.2 s;
- ZCN: 19.7/19.8/19.6 s and 9.5/9.6/9.6 s.

Field level, from `ty.exe r=true z kf`:
- **Before** (`kf-z-before.txt`): the five PROJ-class fields fail in both convSpec0 copies (keys 15 and 18). These are ctor 22 q12, ctor 26 q26/q29 and ctor 27 q24/q27.
- **After** (`kf-z-after.txt`, and the same with the pristine binary in `kf-z-pristine.txt`): only ctor 14 q11, ctor 15 q11 and ctor 16 q10 (C2b) remain, in both copies. This is the same set as run 189's H1P simulation (`r189/kf-z-h1p.txt`).

The hacks still needed for the ZCN upper bound are now only:
- H2 (C2b), which alone empties the cert;
- H3 (gate 15).

## Verification

- `make -f Makefile.rocq -q real-all`: 0.
- `python3 tools/check-build-coverage.py`: 0.
- Print Assumptions (`design/r185/PA10.v.txt`, c.sh load path): byte-identical to `design/r185/PA10.out.txt` (2117 lines).
- `make long-test-cs`: exit 0 in 20:02 (all ConvSpec parts rebuilt; `r190/longcs-tail.txt`).

## Compile times (`r190/compile-times.txt`, s, 3 interleaved runs)

| file | old (HEAD source) | new |
|---|---|---|
| ModelNestedBetaInst | 8.24/8.19/8.18 | 8.23/8.15/8.21 |
| ModelNestedTauSource | 19.50/19.27/19.01 | 19.29/19.47/19.31 |
| NestedMvpXOracleP | (new) | 4.74/4.86/4.96 |
| ModelNestedBornOrc | r189: 9.45-9.77 | 9.55/9.55/9.57 |
| ModelNestedEnv | r189: 20.6-20.9 | 20.68/20.69/20.67 |
| ModelNestedEnvTests | r189: 94-95 | 94.52/94.90/94.97 |

All deltas are within ±1%.
