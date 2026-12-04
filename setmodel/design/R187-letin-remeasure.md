# Run 187: L (let-in container for convSpec0) re-measured, plus the T3 check for C

Status: scratch measurements only. No theory was built for L or C.
Scratch: /tmp/claude-1004/s/154336136332/scratchpad/r187 (`ty/`, `t3/`).
Raw outputs are archived in `design/r187/*.txt`.

## What is real and what is simulated

- **Real:** the extracted OCaml of the run 187 theories, P included. The cert's
  key check uses `kpm := born_kpms true … (born_kperm …)`, extracted from the
  theories and not from a flag.
- **Simulated (T2):** the environment. `ty_zenv` replaces every `InductiveDecl`
  for which `mvp_has_letb` holds by its `mvp_zeta_block` image, exactly as run
  160's ZCN did. `zchg` reports that only `convSpec0` changes. No theory accepts
  this replacement. There is no proof that the zeta image is what a theory
  container would expose, and the non-uniform-Γ side of the refusal is not
  modelled.
- **Diagnostic only (T3):** the T3 numbers come from printf instrumentation of
  the extracted `mvp_beta_argb`, `mvp_beta_xokx` and `mvp_xoko_g`, in a separate
  copy (`t3/`). They do not change any boolean.

## T2 result (pure gate, P on), driver `ty.exe r=true [z] top`

| | gate | cert | nkeys | keyfails |
|---|---|---|---|---|
| before (P on) | fails={7,12,25} | fails={9} | 21 | {} |
| ZCN sim | fails={7,12,15,25} | fails={21} | 37 | {15,18} |

With ZCN, cert 9 (`mvp_fields_okb_g`) passes, but the 16 new keys bring the
convSpec0 copies into the key check (cert 21). Gate 15 is a new failure:
stepchk[10] = `mvp_born_keys_chkb2 … bo`. I did not drill which key fails it.
Gates 7, 12 and 25 are unchanged.

### Failing fields (mode `kf`, 1863 field checks)

Keys 15 and 18 (both `convSpec0/5`, copy 0) fail the same 9 fields each, 18
field failures in total (run 160: 58). The failing ctors are 14, 15, 16, 22, 24,
26 and 27 (their q=997 lines).

1. **C2b class, 3 per key:**
   - ctor 14 conv_Fix q=11 and ctor 15 conv_CoFix q=11: tc = `All [def …, λ … on_def_body … lift_typing0 …]`, tt = `target.23 …`. A born occurrence under the All container, through δ-developed constants.
   - ctor 16 conv_Prim q=10: tc = `conv_prims [λ Γ t u A. convSpec0 …, eq_universe …]`, tt = `target.26`. A born occurrence under a container whose argument is a λ-family.
2. **Recursive occurrence with a non-variable index argument, 6 per key.** This
   is a new class compared to the run 160 write-up.
   - ctor 22 conv_fix q=12, ctor 26 conv_quot_lift q=26/29 and ctor 27 conv_quot_ind q=24/27: the argument is `PROJ(#k)` or `mkApps (PROJ #k) […]`.
   - ctor 24 conv_delta q=5: the argument is `term#c9 [#4 #0]`, with `subst_instance … (cst_type #3)`.
   - The same recursive shape with a `mkApps (term#c14 …)` argument passes (ctor 22 q=8).
   - I did not identify which xok/nok sub-condition rejects these.

### Timings (3 runs, interleaved, native)

| | run 1 | run 2 | run 3 |
|---|---|---|---|
| gate before | 15.9 | 15.9 | 16.0 |
| gate ZCN | 19.7 | 20.2 | 19.7 |
| cert before | 7.2 | 7.4 | 7.5 |
| cert ZCN | 9.6 | 9.9 | 9.6 |

So the gate goes 15.9 → 19.9 s (+25%) and the cert 7.4 → 9.7 s (+31%). Run 160
measured 15 → 44 s and 7 → 35 s with the old flag driver.

Where the extra time goes:
- **Gate** (mode `gt`, thunked conjuncts):
  - shared lets +0.75 s;
  - conj 33 `mvp_brank_okb` 0.08 → 1.36 s;
  - conj 7 and conj 12 (`mvp_born_okb_final`) 0.35 → 1.08 s each;
  - conj 16 0.19 → 0.51 s;
  - total about +3.8 s.
- **Cert** (mode `kt`):
  - shared build 4.24 → 5.85 s;
  - per-key checks about +1 s. Key 18 takes 0.81 s, key 15 0.09 s, and the 16 new non-convSpec0 keys take about 0.2 s together.
  - The convSpec0 keys stop at their first false field (`forallb`). A passing
    convSpec0 copy would cost more than this measures.
- If L were also put on the theory side, the gate would grow by at least +25%.
  That is above the 10% limit unless the gate is made lazy, i.e. the new
  container is checked only in the new arm. Whether it fits the perf rule depends
  on where the arm sits. In the current wiring (gate frozen old arm first), the
  cost is paid only when the old arm fails, which is the case on this
  environment.

## T3: can the C site reuse `beta_argc`?

The instrumented `mvp_beta_argb`, run on the r187 pure gate, finds 38 `A == A'`
failures. All of them have a = `list (context_decl t term)` and a' = `context`,
with both aok true.
- 36 of the 38 would pass by the `beta_argc` route (`aok a' && xok x a'`).
- 2 would not. Both are the r186 site: b-entry 17, prod/2 from
  case_branch_typing, with x = `app_context #1 (fst (case_branch_type (ci_ind #2) #3 … #8))`.

For those 2, `mvp_beta_xokx` falls through to the oracle `mvp_xoko`. Inside
`mvp_xoko_g`, every structural precondition holds:
- drop, subst-eq and `closedn` of the lowered x0;
- wf, closedu and levels of the doms;
- the context check;
- `infer A = Sort _`.

The only thing that fails is `check x0 : A`, and `infer x0` is `None` there.
Where infer does succeed on other app_context calls, it returns
`list (context_decl t term)`.

So `xok x context` would need the oracle's conversion (`mvp_copy_cv`,
`mvp_xo_cvy`) to type `app_context #1 (fst …)`. That application has the same
mismatch, `context` versus `list (context_decl …)`, at `fst`'s annotation. In
other words, the δ step moves from `mvp_beta_argb` into the oracle's
check/infer. No existing oracle arm unfolds `context`, so none is close.

Reusing `beta_argc` is therefore necessary but not sufficient. On top of it, C
needs a δ-aware conversion (at least unfolding the constant `context`) in the
xoko check. That is the same family as born_dl/born_nokx, but in a different
component. **Decision for the user:** C remains unapproved; this is the measured
requirement.
