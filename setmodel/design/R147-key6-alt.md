# R147 — key 6: the compiler-side alternative (verdict)

Run 147, T1 of the convSpec0 milestone. Follow-up of R146-key6.md, the
"cheaper alternative" at line ~46. **Verdict: it works.** The relator plan
(R146 §4) is not needed for convSpec0.

## 1. Why key 6 failed

The born link check (`born_bky0`, ModelNestedBornDen.v) keys the reduct of a
container field on its RAW arguments (`mvp_bixn_key_b` on `rdf k q tc`). The
compiler (`mvp_bixn_norm`, NestedMvpBornNu.v:313) normalises the arguments
innermost first, folding inner instances to `tInd tg r ..` (`mvp_born_ref`),
and only then registers the key. So the table holds key 12 with folded
arguments, while the reduct of key 6's field holds the unfolded inner
container. The `existsb keqb` lookup misses, case (a) of `blink_r` does not
fire syntactically, and cases (b)/(c) do not apply.

## 2. The alternative: key the table on the raw arguments

New file `theories/NestedMvpBornNuU.v`. This is a copy of the born table
pass (`mvp_bixn_norm/norms/field`, `mvp_bixk_at_n2`, the step/pass/iter
loop) that differs in one point: `mvp_bixu_norm` looks the key up on the
RAW arguments, `mvp_bixn_key .. (tInd ind u args)`. The normalised
arguments are still used for the recursion, for the inner keys and for the
emitted index list `mvp_bix_idx cs mvs c r.2`. The output is
`mvp_btabu`, a table with the same keys in the same order. Only keys
reached through an unfolded inner instance change: their arguments stay
unfolded, as in the source field.

It is general: nothing is convSpec0-specific, and the pass is the gate's
pass with a different key choice. It is additive: no gate-evaluated
definition is touched. The gate, the env compiler and `bsh_mt` still use
`mvp_kkbx_bshare` / `bsh_T`.

Is the emitted block unchanged? Probe147b also rebuilt the copies from the
new table (a probe-local `copiesu`, which re-normalises each field). The
result is byte-identical to the gate's `bsh_mt` (`mt' == mt` is true). So
the new table is only a born-side certificate table. The emitted target
block, its positivity and every existing born check on `mt` are unaffected.

## 3. Measurements (convSpec0, prop_checker_flags)

- Probe147b [vm], 855 s (upb-recorder/r147/Probe147b.*):
  - Both tables have 14 keys. The containers and instances are equal at
    every position. The key lists differ only at key 12 (unfolded args).
  - `mt' == mt` is true.
  - `born_kfactsb`, `born_kargsb_ar` and `mvp_brank_okb` on the new table
    are all true.
  - **`born_key_okb` is true on all 14 keys**. Under `bsh_T`, key 6 was
    false (Probe146a).
- Probe147c [vm] (upb-recorder/r147/Probe147c.*): the full asel certificate
  `born_cert_xbt (Some fu) true true` and `born_wfbt (Some fu) true true`,
  where `fu` = `mvp_btabu`. Result: **both true** (`Some [1; 1]`, 8887 s).

## 4. Proof layers (built instead of the relator)

The soundness proof already took the born table as a free parameter in
`born_np_kbx` (ModelNestedBornKbxNp.v). The table is tied to the block and
the gate only through decidable hypotheses: hold = `mvp_born_oldkeyb_ix`,
hnd, hokb = `born_keys_okb`, hk_* = `born_kfactsb`/`born_kargsb(_ar)`. Any
table that passes these checks is sound, so no correspondence proof between
`mvp_btabu` and `bsh_T` is needed. The layers above were generalised in
place over the table, and each old name is kept as the `bsh_T` instance:

| file | new | old name = instance |
|---|---|---|
| ModelNestedBornKbxTau.v | `born_kbx_tau_t` (Context `Tf`) | `born_kbx_tau` |
| ModelNestedBornOrc.v | `born_kbx_tau_orcxt`, `born_hk_args_none_t` | `born_kbx_tau_orcx`, `born_hk_args_none` |
| ModelNestedBornArgs.v | `born_hk_args_t`, `born_kbx_tau_argsxt` | `born_hk_args`, `born_kbx_tau_argsx` |
| ModelNestedBornArgsAr.v | `born_hk_args_ar_t` | `born_hk_args_ar` |
| ModelNestedBornArgsArX.v | `born_hk_pm_ar_t`, `born_kbx_tau_argsx_art` | `born_hk_pm_ar`, `born_kbx_tau_argsx_ar` |
| ModelNestedBornCert.v | `born_cert_xbt/taut/prest/tau_ftt`, `born_kkbx_certt/cert_wft` (selector `tuf`) | `born_cert_xbs/...` = `tuf := None` |
| ModelNestedBornWf.v | `born_wfbt`, `born_kkbx_cert_bt` | `born_wfb`, `born_kkbx_cert_b` |

How the Cert selector works:
- `tuf : option (rest -> kn -> md -> mvp_btab)`.
- With `None`, the table is `bsh_T` and hold comes from the gate
  (`born_cert_stepchk`), as before.
- With `Some f`, the table is `f rest kn md`, and the certificate carries
  the extra check `mvp_born_oldkeyb_ix rest kn tg md T`, placed inside the
  `born_kfactsb` conjunct so the conjunct counts are unchanged.
- The gate-side facts (Lff on `bsh_T`, `ci`, `born_bix_eik`, the PkAr facts
  on `bsh_mt`) stay on the gate's share, as they should.

## 5. Status

See the run 147 RESUME block in NESTED_MODEL_HANDOFF.md for the Probe147c
result and the L8/L9 status.
