# R148: why the old gate rejects `term` (entry 365 of rest0)

Run 148, T1. Probes in design/upb-recorder/r148/ (Probe148a..r), all at
prop_checker_flags, orc_c (NEW419), hxf = mvp_hkcusxwnoplcitbdergyaf_on,
ncs = [] unless stated.

## Facts on the block

- term: 1 body, 0 params, 18 ctors, no let fields, monomorphic, variance None.
- [vm] has_letb = false; mvp_gx_preb [] = true, so the `h` arms
  (fplitbdergyaf, frlitbdergyaf) are tried. All `g`/`fr*` arms are off at ncs = [].

## Old gate (mvp_env_okb_n), class: no small widening

1. Raw block: [vm] `mvp_fields_okb` = false. The failing fields are
   tFix and tCoFix (`mfixpoint (tUp t) term`) and tPrim (`prim_val (tUp term)`).
   These are applied *constants*, and `mvp_iocc` only accepts `tInd` heads.
2. With normalization certificates `ncs148 = [(mfix, δδββ); (prim, δβ)]`:
   - [vm] both reducts pass `mvp_field_okb`;
   - but [vm] r22, norm and strip are still false, the full block disjunction
     is false, `badn rest0 = (959,[(365,"term")])` (74 s) and
     `mvp_env_okb_n ncs148 rest0` = false (73 s).
   - The certificates do not break any other block.
3. On the normalized block M:
   - [vm] `copies_validb_sh` = false and `copy_capb_sh` = false.
   - The old share does not collect second-level keys whose arguments are lifted
     (`list (context_decl [Up t; Up (Up target)])` in mk_branch/mk_predicate,
     `list (Up target)`). It also leaves an unreduced
     `App (Lam prim_tag (prim_model [Up(Up target); Rel])) Rel` in the sigT copy.
   - [vm] the sigT capture check fails.
   - Making the old cap route handle lifted inner keys is the work the born route
     already does. It is not a small additive widening.

## Born route on term, class: (b), plus two small widenings inside the born route

[vm] On the raw term block (rest = the 365 declarations below it):

- `mvp_kkbx_born_okb` conjuncts:
  - `mvp_np_okb tmd` = **false** (0 params, so k = npars - npars_rec = 0);
  - np_checkb2, np_wfub, np_sideb: true;
  - pre is Some;
  - `mvp_kkbx_born_xokb` = true (17 s);
  - `mvp_kkbx_stepchk` = **false** (9 s).
- stepchk: every conjunct is true except `mvp_born_okb_final` (both b and bo).
  In it, the only failing conjunct is `mvp_born_keyb_bgb`.
  - The born share has 18 keys and handles every lifted nested key
    (branch, def, list x5, predicate, nat, sigT, prim_model, context_decl x2,
    list[Up target], option x2, array_model[Up^3 target], list[Up^3 target]).
  - Per-key checks: the only failure is key 16 `array_model [Up^3 target]`,
    on `mvp_s2_key_okb`.
  - In it, s2_sortsb is true and index_freeb is true, but `mvp_s2_fieldsb` is false.
  - Field `value : list@{PCUICPrimitive.76} T` (q=3) comes after the s2 fields
    `type`/`default`. It is a late field, so it must pass `mvp_copy_late_fieldb`:
    - lift check: true;
    - `mvp_infer ... mvp_mono_inst` = None, because `list` is universe
      polymorphic (lvar 0, no constraints) and the field uses the instance [76].
      `mvp_mono_inst` refuses non-empty instances.
  - `mvp_poly_inst` (NestedMvpInfer.v:1054) accepts it, with soundness
    `mvp_poly_inst_sound` (it needs wf_universeb of the instance).
  - The generic late check `mvp_late_fieldb_g lsc` (NestedMvpLateG) already
    exists and is used by `mvp_order_gb`, which passes on key 16.
- Certificate `born_arm_certb` (= born_wfbt) on term is false (133 s). All its
  outer conjuncts are true (shapeb, hw0b, closedb x2, ueb, subsets). Inside
  `born_cert_xbt` every conjunct is true (including born_keys_okb, 124 s,
  born_kargsb_ar, kfacts, oldkeyb, innerd1, fields_okb_g) **except
  `mvp_np_okb X`**.

So term is (b), a nested block that needs the born route. Two additional gaps
remain inside the born route:

- (b1) **np restriction**: the born chain assumes `mvp_np_okb` (k > 0). For
  k = 0 with `npars = npars_rec = #|params|` and all params assumptions,
  `mvp_np_md_raw md` is Leibniz-equal to `md`: gs = [], `args ++ []`,
  `arity + 0`, `npars := npars_rec`. The chain's uses of `0 < k` reduce to
  `npars_rec <= npars` (np_okb_parts / np_md0_npars, mvp_np_params_length,
  mvp_np_gs_length, mvp_np_md_of_block_okb, mvp_np_md_k0).
  Hence the widening is `mvp_np_okw := (npars_rec <=? npars) && ...` (k >= 0).
- (b2) **late field under a polymorphic instance**: s2_fieldsb should use the
  poly-instance oracle (or the lsc of `mvp_late_fieldb_g`) in the born key check.

No other conjunct of the born gate or certificate fails on term.

## Second blocker found in run 148: convSpec0 itself fails the L9 gate (class (c))

`born_arm_b` (L8/L9) accepts `(convSpec0, md) :: rest0` only if
`mvp_kkbx_born_okb ... rest0 kn md` = true. Probe147d had already given 0 on
this (972 s), and the run-147 handoff did not follow it up. Probes 148r/s/t
(rest0, U = typing universes, retro empty) break it down:

- `mvp_np_okb md` true (5 params, npars 5, npars_rec 4, 1 body);
  `mvp_np_wfub`, `mvp_np_sideb` true; pre Some.
- `mvp_np_checkb2` = **false**: per ctor `mvp_np_ctorb2` is false only at
  `conv_quot_lift` (88 s).
- `mvp_kkbx_born_xokb` = false: **`tau_block_okb tg mt` = false**. The other 7
  conjuncts and brank_okb are true (218 s / 16 s).
- `mvp_kkbx_stepchk` = false (456 s):
  - `mvp_born_okb_final b` = false and `mvp_born_okb_final bo` = false. In b,
    **`mvp_copies_validb_bsh` = false**; closedb_n2, allb_n3u, ctorsb_n3x2,
    consb_t, keyb_bgb, copy_capb_lb_l and origs_validb are true.
  - All the other stepchk conjuncts are true (assumptions, origs_itarget,
    source/block/indexed_capb3/consb_t, cps0, keys_icont/chkb2, tyck_allb,
    late/orig_lead/copy_sorts/caps_closed/caps_ok/deps/indexed_cvb/oldkey).

So the L9 wrapper gate is false on convSpec0 whatever the base is. The
certificate (born_wfbt, Probe147c) is true, but the *gate* half of the born arm
(`mvp_kkbx_born_okb`, the A6 fold gate made for the kept blocks) is not.
Note that `born_cert_xbt` uses `tau_nopib` where the gate uses
`tau_block_okb`. Repairing `term` (b1 + b2 above) does not reach the milestone
on its own.

## Options (decision needed)

1. **Gate side of L8**: replace `mvp_kkbx_born_okb` in `born_arm_b` by a
   gate whose conjuncts match what `mvp_kkbx_born_core` / the L8 model proof
   needs, and which the asel certificate already covers (`tau_nopib` instead of
   `tau_block_okb`, born copies check instead of `mvp_copies_validb_bsh`, an np
   recheck that accepts conv_quot_lift). This needs a per-conjunct audit of
   `born_arm_model`; size L to XL. Then do term (b1 np k>=0, b2 poly-instance
   late field) on top of it.
2. **Diagnose each of the three failing conjuncts on convSpec0** first
   (np_ctorb2 at conv_quot_lift, tau_block_okb, copies_validb_bsh) to see
   whether small widenings of the same kind as b2 close them. The probes
   needed are of size S (each conjunct takes 2-8 min).
3. Keep the milestone but test it on a *trimmed* base: drop `term` and its
   dependents from rest0. This is a weaker test (the real environment would not
   be accepted), so it is not recommended.

## Size of the term repair (once the gate side is settled)

- b1: replace `0 <? k` by `npars_rec <=? npars` in a new `mvp_np_okw` (or
  generalise mvp_np_okb in place). About 15 files mention mvp_np_okb, and most
  uses go through NestedMvpNonUniform / TauNp lemmas (np_okb_parts,
  np_md0_raw, mvp_np_params_length, mvp_np_gs_length, np_md0_npars) plus the
  `hok` section variables (NpOnInd/OnCtor/IndSorts/IndSortsB, BornNp, KbxNp,
  KbxTau). The key new lemma: k = 0 implies `mvp_np_md_raw md = md` (Leibniz).
- b2: in `mvp_born_keyb_bgb`, accept `mvp_s2_key_okb` or a variant whose late
  field check uses `mvp_poly_inst` (soundness: `mvp_poly_inst_sound`, plus
  wf_universeb of the instance from the closed/universe facts of the container).
  About 20 files mention s2_fieldsb / s2_key_okb (mostly NestedMvpCtorTyping and
  NestedMvpBorn*).
