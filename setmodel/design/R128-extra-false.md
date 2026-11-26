# R128: why the added checks of the born step are false on `typing` (F1, F2, F3)

Run 127 proved `nested_target_step_born_final_u` from the acceptance
`mvp_born_okb_final` (true on `typing`) and the bundle `mvp_born_final_extrab`.
That bundle is false on `typing`. This note says, for each failing conjunct,
which fields fail, why, which lemma uses the check and for what, and what run 128
did about it. F4 (`mvp_icontainer`, keys 49 and 50, non-uniform parameters) is
left to (A′) and is only split off here.

All facts below are Rocq `vm_compute` probes with `prop_checker_flags` on the
prepared born data of `typing` (`prep_at`, `tests-long/TypingAcceptanceDefs.v`).
No recorder was used this run. Probe sources: `design/upb-recorder/r128/`.

**The oracle.** `tests-long/TypingAcceptanceDefs.v` holds the cert397 table
(`NEW` has 397 `mk` entries). The run 127 probes used that table, although the
r127 README says cert417. Run 128 probes use cert417
(`design/upb-recorder/r124/cert/cert417.txt`), loaded as `uo4` in a scratch file
(`Cert417.v`, archived). The F2/F3 failure sets are the same under both tables.
F1 changes: one universe pair that only cert417 has moves the failure point.

## F1: `mvp_orig_orderb` (late part `mvp_late_okb_d`): classification (b)

**Which fields fail.** Body 0 (`typing`), constructors 11 and 12, which are
`type_Fix` and `type_CoFix`. The first occurrence is at g = 5 (field 5, the
`All_local_env`-style premise over the fixpoint context). Fields 7 and 10 fail.
Every other late non-occurrence field passes (probes F1, F1c, F1e).

- Field 7 (sProp) is `nth_error mfix n = Some decl`.
- Field 10 (sProp) is `wf_fixpoint ... = true` / `wf_cofixpoint ...`.

Flags per failing field (`F1`): the field does not lower by q (low0 = false)
but does lower by q − g (low1 = true). So it depends only on fields before the
first occurrence, and the `field1` branch (inference in
Γg = params ,,, rev (firstn g T)) is the relevant one. That inference fails.

**Why.**

- Field 10: `mvp_late_cve` with `mvp_infer_cv` fails. The cvp inferer with the
  cvy10 conversion succeeds: `mvp_lsc_p (mvp_copy_cvy10 D) Γg T' s` is true
  (F1c, F1e). On its own this would be case (a): switch the late check to the
  `lsc10` oracle already used by the acceptance.
- Field 7, under cert397: a `tUp s s' (prod Sort.t term)` node fails `mvp_upb s s'`,
  with s = max(lzero, BasicAst.191, BasicAst.644, Universes.2081) and
  s' = Stdlib.Lists.List.400. That pair is in cert417 and not in cert397.
- Field 7, under cert417 (F1f): the inference fails at the application
  `@nth_error A mfix n`, on the argument conversion `Ta <= A` with
  `Ta = mfixpoint (tUp Sort.t) term` and
  `A = list (tUp (def Sort.t term))`.
  `mfixpoint` is the constant `fun S T => list (def S T)` (probe Mfx). After δβ
  the two sides are `list (def (tUp Sort.t) term)` and `list (tUp (def Sort.t term))`:
  the lift is inside the parameter on one side and around the whole
  `def` application on the other. `mvp_cmp_cv` fails with each of
  `mvp_copy_cvy10`, `mvp_copy_cvy` and `mvp_copy_dv10`, as reported by the
  `appinfo` flags `[1;1;1;1;0;0;0]`: relevance and sort checks pass, the
  function type compares, and the argument comparison fails under all three conversions.

**Consumer.** `mvp_orig_orderb` goes into `mvp_original_ncc_typed_bx`
(`NestedMvpBornOrigBx.v`), through `mvp_late_okb_d_spec`, into the late-field
premise `hlate` of `mvp_fields_typed` (`NestedMvpCtorTyping.v`). There it is
used to type the lowered late field in `params` or in Γg (`hcase`). This typing
is genuinely needed: the original constructor type is rebuilt over the target,
and a late field must be typable without the occurrence fields. The proof only
needs *some* sound typing of the lowered field in Γg, so any sound checker
would do. No existing checker in `setmodel/` accepts field 7. A checker
that does needs a conversion that δ-unfolds `mfixpoint` and commutes a `tUp`
through an inductive application (`def (tUp X) Y` against `tUp (def X Y)`).
Strengthening in PCUIC (`typing_strengthening_subst` / `_lift`) does not help:
it needs a typed substitution for the dropped fields (field 5 and the Prop
field 6), which is not available.

**Classification: (b), a completeness gap of the late-field checker.** It is
not a soundness gap: the field is well typed in PCUIC, since Rocq elaborated it.
But nothing in the current code proves it decidably. Nothing was built for F1.
`mvp_orig_orderb` stays in the new bundle unchanged.

**Possible fix (decision needed).** Extend the late check to the `lsc10`
oracle (this fixes field 10), and give `mvp_cv_d10` (or a new conversion) a rule
that unfolds a constant applied to `tUp` arguments and lowers the lift through
`def` (this fixes field 7). The second part needs a soundness proof of the
`tUp` commutation for `def`, a record with a cumulative parameter.

## F2: `mvp_copy_orderb` in `mvp_born_key_chkb`: classification (a)

**Which fields fail** (probe F23e, cert417; same as run 127): keys 15 and 18
(copies of `target`-like containers) at (ctor, field) (0,3) (1,2) (1,3) (1,4)
(3,1) (3,2) (4,1), and key 16 (`All_local_env`) at (0,1) (0,2). Each failing
field has flags `[lowered = false; mvp_check = false]`: it depends on an earlier
field that holds an occurrence, so `mvp_copy_late_fieldsb` (which wants it
lowered into `ind_params`) is false.

**Consumer.** `mvp_born_final_copy_body` hands the conjunct to
`mvp_born_final_copy_body_check`, then `mvp_copy_body_check_n2_of`,
`mvp_copy_body_sorts_n2` and `mvp_copy_universes_smaller_ft`
(`NestedMvpBornBodyN2.v`). There the check is used *only* in the `mk_pi`
branch, through `mvp_copy_orderb_pi`, which reads only the
`mvp_copy_pi_domsb` conjunct. `mvp_copy_late_fieldsb` is never used on this
route.

**What holds.** `mvp_order_gb lsc10 ua D target k.1.1 k cmd` is already
derived in `mvp_born_final_copy_ctor` from the acceptance
(`mvp_born_okb_final_key`) plus the key check's order conjunct. Its
`mvp_order_gb_pi` (`NestedMvpLateG.v`) gives exactly the conclusion of
`mvp_copy_orderb_pi`. So the proof needs no new check.

**Built.** `mvp_copy_pi_prop` (the Prop conclusion of `mvp_copy_orderb_pi`), with
`mvp_copy_pi_prop_of_orderb` (old to new) and `mvp_copy_pi_prop_of_order_gb`;
the copy-body chain re-proved from `mvp_copy_pi_prop`. The new key check
`mvp_born_key_chkb2` drops the `mvp_copy_orderb` conjunct.

## F3: `mvp_fix_leqb` in `mvp_born_ctor_chkb`: classification (a)

**Which fields fail** (F23e, cert417; same as run 127): 20 keys, all
instances of `prod` (keys 0 2 4 7 19 33 43 47 48 58 59 60 61 70 72 73 74 75 76 77).
In each, constructor 0 (`pair`) field 0, and also field 1 on keys 4, 48 and 70.
These fields are `mk_fixed` (type `tRel`, a parameter), so the leq fact *is*
used. In `mvp_copy_universes_smaller_ft` / `_id_ft` the fixed branch calls
`mvp_arg_smaller_leq` with `hupk`, which `mvp_copy_body_sorts_n2` builds from
`mvp_fix_leqb` by `mvp_fix_leqb_leq`. The fact is
`leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s`.

**Why it fails** (probes F3g, F3h; per field: the levels of `src` and `s`, and the
`tUp` spine of `t` and of `r = mvp_ored_b2 t`). Two patterns:

- **P1** (all keys except 70): `up_occ r = false`, so `fix_leqb` falls to
  `σ == s || mvp_upb σ s`, with σ = `PCUICTyping.118` (the source universe of
  `typing`) and s the container parameter universe (for example `EnvironmentTyping.517`).
  The table has no direct pair σ ≤ s. But the field type `t` itself is a stack
  of `tUp`s around `typing`, for example `tUp 530 517 (tUp 118 530 typing)`, or
  longer: 513→505, 530→513, 1473→530, 118→1473. Every link is `upb`-true, adjacent
  links match exactly, the outer target is s and the inner source is σ. So a
  valid chain σ ≤ … ≤ s is written in the term, and `fix_leqb` does not look at it.
- **P2** (key 70, fields 0 and 1): `up_occ r = true`, `up_src r = Some 118`, and
  `mvp_up_chainb r s` is false. The spine of r is `1257→441`, `118→1473`, and the
  chain check wants the inner target to *equal* the outer source (1473 vs
  1257). The pair `1473 ≤ 1257` is in cert417.

**What the proof needs.** Only `leq_sort φ src s`. Any chain of table pairs from
src to s gives it (`mvp_up_chain`, `mvp_up_chain_leq`).

**Built** (`NestedMvpFixLeq2.v`):

- `mvp_up_chainb2 X s`: walks the `tUp` spine like `mvp_up_chainb`, but each link
  accepts `s2 == s || mvp_upb s2 s`. Its spec gives `mvp_up_chain`
  (`mvp_up_chainb2_spec`, via `mvp_up_chain_join`).
- `mvp_up_anchorb X s0 s := (mvp_up_src X == Some s0) && mvp_up_chainb2 X s`.
- `mvp_fix_leqb2 X s := mvp_fix_leqb X s || mvp_up_anchorb X src s || mvp_up_anchorb (mvp_ored_b2 X) src s`,
  with src = `mvp_src_sw_b2 Σ target sb X s`. Lemmas: `mvp_fix_leqb2_of` (old
  implies new), `mvp_fix_leqb2_chain` and `mvp_fix_leqb2_leq` (same conclusion as
  `mvp_fix_leqb_leq`).

The new constructor check `mvp_born_ctor_chkb2` uses `mvp_fix_leqb2`.

## F4: `mvp_icontainer`: split off

`mvp_born_key_chkb2` no longer contains `mvp_icontainer`. It is a separate
check `mvp_born_keys_icontb` (bundle level: `mvp_born_final_icontb`), which is
a separate premise of the `_u2` theorems, so (A′) can replace it alone.

## Layers built (run 128, all additive, old names and statements kept)

| file | content |
|---|---|
| `NestedMvpFixLeq2.v` | `mvp_up_chainb2`, `mvp_up_anchorb`, `mvp_fix_leqb2` (+ `_of`, `_chain`, `_leq`), `mvp_copy_pi_prop` (+ `_of_orderb`, `_of_order_gb`) |
| `NestedMvpBodySortsU2.v` | `mvp_copy_universes_smaller_ft_u2`, `mvp_copy_body_sorts_u2`, `mvp_copy_body_check_u2_of` |
| `NestedMvpBornBodyFinalU2.v` | `mvp_born_final_copy_body_check_u2` |
| `NestedMvpBornBodiesFinalU2.v` | `mvp_born_ctor_chkb2`, `mvp_born_key_chkb2`, `mvp_born_keys_chkb2`, `mvp_born_keys_icontb`, `mvp_born_keys_chkb2_of` (old → icontb && chkb2), `mvp_born_final_copy_ctor_u2`, `mvp_born_final_copy_body_u2`, `mvp_born_final_bodies_of_u2` |
| `NestedMvpBornFinalStepU2.v` | `mvp_born_final_extrab2(_at)`, `mvp_born_final_icontb`, `mvp_born_final_extrab2_of` (old bundle → extrab2 && icontb), `mvp_born_final_bodies_u2`, `nested_target_step_born_final_u2` |
| `ModelNestedKKBornFinalU2.v` | `mvp_kkb_cert_bodies_u2`, `mvp_kkb_step_final_u2`, `mvp_kkb_env_model_final_u2` |

`mvp_born_final_extrab2` is the run 127 bundle with `mvp_born_keys_chkb`
replaced by `mvp_born_keys_chkb2`. It still contains `mvp_orig_orderb` (F1 is (b)).

## The new bundle on `typing` (Rocq, cert417)

Probe `B2.v` (2105 s, 2.9 GB) evaluates each conjunct of
`mvp_born_final_extrab2_at` on the prepared data, plus `mvp_born_keys_icontb`:

| conjunct | value |
|---|---|
| `mvp_source_okb` | true |
| `mvp_block_okb` | true |
| `mvp_indexed_capb` | true |
| `mvp_orig_orderb` | **false** (F1, (b)) |
| `mvp_copy_sorts_okb` | true |
| `mvp_caps_closedb` | true |
| `mvp_caps_okb` | true |
| `mvp_deps_gokb true` | true |
| `mvp_born_oldkeyb` | true |
| `mvp_born_cps0b` | true |
| `mvp_born_keys_chkb2` | **true** (F2 and F3 fixed) |
| `mvp_born_tyck_allb` | true |
| `mvp_born_keys_icontb` (separate) | **false** (F4, left to A′) |

Probe `F3v.v` (1103 s) confirms separately that `mvp_fix_leqb2` holds on every
field of every key (failure list `Some []`).

So the only conjuncts still false are F1 (`mvp_orig_orderb`, a checker gap)
and F4. Because the bundle minus F4 is not all true,
`tests-long/TypingAcceptanceP3.v` was left as it is and not run.
