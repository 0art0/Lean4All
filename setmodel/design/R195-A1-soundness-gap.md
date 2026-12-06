# R195: mechanism A1 cannot be completed as approved (soundness gap on generic born tables)

Tags: [B] built/proved, [M] measured, [I] inferred, [G] guess.

## What was tried [M]

`mvp_container` was redefined in place as the run-194 A1 body (zeta-or-lookup), with shared lemmas
(`mvp_container_lookup/_inv/_lookup_inv/_none/_some`, `mvp_icontainer_noletb`). The proofs were then
repaired for real with `make -k real-all` rounds. The full diff of that attempt is archived in
`r195/attempt-A1-partial.diff.txt`. It was then reverted: nothing of it is in the commit.

Repaired for real (no stubs):
- NestedMvpTarget: `mvp_key_ok` gained the raw-lookup conjunct. `mvp_occurrence0_ok`,
  `mvp_occurrence_ok`, `mvp_original_field_valid`, `mvp_orig_inst_ixb_of_old` and
  `mvp_copy_okb_capfree` were repaired. New lemmas `mvp_occurrence_container` and `mvp_keys_lookup`.
- NestedMvpContainerZ: `mvp_container_z_spec/_noletb` were restated on the raw lookup.
- NestedMvpBornChecks: `mvp_born_key_inv` also returns `mvp_icontainer c`, and
  `mvp_born_closed_noix` was repaired.
- NestedMvpCtorTyping:
  - `mvp_key_levels` now covers the zeta image, through image typing (`mvp_zeta_on_inductive_g`).
  - `mvp_key_consistent` was repaired.

## The blocker [M/I]

1. `copy_declared` (CtorTyping, Section Copy) is false for an image container [M by reading]. The
   hypotheses `hcm : mvp_container D k = Some cmd` and `hico : mvp_icontainer (mvp_npr_full cmd)`
   cannot give back the raw declaration: the zeta image is let-free, so it can pass `mvp_icontainer`.
   R194's claim "the no-let fact is available wherever icontainer is" is wrong for containers read
   through `mvp_container`.
2. I threaded the raw lookup into Section Copy (`hcm` became the raw lookup). This broke the callers
   (BornTyping 62, ArgUp 247, BodyCheck 547, BornCons 107, ...) [M]. Those callers sit over
   **generic born tables**: `b`/`T` quantified in BornCons, BornAll and BornBodiesFinal(U2), and `Tf`
   in `born_kbx_tau_orcxk`. In each case the key's container comes from
   - the born checks, which all read `mvp_container`: `mvp_born_keyb`, `born_kinstb`, `born_kcub`,
     `mvp_born_keys_icontb`, ...;
   - not from the recognisers, which read the raw lookup.
3. So under A1 the frozen gate's soundness proof must cover keys whose raw block has let-ins and
   whose image passes those checks [I]. Two parts are needed:
   - image typing (step 2, feasible; `NestedMvpCopyZ.v` lands the first pieces);
   - for the model, `container_decl_z`'s right disjunct, which needs `zt_block_recarg_ok` of the raw
     block. That condition is checked nowhere in the frozen gate. It is not derivable from typing
     either: a let-bound alias of the block's own inductive used as a field type is a recursive
     field that only appears after zeta.

   `born_hk_decl` (ModelNestedBornOrc.v:221, generic `T`) is therefore unprovable under A1 [I].
   The A1 variant measured in run 194 cannot be completed "for real" without one of the options
   below.

## Options (decision)

- **(a) A1r**: guard the zeta branch with the recarg decider:
  `if mvp_has_letb c then match mvp_zeta_block k.1.1 c with Some c' => if zt_block_recarg_okb k.1.1 c then c' else c | None => c end else c`.
  - It is value-neutral by the same argument as A1: key containers are let-free, so the image is
    never taken on the frozen tests [I].
  - It costs only on let-in containers [I].
  - `zt_recarg_okb` must move below Compile.
  - Then `born_hk_decl` follows (right disjunct). Section Copy is generalised over image typing
    (step 2), and every caller keeps its `mvp_container` hypothesis.
  - Estimate: 400-900 lines, 1-2 runs [G].
- **(b) raw-key invariant per born table**: prove that the keys of every share variant (~20
  `mvp_bshare_*` definitions over `mvp_born_pass`) have raw let-free containers. Thread that
  hypothesis through every generic-table lemma up to where the table is instantiated. Multi-run [G].
- **(c) mechanism B** (lookup/typing env split; checker unchanged), as in R194 T2.

Recommendation: (a). It is the smallest change, and the frozen gate's proof obligations become
exactly the new arm's (step 2-3) obligations.

## Landed [B]

`theories/NestedMvpCopyZ.v` (new leaf, not imported by any file, no computational definition):
- `mvp_zeta_onI_prefix`: the image of a block typed at its prefix is typed there (trivial positivity).
- `mvp_lv_block_sub_z`, `mvp_lv_block_declared_z`: the image's levels are global.
- `mvp_key_levels_z`: `mvp_key_levels` over `mvp_container_z` (declared block or its image).
