# R245 — bounded families for `ctor_mono` / `block_lfp` (prototype)

Base eba3ddf14 (run 244). This is a prototype only: no file under `theories/` or `tests/` changed.
Everything was compiled out of tree as renamed copies (`<Name>B.v`, logical name `R245`)
against the tree's `.vo` files. Archives are in `design/r245/`:
- `ModelRecursiveB.v.txt`: the full scratch Section Block.
- `RoseBelowTests.v.txt`: Q2/Q3.
- `AssumB.v.txt`: Print Assumptions.
- `consumers.diff.txt`: the diffs to ModelFix, ModelGlobal, ModelRelBlock, ModelBlockN and ModelBlockLfp.
- `build.sh.txt`: the recipe.

Tags: **[m]** = measured (compiled or run), **[i]** = inferred, **[g]** = guess.

## 1. Verdict: GO (for landing the restatement)

The run-244 obstruction is a full family whose fibre is `𝕍 (lvl w s)` and which fails mono for a
level-checking container. That obstruction is removed by asking for monotonicity only **below a bound**
[m]. The restatement also keeps:
- every `GM.block_ok` field text;
- `fib_lfp*`, `block_lfp_closed`, `block_lfp_unfold`, `block_wf_ind`, `rec_*`;
- every ModelBlocks statement.

Constraint guard (c) is **not** needed in this design [i, §5].

## 2. Design (Q1)

In ModelRecursive Section Block (scratch `ModelRecursiveB.v`, compiles [m]):

- `ctor_mono_below (B : vfam) : SProp` is the old `ctor_mono` statement with one extra
  premise, `vfam_le R' B`, right after `vfam_le R R'`.
- **`block_lfp` changes** (it must, see R244: a nested block's old post-fixpoints can be big):
  ```
  block_lfp w j args x := forall R, vfam_inv R -> vfam_le (blockΨ R) R ->
                                    ctor_mono_below R -> R w j args x
  ```
  Its arguments (`g0 kn mdecl`) are unchanged, so every `gV (block_lfp …)` text is unchanged.
- The **name `ctor_mono` is reused** for the new hypothesis. It is the existence of a bound `B`:
  ```
  Inductive ctor_mono : SProp :=
  | ctor_mono_intro (B : vfam) : vfam_inv B -> vfam_le (blockΨ B) B -> ctor_mono_below B -> ctor_mono.
  ```
  It is an SProp inductive because `exS (A : Set)` cannot quantify over `vfam : Type` [m].
  - **What B is.** For a block that is syntactically positive, B is the full family
    `vfam_full := fun _ _ _ _ => TrueS`.
  - For a nested block, B is any invariant, closed family whose fibres are small enough for the
    container. The intended one is the block's own least tuple.
- The old statement is kept under the name `ctor_mono_all`. There is a bridge
  `ctor_mono_of_all : ctor_mono_all -> ctor_mono` (via `vfam_full`).
- Under `Context (hmono : ctor_mono)`:
  - `block_lfp_below : ctor_mono_below block_lfp`. Proof: B ⊒ L by leastness, and mono below B is
    inherited downward.
  - `block_lfp_least_le`: a closed invariant `R ⊑ L` needs no positivity of its own.

Since every consumer's `R` is below `L`, consumers only add a reflexivity argument or switch to
`_least_le` [m]. The one exception is ModelNestedLawfulSlices, which uses `blockΨ_mono_all` (see §4).

## 3. Every statement that changes on landing (before → after) [m unless noted]

Changed statements:

| name | before | after |
|---|---|---|
| `ctor_mono` (ModelRecursive) | `Definition … := forall R R' w j idecl pv iv k bs, vfam_le R R' -> …` | `Inductive` with `ctor_mono_intro B (inv) (closed) (ctor_mono_below B)` |
| `block_lfp` | `forall R, vfam_inv R -> vfam_le (blockΨ R) R -> R w j args x` | adds `-> ctor_mono_below R` |
| `block_lfp_least R` | `vfam_inv R -> vfam_le (blockΨ R) R -> vfam_le block_lfp R` | adds `ctor_mono_below R ->` |
| `blockΨ_mono R R'` (args `g0 kn mdecl hnpars hpar hmono`, unchanged) | `vfam_le R R' -> vfam_le (blockΨ R) (blockΨ R')` | `vfam_le R R' -> vfam_le R' block_lfp -> …` |
| `ctor_mono_of_tel (ht : tel_mono)` | `: ctor_mono` | `: ctor_mono_all` |
| `block_lfp_at`, `block_lfp_T` (ModelBlockLfp Section At) | — | gain Section premise `hpm : ctor_mono_below g0 kn mdecl (fun w => lfp_fam (Ψ w))` |
| `block_is_lfp_of_step` (ModelBlockLfp) | — | gains `(hpm : ctor_mono_below (block_base g kn mdecl) kn mdecl (fun w => lfp_fam (Ψ w)))` |

The ModelBlockLfp lemmas are used only inside ModelBlockLfp (grep).

**Text unchanged, meaning changed** (each mentions `ctor_mono`, whose body changed):
- `GM.bo_pos` field and wrapper;
- `block_lfp_closed`, `block_lfp_unfold`, `fib_lfp`, `fib_lfp_params`;
- `Rirr_closed`, `block_lfp_irr`, `fib_lfp_irr`;
- `block_wf_ind` (ModelFix);
- `Rgood_closed`, `lfp_in_closed` (ModelRelBlock);
- `ctor_mono_of_postel`, `ctor_mono_of_postel_n`, `rec_block_params`;
- test `rose_ctor_mono`.

`rose_nest_bridge_false` and `nest_bridge` are unchanged. A semantic Check script would report
these as changed [i].

**Unchanged** [m]:
- `block_lfp_inv`, `tel_mono`, `ctor_fits_vmono`;
- every statement of ModelGlobal except the meaning of `bo_pos`;
- ModelAxioms and ModelBlocks, which compile with zero edits.

**New**:
- ModelRecursive: `ctor_mono_below`, `ctor_mono_below_down`, `ctor_mono_all`,
  `ctor_mono_below_of_all`, `vfam_full`, `ctor_mono_of_all`, `tel_mono_below`,
  `ctor_mono_below_of_tel`, `blockΨ_mono_below`, `blockΨ_mono_all`, `block_lfp_below`,
  `block_lfp_least_le`.
- ModelBlockN: `nest_bridge_below`, `ctor_mono_below_of_postel_n`.

**Public theorems** (`model_sound_rec`, `consistency_no_inductives`, NestedEnvConsistency.v,
root Consistency.v) and protected files: unaffected [i]. Reasons:
- ModelBlocks compiles unedited [m].
- The only other user of the changed lemmas in theories/tests is
  ModelNestedLawfulSlices.v:381 (grep) [m].
- That file was NOT compiled in scratch.

## 4. Consumers (Q4): changed lines [m, diff line counts]

| file | edit | lines (old→new) |
|---|---|---|
| ModelRecursive | Section Block restatement + new lemmas; BlockIrr proofs | 22 → 104 |
| ModelFix (BlockWf) | refl arg ×2, `block_lfp_least_le` | 3 → 3 |
| ModelGlobal (Section Rec) | no-bodies `hmF` (FalseS family is vacuously mono-below), refl arg, `block_lfp_below`, `_least_le`; arities `apply ctor_mono_of_all` | 5 → 7 |
| ModelRelBlock (LfpBound) | refl arg, `_least_le` | 2 → 2 |
| ModelBlocks (block_ok_of) | none | 0 |
| ModelAxioms | none | 0 |
| ModelBlockN | `apply ctor_mono_of_all` + 2 new lemmas | 0 → 24 |
| ModelBlockLfp | `hpm` premise | 4 → 9 |
| ModelNestedLawfulSlices (not compiled) | `blockΨ_mono_all … _ R S _ below`, second bullet `ctor_fits_vmono base kn md … (ro_hpos …)` | ~2 [i]; shape type-checked as `slices_shape` [m] |

All consumer edits are proof-only except the ModelBlockLfp premises. Total scratch: ModelRecursive
+82 net lines, consumers +32, RoseBelowTests 147 lines [m]. This is far below the 2,500-line stop.

## 5. Rose through list (Q2) — `RoseBelowTests.v` [m, compiles; Print Assumptions = IZFU functor parameters + primitive types only]

Context:
- the container level may depend on the valuation: `nc : valuation -> nat`;
- `ci : forall v, container_inv (nc v) g0 ind_list ul v`;
- `wa w := subst_instance_valuation (abstract_ind_instance mdecl) w`.

Results:
- `container_mono v P P'`: for `P, P' ∈ 𝕍 (nc v)` with `P ⊂ P'`, list P ⊂ list P'. Proof:
  `ci_eq` plus `AC.AccC_mono` of `AC.lfpP_acc`.
- `rose_small B := forall w, fib (bbnd mdecl (wa w)) (B (wa w)) 0 [] ∈ 𝕍 (nc w)`.
- `rose_tel_mono_below B : rose_small B -> tel_mono_below g0 kn mdecl B`.
- `rose_ctor_mono_below B : rose_small B -> ctor_mono_below g0 kn mdecl B`.
- **`rose_ctor_mono_bounded B : vfam_inv B -> vfam_le (blockΨ g0 kn mdecl B) B -> rose_small B -> ctor_mono g0 kn mdecl`**.
  This is the new `bo_pos` for rose, modulo the premise.
- **`rose_ctor_mono_high … (hlt : forall w, lvl (wa w) idecl.(ind_sort) < nc w) : ctor_mono g0 kn mdecl`**.
  Fully discharged: the full family is small when the container lives strictly above the rose
  (`rose_full_small`).
- `rose_full_not_small w hbodies hsort (hlvl : nc w <= lvl (wa w) (ind_sort)) : rose_small vfam_full -> FalseS`.
  The R244 counterexample (the full family) is exactly what `rose_small` excludes.

**Premise left** (same-level case `nc w = lvl (wa w) s`): there exists `B` that is invariant,
closed and `rose_small`. The intended witness is the rose least tuple. It is small because its
fibre has rank at most the rose level [g], or in the `ModelBlockLfp` style via `block_lfp_small`
once Ψ/Φ are built from `postel_n` [i]. This is the same open content as R242's
`lfp_factors`/`hag`.

**Guard (c).** It is not needed in this design [i].
- `ctor_mono` is one existential over whole `vfam`s, and `block_lfp` only quantifies over
  mono-below families. So the unguarded `fib_lfp*` statements stay true for whatever `B` is supplied.
- If no small closed `B` exists at some valuations (container level below the block level), the
  obligation simply cannot be discharged. The statements stay true.
- Whether `bo_pos` should be guarded by `satisfies v (global_ext_constraints …)` like `bo_small`
  is a question about which genvs can be built. It does not affect soundness [i].

## 6. Q3

`ctor_mono_of_postel : ctor_mono` keeps its statement. Its proof is `ctor_mono_of_all
ctor_fits_vmono` [m]. The test is `q3_postel`. Plain blocks therefore get the new field with no
change at the call sites (ModelBlocks:401/526 unedited [m]).

## 7. Timings [m] (`OCAMLRUNPARAM=o=120`, wall `%e`, 3 interleaved rounds, load 0.49–0.83)

| file | tree (r1/r2/r3) | scratch | median Δ |
|---|---|---|---|
| ModelRecursive | 4.74/4.75/4.72 | 4.79/4.70/4.77 | 4.74 → 4.77, +0.6% |
| ModelGlobal | 7.27/7.08/7.23 | 7.11/7.19/7.04 | 7.23 → 7.11, −1.7% |

Max RSS is identical within 0.2%. The tree copies were compiled from the tree sources with tree
imports in `treecopy/`; the scratch ones from the `R245` chain. Other scratch files were timed once
each, with no tree comparison (for example ModelFixType 14.97 s and ModelAxioms 15.38 s) [m].
Because their sources are unchanged or change by at most 9 proof lines, I expect no regression [i].

## 8. Not done / to verify on landing

- Compile ModelNestedLawfulSlices and the Nested pipeline [not measured].
- Run the semantic statement script.
- Check that PA10 and the no-inductives PA are byte-identical.
- Run the perf check over the whole closure.
- Then the rose premise above, and the remaining nested `block_ok` fields (R244 open list).
