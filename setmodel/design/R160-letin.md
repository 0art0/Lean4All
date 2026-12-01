# R160 — let-in constructor arguments in containers (layer 2)

Status: DESIGN ONLY (run 160). Not built. Measured natively; see §5.

## 1. Problem

`type_Conv` (typing body 0 ctor 14) field 8 is
`[convSpec0.0 #9 #8 (λΣ Γ t T. up [typing.0 …]) #7 #6 #4 #3 {term#3 #2}]`:
a container application whose key argument is the typing predicate.
`convSpec0` is refused by `mvp_icontainer` for two reasons:

* ctors 12 (`conv_Case`), 20 (`conv_iota_rel`), 21 (`conv_iota_irrel`) have
  let-in arguments (`ibs_bodies` / `mvp_icontainer` demand assumption-only
  ctor telescopes);
* non-uniform Γ (`npars_rec < npars`), the C1 class, already handled by
  `mvp_npr_full` under `mvp_gsw` (run 159).

## 2. Shape

Reuse the existing zeta pass instead of a new let-aware container theory.

* Checker: `mvp_container_z Σ k` returns, for a declared container block
  `cmd0` with `mvp_has_letb cmd0`, the block `cmd := mvp_zeta_block kc cmd0`
  (NestedMvpZeta.v; refuses projections, needs assumption params, mono
  universes, no case on the block — all true for convSpec0, measured by
  `zcn`). Otherwise it returns the old `mvp_container Σ k`.
  The icontainer test becomes
  `if mvp_icontainer (npr_full cmd0) then true else (has_let cmd0 && icontainer (npr_full (zeta cmd0)))`
  (lazy, old disjunct first, so the old gate is a special case).
* Model: the born realization only consumes the container through
  `iblock_closed` / `iblock_least` / `iblock_fixed_point` (ModelNestedIndexedRealization.v
  IBlock, lines ~281–515) and `rm_rec`, all fed by
  `(modeled : realized_env_model Σ g) (declared_c : declared_minductive Σ kc cmd) (shc : iblock_shape cmd selc)`.
  Generalise these three hypotheses into a record `container_model g kc cmd selc`
  carrying exactly the facts used (carrier = `ind_sem`, ctor values, fixed point,
  leastness, recursor). Instances:
  - `container_model_decl` from `modeled + declared_c + shc` (old statements
    become this instance; old lemma names kept as wrappers);
  - `container_model_zeta` for `cmd = zeta cmd0`, from
    ModelNestedZetaBlock.v `zt_carrier` (`ind_carrier … md ≡ ind_carrier … md'`),
    `zt_ctor_val`, `zt_fits_fwd/bwd`, plus `zs_*` for the smashed telescopes.
* Typing side: `hk_decl` becomes
  `declared_minductive Σt k.1.1 cmd0 /\ (cmd = cmd0 \/ mvp_zeta_block k.1.1 cmd0 = Some cmd)`
  (old = left disjunct); copy typing for the zeta case goes through
  NestedMvpZetaTyping(G).v.
* `indexed_rec` statement unchanged (it is only instantiated at the zeta
  image, which is a let-free block).

## 3. Soundness argument

A zeta'd block has the same carrier and constructor values as the original
(`zt_carrier`, `zt_ctor_val`): the smashed fields are the original fields
with lets substituted, and `interp (tLetIn …) = interp (body{0:=def})`.
Hence every born-realization lemma proved for an assumption-only block
transports to the original through `container_model_zeta`; the born copy
`Kf k cs` is built from the zeta image, and `born_copy_realization_r`
(ModelNestedBornRealBwd.v:582) is stated against `iblock_original` of
`cmd`, which by `zt_carrier` equals the original container's carrier.

## 4. Files and size

| file | change | est. lines |
|---|---|---|
| ModelNestedIndexedRealization.v (IBlock) | section over `container_model` | 150–300 |
| new ModelNestedContainerModel.v | record + 2 instances (decl, zeta) | 300–600 |
| ModelNestedBornReal(Bwd).v, ModelNestedTauCopy.v | hypothesis swap, wrappers | 100–250 |
| NestedMvpIContainer(Ix/Npr).v, NestedMvpCompile.v | `mvp_container_z`, lazy test | 100–200 |
| ModelNestedBornDen/Tau/Kbx*/Np/Block `hk_decl` | disjunctive decl | 150–300 |
| NestedMvpZetaTyping(G).v reuse | copy typing for zeta image | 200–500 |
| gate wrapper (ModelNestedBornFold.v) | new `_r160` frozen + lazy arm | 50–100 |

Total 1050–2250 lines, 8–11 files. Timing risk: IBlock section and BornDen
(re-time; move to new file if >10 %).

## 5. Native measurement (run 160, `ZCN=1 RDA=1` in r160/ty)

`ZCN` replaces every let-in inductive in the typing env by its
`mvp_zeta_block` image (only convSpec0 changes). Results:

* cert conj 9 (`mvp_fields_okb_g`, the type_Conv f8 failure) now PASSES;
  cert fails {20,21,23}; gate fails unchanged {1,7,10,12,15,16,17,18,23,24,25};
* keys grow 18 → 34 (convSpec0 ×2, conv_ctx_inst, conv_prims, All2,
  All×5, All2i×2, ctx_inst×3, case_side_conditions/branch_typing ×2,
  primitive_typing_hyps, All_local_env); keyfails 8 → 13;
* gate eval 15 s → 44 s, cert 7 s → 35 s;
* 58 tau FAILs, almost all inside the two convSpec0 copies (bodies 16, 19,
  21 failing ctors each) and the new keys. First failing fields are copy
  fields whose reduct contains a born occurrence under a container or
  under a delta-unfolded constant: `is_relevant`/`is_irrelevant`
  (`∑ s, typing … × Box …`), `conv_predicate`, `conv_mfixpoint(_up)`
  (`All2 (… conv_term …)`), `lift_typing0`, `on_def_type/body`,
  and β-redexes `(λΣ Γ …) @ …`.

Conclusion: layer 2 by itself only moves the failure from type_Conv f8 into
the convSpec0 copies; those are C2b-class fields (born occurrences inside
reduced copy fields, with delta of env constants in the reducer). Layer 2
should be built after, or together with, C2b. The delta part uses the
existing env-constant steps of the copy table (`mvp_env_consts`), so it
is not a new class, but this must be confirmed when the C2b key walk exists.
