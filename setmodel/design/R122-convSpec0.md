# Run 122 — `convSpec0` through the born route (decision D121-2 = A): measurement and blocker

Status: measurement done (recorder, untrusted), one blocker found that needs a decision.
Nothing in `theories/` was changed for this task.

## 1. What was measured

The recorder (`design/upb-recorder/r122/`, extracted OCaml, untrusted) got a switch `TOPC=1`
(`head3z.v`): the top block is then the first replaced container of the environment of
`typing`, which is `MetaRocq.PCUIC.PCUICCumulativitySpec.convSpec0`, over the declarations that
follow it; every existing diagnostic runs unchanged on it.  Mode kb, the acceptance arms of
run 122 (`gul14`, and the oracle of `gul15` in the per-argument diagnostic), the universe
table re-certified in run 122 after the two reorders of `conv_iota_irrel` (384 true pairs
and 32 false ones, the same sets as in run 121).  `convSpec0` asks two more pairs; both are
certified FALSE in Rocq (section 5).  The numbers below are those of the recorder built
after the second reorder; the measurement made before it gave the same results.

| | `convSpec0` as a top block | `typing` (for comparison) |
| --- | --- | --- |
| block | 1 body, 45 constructors, 5 parameters | 1 body, 19 constructors, 2 parameters |
| declarations below / containers | 959 / 12 | 961 / 34 |
| born table (mode kb) | 10 entries, closed | 78 entries, closed |
| born block | 11 bodies | 83 bodies |
| preparation time | 8 s | 46 s |

The table: 0 `conv_ctx_inst`, 1 `All3`, 2 `All2` (on `def`), 3 `conv_prims`, 4 `All2` (on `def`),
5 `All2` (on `term`), 6-9 `prod` (4, 3, 3, 2 captures).  Entries 0-4 are old keys, 5-9 born.

### Acceptance conjuncts (arms of `gul14`)

| conjunct | result |
| --- | --- |
| closure of the table (`mvp_bixk_closedb_n2`) | pass |
| all fields (`mvp_born_allb_n3u`) | pass on the 10 entries |
| constructors, lead and reduction (`mvp_born_ctorsb_n3x2`) | pass on the 10 entries |
| consistency (`mvp_born_consb_t`) | pass |
| copies valid (`mvp_copies_validb_bsh`) | pass |
| cap sorts (`mvp_cap_sorts_okb_u`) | pass on the 10 entries |
| key check: order, s2 | pass on the 10 entries |
| key check: beta fields, and the beta part of the entry check | FAIL on entries 0 and 3 |
| entry check, born-aware form (`mvp_container_capb_atl_lb`, `Some` arm) | pass on the 8 other entries |
| originals valid (`mvp_origs_validb_bsh`) | FAIL (body 0) |

The older form of the entry check (`capb_Le`, the conjunct of the arms before `gul14`) also
fails on entries 2 and 4 (`All2` on `def`), because of the two false universe pairs; the
born-aware form passes on them without these pairs.

### Failing rows by class

- **open beta argument, 3 fields, 6 rows** (`capS.beta.fieldb_w` + `key.beta.fieldb_w`):
  entry 0 `conv_ctx_inst_ass` field 8; entry 3 `conv_prims_array` fields 3 and 4.  The rows
  have the shape of class c6 of `typing` (24 rows there, closed by T2 of this run), but they
  are NOT closed by the oracle of T2: on the three arguments `mvp_xoko_x` answers false
  (`not_lowerable`, like the gate's oracle).  The argument is in the three cases the
  variable just above the fields (`Rel 8` over 8 field domains, `Rel 3` over 3, `Rel 4`
  over 4), of type `context`: it is the last parameter of the block, `Γ`, which the keys
  0 and 3 mention (`ARGS … ;; Rel(0)`).  The oracles lower an argument over field
  domains only.  So these rows are another face of the blocker of section 2 and not a new
  class of field: once `Γ` is a leading field of the constructors (a capture, as proposed
  in section 2) its domain `context` is closed and the subset-selection oracle can select
  it.  This last point is an expectation, not a measurement.
- **no row of class c2 or c3**, and no new class of rows among the per-field checks.
- **new: `mvp_origs_validb_bsh` false.**  It is a conjunct of every `gulx` acceptance and it
  passes on `typing`.  It fails here on the original body; see section 2 (same cause as the
  blocker).  The `ovk` diagnostic: `npars=5 npars_rec=4`, `mvp_block_okb` false, source
  check and parameter check true, one original body, `origs_valid` false; the field it
  reports is field 23 of `conv_Case`, a constant (fixed) field, closed, with no source
  occurrence, and not free of the target.

So, as far as the checks that are instances of classes already solved for `typing` go,
`convSpec0` needs nothing new: classes c2 and c3 do not occur; every failure left (the
three beta arguments, the originals, the τ fields of section 2) comes from the parameter
`Γ`.

## 2. The blocker: `convSpec0` has a non-uniform parameter

`convSpec0 {cf} {gc} typing Σ Γ : term -> term -> term -> Type` has `ind_npars = 5` and
`ind_npars_rec = 4`: `Γ` is a non-uniform parameter (the congruence rules for binders have
recursive premises at `Γ ,, vass na sA A`, `Γ ,,, fix_context mfix`, ...).  It was known that
the OLD capture gate refuses it for this reason (`mvp_block_okb` false, runs 37/91/121).  The
born route was expected to avoid the old gate; it does not avoid this condition:

1. `mvp_block_okb md` (`NestedMvpTarget.v:3239`: finite, no variance,
   `ind_npars_rec = #|ind_params|`) is a hypothesis of the born step theorem
   `mvp_born_target_environment` (`NestedMvpBornBody.v:443`), of
   `nested_target_step_born_env` (`ModelNestedBornStep.v:17`), of `mvp_kkb_step` and
   `mvp_kkb_env_model` (`ModelNestedKKBorn.v:85`, `:121`), and of every born consumer
   (`hblk` in `born_ctor_typed_gb_mt(b)` and the families above them).
2. It is not a removable technicality.  Its third conjunct is used in `mvp_npars_eq` and
   `mvp_rename_arities` (`NestedMvpCtorTyping.v:1100`, `:1110`) because the target block is
   built by `nested_declaration_block`, which declares all the parameters uniform
   (`ind_npars_rec := #|params|`, `NestedMutualDeclarations.v:142`).  And behind it, the
   indexed model of a block works at FIXED parameters: `indexed_rec`
   (`ModelNestedIndexedRealization.v`) recognises a recursive occurrence only when its first
   `n` arguments are the parameter variables, `iblock_operator` is the operator at fixed
   `As`.  A recursive occurrence at a changed `Γ` is classified `ik_fixed`, i.e. a constant
   field that mentions the block itself.
3. The recorder shows this on the born block of `convSpec0`: `tau_nopib` holds, the
   closedness checks hold, but `tau_fields_okb` refuses 11 fields, all with the code "fixed
   field not free of the target": in the original body, fields of `conv_App`,
   `conv_Lambda`, `conv_Prod`, `conv_LetIn`, `conv_Case`, `conv_iota_irrel` and
   `conv_η_fun` (constructors 8, 9, 10, 11, 12, 21, 29; fields in section 5), and one
   field in each of two copy bodies (7 and 8).  The conjunct `mvp_origs_validb_bsh` is
   false in the same way (it reports field 23 of `conv_Case`): an occurrence of the block
   at a changed parameter is viewed as a constant that mentions the target.  The 11 fields
   were not examined one by one; the binder rules (`conv_Lambda`, `conv_Prod`,
   `conv_LetIn`, `conv_η_fun`) are among those whose recursive premise is at an extended `Γ`.

The situation in the development:

- the plain consistency specification supports non-uniform parameters (`rel_block`,
  `AccNExample.v`: `nu_block`);
- a non-uniform DATA parameter of a CONTAINER is supported since run 92
  (`NestedMvpBornNu.v`: `mvp_icontainer_nu`, `mvp_bixn_key`): it is moved to a capture of
  the copy, that is a leading index of the copy and a leading field of its constructors.
  This is how `typing` uses `convSpec0` today (its keys 15 and 18);
- a non-uniform parameter of a nested TOP block is refused by design by the live gate
  (`ModelNestedEnvTests.v:514`, "Rejected: vec declared with a nonuniform parameter").

### What (A) needs

Treat the non-uniform parameters of the top block the way run 92 treats those of a
container: as captures of the ORIGINAL bodies.

- target block: parameters = the uniform prefix (`cf gc typing Σ`); every original body
  gets the non-uniform parameters as leading indices and every constructor gets them as
  leading fields (`nbv_captures` of the original views, empty today);
- the τ step already erases leading capture fields per body (`tau_operator`,
  `skipn (caps p.1)`); it is instantiated today with `caps = 0` on the originals
  (hypothesis `caps0` of `tau_env_model_cons`, `ModelNestedTauNewIndG.v:912`);
- statements that change shape: `mt_params` / `mt_npars` of Section NewIndG (the target has
  fewer parameters than the source), `caps0`, the definition of the model of `kn` from the
  target (`nested_tau_step_at`: the non-uniform parameters move from `As` to the head of
  `Is`), `mvp_block_okb` (third conjunct), `mvp_rename_arities`, and the classification of
  the source fields (`classify_ifield` at `n = ind_npars_rec`).

This is a change to the model construction of the top block and to hypotheses of public
theorems (additive in the sense that the present statements are the case "no non-uniform
parameter", but not a local repair).  Per the brief ("if (A) needs a change to a public
statement, the model, or the copy = container statement, stop and report") nothing was
built.  Size estimate: the syntactic side (views with captures on originals, validity,
typing of the target constructors) reuses the copy machinery, 1500-2500 lines; the model
side (source realization with captures on originals, `tau_source_realization` /
`tau_env_model_cons` generalised) 800-1500 lines.

Alternatives, for the decision:

- (A') the same, restricted to DATA non-uniform parameters (the run 92 restriction
  `mvp_nu_data`); `Γ : context` is data.  This is the proposal above; a predicate
  non-uniform parameter stays refused.
- (S) change the source: declare `Γ` as an index of `convSpec0` in
  `PCUICCumulativitySpec.v`.  The relation is the same; the generated eliminators and every
  `match ... in convSpec0 ...` change, and the dependants in `pcuic/`, `safechecker/`,
  `setmodel/` must be repaired (unlike the reorder of T0, which broke nothing outside the
  hand-written induction principles).  It removes the blocker without touching the model,
  and it also removes the capture `Γ` from the keys 15 and 18 of `typing`.
- (B) the old capture gate: refused for the same reason (`mvp_block_okb`), plus
  `mvp_fields_okb` and `mvp_copies_validb`; no advantage.

## 3. A block that is both a born top block and the container of another block's copies

How the environment level treats `convSpec0` today (layout KK,
`NestedMvpMutualizeKK.v:60`, `mvp_kk_step`): a replaced container `kn_c` is KEPT in the
translated environment, a compiled block is inserted just below it, and the pair
`(kn_c, tg_c)` is recorded:

    Σ′ = ... :: (kn_c, ρ md_c) :: (tg_c, mvp_compile d′ kn_c tg_c (ρ md_c)) :: d′

A later block is renamed along the recorded pairs only if it uses a replaced name as a
container (`mvp_kk_ren`); everything else keeps mentioning `kn_c`.  So the block is handled
twice, and in two different roles:

1. as a top block of its own step: the compiled block `tg_c` gets the plain model
   (leastness included), and `kn_c` is modelled from it (link L6 for that step);
2. as a container: `typing`'s keys 15 and 18 are keys on `tg_c` — an ordinary earlier
   declaration of d′, looked up by `mvp_container d′ k`.  The step of `typing` does not know
   that `tg_c` is a compiled block.

Is the present step theorem applicable?

- For the newest block, yes in shape: `mvp_kkb_step` / `mvp_kkb_env_model`
  (`ModelNestedKKBorn.v`) are the born step in the KK layout.
- For the declarations below the newest block, `mvp_kkb_env_model` asks `mvp_kk_envb`, the
  OLD gate at every replaced step, with `mvp_compile` (the old compile).  It is false on
  `convSpec0`.  Under (A) the fold itself has to use the born compile at replaced steps:
  a variant of `mvp_mutualize_kk` with `mvp_compile_born` (the block `mvp_kkb_mt`), and an
  environment theorem whose replaced step is `mvp_kkb_step` followed by L6.  This is the
  born arm of link L7; it is a new theorem next to `mvp_kk_env_model`, with the same
  statement shape, and needs no change to an existing statement.  It is not written.

Do `typing`'s keys 15 and 18 being keys on the compiled block change anything?  Yes, in
three ways.

- **Which compiled block.**  Today the container of keys 15 and 18 is the OLD compile of
  `convSpec0`: 3 bodies, still nested in itself through `All2`, `All3`, `prod`,
  `conv_ctx_inst`, `conv_prims`.  The table of `typing` therefore contains the nested
  occurrences of `convSpec0` at the instance `typing` as born keys of its own (22, 23, 24,
  25, 26, 29, 39, 40, 41, 55, 56, 57), whose fields point back to the copy of key 18: the
  graph of born links of `typing` is CYCLIC, and every cycle goes through key 18
  (`R122-L6.md`, section 6).  Under (A) the container is the BORN block of `convSpec0`: 11
  bodies and plain.  A plain container has only recursive fields and fixed fields, so the
  copies of key 18 would have no born link at all, only links to original bodies of
  `typing`.  Expected consequences: key 18 has 11 copy bodies instead of 3; the 12 keys
  above leave the table unless `typing` reaches them otherwise; the cycle disappears and
  the ranked theorem of `R122-L6.md` covers the whole table.  This is the main structural
  benefit of (A) and it is NOT measured: the recorder would need the KK fold with the born
  compile, which itself needs the treatment of the non-uniform parameter (the born block
  of `convSpec0` computed today declares `Γ` uniform, which is wrong as a container).
- **The inventory of `typing` changes.**  All the failing rows of the inventory are on
  entries 15 and 18, i.e. on copies of the constructors of the compiled `convSpec0` at the
  instance `typing`.  With another compiled block the rows are the rows of the born block's
  constructors (the same fields, plus the capture fields), so classes c2/c3/c6 carry over,
  but the row numbers and the universe table will change; the final measurement of this
  run is on the present layout.
- **The model of the container at the step of `typing`.**  The step of `typing` uses the
  model of `tg_c` only through `iblock_shape`, `iblock_fixed_point` and `iblock_least` of an
  earlier plain block, which the plain model of the born block provides.  Nothing in the
  statement of copy = container changes.

## 4. Summary for the decision

- The born route on `convSpec0` needs no new class of per-field arm: classes c2 and c3 do
  not occur, and the three beta arguments that fail are the parameter `Γ` itself.
- It is blocked by the non-uniform parameter `Γ`: `mvp_block_okb` is a hypothesis of the
  whole born chain and reflects a real limitation of the indexed model (fixed parameters).
  Decision needed between (A') captures on the original bodies (model-level work, about
  2300-4000 lines) and (S) declaring `Γ` as an index in the source.
- Independently of that choice, the environment-level fold with the born step at replaced
  containers (born arm of L7) is missing.
- If the container of `typing`'s keys becomes the plain born block, the cyclic part of
  `typing`'s key graph should vanish; with the present layout L6 for `typing` needs the
  composed layer described in `R122-L6.md`.

## 5. Recorder details

All the numbers of this note are recorder-only (extracted OCaml, untrusted), except the
status of the universe pairs, which are certified in Rocq.

Runs (sources and outputs in `design/upb-recorder/r122/`), from the recorder directory:

    env KB=1 TOPC=1 DIAG=str:<mode>:<entries> FALSEF=false.txt ./rec4.exe cert.txt 99

| mode | output | content |
| --- | --- | --- |
| `is4:0,…,9` | `t_is4.out` | one line per entry: conjuncts of the born-aware entry and key checks |
| `in4:0,…,9` | `t_in4.out` | the constructors of each key (lead, born, beta, recursive fields) and the failing rows |
| `bar:0,3` | `t_bar.out` | the beta arguments of the failing fields under every open-argument oracle |
| `tbk` | `t_tbk.out` | the τ checks of the born block and the graph of born links |
| `ovk` | `t_ovk.out` | the originals check |

- Entry lines: entries 0 and 3 `capS=FAIL key.beta=FAIL`, the 8 others `capS=pass` and
  every other column `pass` on the 10 entries (`capN`, the arm without universe levels, is
  `FAIL` everywhere and is not required).
- Constructors of the failing keys: `conv_ctx_inst_ass` `nargs=10 lead=9 beta=[8] rec=[9]`;
  `conv_prims_array` `nargs=6 lead=6 born=[5] beta=[3 4]`.
- Beta arguments: `conv_ctx_inst_ass|8|arg0 x=Rel8 … xoko{n=0 ndoms=8 st=1.not_lowerable}
  xokoS{nsel=8 ndoms=8 st=1.not_lowerable} xoko_x=0`, domain `context`; likewise
  `conv_prims_array|3|arg0 x=Rel3` (`nsel=2 ndoms=3`) and `|4|arg0 x=Rel4` (`nsel=2 ndoms=4`).
- τ checks: `closedu_md=1 no_projs_md=1 nopi=1 fields_bad=11 closedu_mt=1 bodies=11 npars=5`;
  the 11 refused fields, all with code 4 (fixed field not free of the target): body 0,
  constructor/field 8/21, 9/19, 9/20, 10/17, 11/19, 11/20, 12/23, 21/23, 29/11; body 7,
  0/5; body 8, 0/3.
- Graph of born links: `keys=10 copies=10 edges=5 bad_edges=0 acyclic=1 maxrank=2`, ranks
  `0 1 2 1 1 0 0 0 1 0`, edges 1 → 6, 2 → 8, 3 → 5, 4 → 9, 8 → 7.
- Originals: `top npars=5 npars_rec=4 nparams=5 block_okb=0 source_okb=1 params_assum=1
  origs_valid=0 origs=1`, `ctor=conv_Case bad=23:const(closed=1,nosrc=1,notg=0)`.
- The two universe pairs asked by `convSpec0` beyond the table of `typing`, both certified
  FALSE in Rocq (so the recorder answers false on them):
  `[0, BasicAst.191, All_Forall.222]` against `[0, BasicAst.191, BasicAst.532, BasicAst.533]`,
  and the same with `All_Forall.223`.

