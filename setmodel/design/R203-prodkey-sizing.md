# Run 203: sizing the prod-key route for gate 25 (scratch only)

Base 3b7401c81 (run 202 docs commit). **No `.v` file changed.** Every experiment ran on the extracted
native driver (`design/r185/REBUILD.md` pipeline, run-202 `ty/` tree copied to the run-203 scratch dir),
`OCAMLRUNPARAM=o=120`, driver flag `g` (the born_ft2s third fold arm), mode `top` (typing-top). The scratch
hacks are archived as one diff, `r203/hacks.diff.txt`. Tags: [M] measured, [I] inferred from code or
outputs, [G] guess.

## 0. Scratch hacks (all controlled by env vars; with none set the driver is byte-for-byte the base behaviour)

| var | where | what |
|---|---|---|
| `X203H`, `X203R`, `X203K` | `TyExt.rocq_X_ty_ft2g` | `X203R` rounds of `mvp_ft2_s` (each feeds the previous ft2 back); `mvp_gens_okh` heads `X203H`; δ list = the 5 run-202 constants plus the names in `X203K` (`all` = every env constant, 880) |
| `X203X`, `X203XH` | same | port of the run-202 `xround` deep loop (x202-hack) |
| `X203S` | `NestedMvpBornRank.mvp_brank_okb` (shadowed) | SCC-level rank: Tarjan over `mvp_bdeps`; a link is accepted iff `j < norig` or comp(owner) ≤ comp(key) (comp ids in reverse topological order), i.e. intra-SCC links allowed |
| `X203H16` | `NestedMvpBornFieldCkC.mvp_born_tyck1` | accept the field if the inferred type is *any* sort (instead of `== tSort σ`) |
| `X203H23` | `NestedMvpArgSOpenZ14.mvp_sopenz14_arg_mb` | skip the `mvp_check_cvia` typing of the argument (keep closedness and level checks) |
| `X203D16`, `X203D23` | same files, plus `born_armb` | diagnostics only |

New driver modes `d33` (ranks, links, owner keys, SCCs) and `d16` (per-key `mvp_born_tyck_kb`).

K2 (the δ list used below) = conv_predicate, conv_branches, conv_mfixpoint, conv_mfixpoint_up,
lift_sorting, option_default, j_term, j_typ, j_univ, j_rel, on_def_type, on_def_body, on_obligation,
conv_branch.

## 1. Correction to run 202 [M]

Run 202 reported "deep generator, heads REC,prod,sigT, 4 rounds: gate-25 = 0". **That is wrong.** Run
202's own output `r202/xh-REC,prod,sigT-4.txt` has 17 `G25` lines, and the run-203 port of its generator
(`X203X=4`) gives the same 17 fields. With heads sigT,prod the floor of the prod route on the current code
is **17 fields, not 0**. It stays 17 for every δ list from K2 up to all 880 constants (bisection by
quarters and halves: always 17) and for 2, 4 or 8 rounds. Wider heads (§4) reach 5. So the prod route alone
cannot close gate 25. A2 still closes (no ι modulo δ needed): the 17 do not contain A2 rows.

## 2. Fields left on the prod route [M]

sigT,prod + K2, R=2 or R=4: 17 fields (`r203/g25-K2-sigTprod.txt`):
- bodies 16 and 20 (convSpec0): conv_Case, conv_Fix, conv_CoFix, conv_fix_up, conv_cofix_up (10);
- bodies 18 and 24: conv_ctx_inst_ass (2);
- body 22: case_side_info (1);
- body 32: conv_prims_array ×2 (2);
- body 40: All2_cons (1);
- body 53: a prod pair (1).

Broad heads HA = sigT, prod, All2, All, All2i, conv_ctx_inst, ctx_inst, convSpec0, case_side_conditions,
conv_prims, All_local_env, All_local_env_c, case_branch_typing, primitive_typing_hyps, with K2: 5 fields
(`r203/g25-K2-broadheads.txt`):
- bodies 16 and 20, conv_Case q=27: `conv_branches @ (λΓ t u A. up(convSpec0 copy)) @ …`;
- bodies 30 and 41, All2_cons: a nested triple prod over mfixpoint defs (dtype, dbody under
  `app_context … fix_context`, rarg Box);
- body 55, prod pair: `up(let brctxty := case_branch_type … in …)`, a let-in inside the field.

[I] The body-55 field needs ζ inside the field, which is the zeta env (NOT approved). conv_Case is probably
the same let (case_branch_type), seen through conv_branches. [G] All2_cons needs one more prod level or
mfixpoint-specific δ (dname/dtype/dbody projections are in K2-plus runs and did not help).

## 3. T1: gate 33 (`mvp_brank_okb`)

**[M] The cycle.** Under sigT,prod + K2, R=4 (nkeys 71, `r203/diag-g33-scc.txt`) there is exactly one
non-trivial SCC: **{key19 convSpec0/5 (second-level copy), key26, key25, key24 prod/2}**, with edges
19→26 (convSpec0 field 27 is ik_fixed in the container and ik_rec into body 27), 26→25, 25→24 and 24→19.
The brief's hypothesis, convSpec0 ↔ conv_ctx_inst, is **not** what fails: the cycle runs through a chain of
prod keys. The rank relaxation diverges (rk = 72 = nkeys+1) on the SCC. That also makes key15 (first-level
convSpec0) fail on its links to 19 and 26, though key15 is not in the SCC. The other self links (19→19,
All2i 47/48) are fine.

**[M] SCC hack.** With `X203S=1` gate 33 passes, and nothing new fails: gate {7,12,15,16,25}, cert {21,23}
(gate 16 and cert 23 are independent of gate 33, §4).

**[I] What the rank buys** (`theories/ModelNestedBornRealBwd.v`):
- `born_copy_fwd_r` (copy ⊆ container) is an lfp induction on the target τ relation and needs no rank.
- `born_copy_bwd_r` (container ⊆ copy) is a strong induction on `rk k < n`, then the container's own
  recursion (`cm_rec`/`cm_iblock_least` on `kc k`). A field linked to another key k' calls IH at k',
  which needs `rk k' < rk k`. The file says it outright: the set theory has no ∈-induction, and the rank is
  what makes the induction across keys well-founded.

**[I] Why an SCC rank is not a reordering.** Inside the SCC, key19's field 27 is a value of the prod
container (key26), whose components are values of the prod containers 25 and 24, which hold values of the
convSpec0 container of key19. The keys have *different* containers: convSpec0, a recursive family whose
recursion comes from an earlier model, and prod, which is not recursive. So no single container lfp covers
the cycle, and no order of the four keys gives the IH. The parameter of key19's container is itself
instantiated through the target, so the circularity sits in the container *values*, not just in the
proof order. The bwd half for an SCC needs one of:
- (a) a **joint fixed point**: build the SCC's containers, instantiated at each other, as one mutual block
  with a joint lfp and a joint recursion principle, then run one induction over it. This is a genuinely
  new model construction (a born "SCC container").
- (b) discharge the intra-SCC links through the τ-image branch of `blink_r` (X ≡ timg j Is). This needs
  copy = container for k' first, which is circular unless proved jointly, so it reduces to (a).
- (c) a measure on ZF values (∈-rank). Not available.

Verdict [I]: **mutually nested copies need a genuinely new joint construction, not only a reordering.**

**Size of the real change [G]:**
- gate: SCC computation plus a lazy `if mvp_brank_okb_r201 then true else scc_okb` arm, ~100-150 lines
  in a new file next to `NestedMvpBornRank.v` (205 lines);
- model: a joint SCC bwd theorem with the joint container block, its lfp and its rec principle,
  ~600-1200 lines (`ModelNestedBornRealBwd.v` is 597 lines for the per-key version);
- adapting the `blink_r` users `ModelNestedBornCorrR.v` (368 lines) and `ModelNestedBornDen.v` (use at
  line 1015), plus the gate-33 consumer in `ModelNestedKKBornFoldIx.v`: ~150-400 lines;
- total ~0.9-1.8k lines, 3-6 runs.

The SCC rank itself is NOT approved and was only sized, as the brief asked.

## 4. T2: gate 16 and cert 23

**Gate 16, `mvp_born_tyck_allb` [M]** (`r203/diag-g16.txt`). Only one key fails: key48 All2i/4, field q=4.
- Its target is the prod copy `target.53`.
- Inferred type `Type@{0⊔BasicAst.186⊔BasicAst.625⊔BasicAst.801⊔BasicAst.802⊔Environment.84⊔Environment.8809⊔Universes.2076⊔All_Forall.351⊔352⊔353⊔MSetInterface.28}`.
- Expected `Type@{All_Forall.353}` (the All2i field sort under the instance, `mvp_copy_fsort`).
- Universe check passes.
- The check is exact equality.

[I] Root cause: the prod copy body (body 53, key52) is emitted at the max of its field levels, while the
container slot that holds it is at the All2i level 353. [I] Fix: emit the copy body at the instance sort,
with the level fact `fields ≤ 353` coming from the source typing of the instance. This is the **"cap levels
generator / levels change with level fact" class (approved)**. The alternative, a cumulative `leq` check
in `mvp_born_tyck1`, would change the soundness lemma `copy_born_ok_tyck` (an `up` coercion in the model)
and is not in the approved list. Size [G]: 150-400 lines (levels generator in the NestedMvpBornLevels /
NestedMvpEnvLevels family plus the proof of the level fact). [M] The `X203H16` hack (accept any sort) makes
gate 16 pass, and nothing new fails.

**Cert 23, `born_kargsb_ar_s` [M]** (`r203/diag-c23.txt`). Only one key fails: key52 prod/2.
- Its first argument against the parameter type `Type@{All_Forall.353}` is
  `up[…→353](All2 A B (λ.. eq_decl_upto_names) (bcontext term #0) (cstr_branch_context (ci_ind #1) #2 #3))`.
- Sub-checks of `born_armb`: dtype ok, side ok, `mvp_arg_capb_n14` false. Inside it, n13 is false;
  `sopenz14` has closed, levels(a), levels(T) all true and T : Type@{353+1}, but `mvp_infer_cva` of the
  argument in the hole context returns **NONE**.
- Every sub-argument infers on its own. The 4th has type `list@{…}[context_decl[up t, up[210→802](up[625→210] term.0)]]`,
  while All2 expects a list of `up[…→217](context_decl[up t, up[625→802] term.0])`. The 5th has type
  **`context`**, a type-alias constant, against `list A`. The caps carry `up` types (#0 : up[…→352](branch …),
  #3 : up[…→351](constructor_body)).

[I] Root cause: the All2 application fails on argument-type comparison, which needs δ of `context` and
`up` normalisation (collapsing up∘up, an up on the element versus an up on context_decl). The δ part is the
**δ-developed comparison (born_dl / born_nokx) class, approved**. The `up` part may already be covered by
the existing cv oracle once δ fires [G]. Size [G]: 100-300 lines (a δ-developing arm in the n14 argument
check, lazy, and its soundness through the existing δ-conversion lemmas). [M] The `X203H23` hack makes cert
23 pass, and nothing new fails.

[I] Gate 16 and cert 23 come from one source spot: the All2i over case branches (`case_side_conditions` /
`case_branch_typing`) whose relation is `λ.. prod (All2 eq_decl_upto_names (bcontext …) (cstr_branch_context …)) …`.

**[M] What fails next with all three hacks.** Gate {7,12,15,25} and cert {21}, the same failing *sets* as
the base. But cert 21 (`born_keys_okb`, per-key field facts, `r203/kf-cert21.txt`) grows from 36 failing
key fields (keys 15 and 18, 18 each) to 106: key15 48, key19 40, key16 All_local_env 4, keys 24/25/26 prod
2 each, keys 27/28 All 2 each, key48 All2i 2. keyfails = {15,16,19,24,25,26,27,28,48}. These are the
gate-25 shapes again, now at key level (lift_typing0 redexes, `(#2) @ (#1)` relation applications). Cert 21
already fails on the base, but the prod route roughly triples its work.

## 5. T3: upper bound (all hacks on)

Native lines (single runs in `r203/runs.txt`; clean timings below):

| variant | gate fails | cert fails / nkeys | g25 |
|---|---|---|---|
| base | {7,12,15,25} | {21} / 41, keyfails {15,18} | 47 |
| sigT,prod + K2, R=1, all hacks | {7,12,15,25} | {21} / 61 | 27 |
| **P2** = sigT,prod + K2, R=2, all hacks | {7,12,15,25} | {21} / 71, keyfails {15,16,19,24-28,48} | **17** |
| **HA2** = broad heads + K2, R=2, all hacks | {7,12,15,25} | {21} / 73, keyfails {15,16,17,19,23-28,32,41,50} | **5** |
| sigT,prod, base δ only, R=1 (cheapest prod) | {7,12,15,16,25} | {21,23} / 42 | 47 |
| sigT,prod + K1 (4 names), R=2 | {7,12,15,16,25,33} | {21,23} / 50 | 42 |

Timings, 3 interleaved rounds, serial, `OCAMLRUNPARAM=o=120` (`r203/t3-timings.txt`):

| variant | gate (r1/r2/r3) | cert (r1/r2/r3) | load |
|---|---|---|---|
| base | 25.8 / 25.4 / 25.4 s | 13.4 / 13.2 / 13.1 s | 6.1-7.5 |
| P2 (17 fields) | 35.3 / 35.8 / 36.1 s (+39 %) | 19.2 / 19.3 / 19.7 s (+46 %) | same |
| HA2 (5 fields) | 35.8 / 36.1 / 35.7 s (+40 %) | 17.9 / 17.9 / 17.9 s (+35 %) | same |

Bounds accepted by the user: gate ≤ 27 s, cert ≤ 15 s. **Both prod variants are over both bounds**: gate is ~36 s against 27 s (+9 s), cert is 18-20 s against 15 s (+3-5 s). Note that HA2 is no more expensive than P2, and its cert is cheaper (the broader heads replace some deep prod chains), so if the route is pursued at all HA2 dominates P2. The R=1 variant (27 fields) ran ~30 s / ~16 s in a parallel (unclean) run, which is still over.

Cheaper key sets [M]:
- Heads sigT,prod with no extra δ add only 1-5 keys, but close nothing.
- K1 (4 names) leaves 42.
- Any useful reduction (to 27 or 17) needs K2 or more, and costs nkeys 61-71.

There is no cheap prefix: the δ walk over K2 is what opens the A/C/E fields, and the keys it creates drive
the cert time. [I] Cost splits roughly into generator time and per-key checks (cert time scales with
nkeys: 41→71 keys, 13.4→~19 s). [G] Restricting prod heads to the fields that need them would need a
per-field head filter. It cannot drop below the keys of the 30 fields it closes (they are second- and
third-level copies), so it is unlikely to win more than ~2-3 s.

## 6. T4: decision table

| # | piece | needed for | approved? | evidence | size [G] | depends on |
|---|---|---|---|---|---|---|
| 1 | K2 δ list in `mvp_ft2_s` plus prod heads, R=2 | 47→17 fields | yes (convSpec0 via born route (A), δ-developed) | [M] §2 | 20-50 lines (gen list, untrusted) | — |
| 2 | gate 16: prod-copy body sort at the instance level, with level fact | gate 16 | yes (levels change with level fact) [I] | [M] diag, hack passes | 150-400 | 1 |
| 3 | cert 23: δ (`context`) plus up-normalised arg comparison in n14 | cert 23 | yes (δ-developed comparison) [I] | [M] diag, hack passes | 100-300 | 1 |
| 4 | SCC-level rank plus joint SCC bwd model | gate 33 | **no** (sizing only) | [M] SCC, hack passes; [I] joint fixed point needed | 900-1800 | 1 |
| 5 | broader heads (HA) | 17→5 | yes (same generator class) | [M] | 10-30 | 1-4 (more keys: 73) |
| 6 | ζ inside fields (let brctxty) | prod pair, conv_Case (≤3 of 5) | **no** (zeta env) | [I] | not sized | — |
| 7 | All2_cons over mfixpoint (2 of 5) | last 2 | unknown class | [G] | unknown | 5 |
| 8 | cert 21 growth (36→106 failing key fields) | cert 21 (already failing) | n/a | [M] | not sized | 1 |
| 9 | cost | bounds 27/15 s | **over** | [M] T3 | — | — |

Recommended order (only if the user approves item 4 and lifts the cost bound): 1 → 3 → 2 → 4 → 5, then
decide 6/7. If item 4 is not approved, the prod route **cannot land at all**: gate 33 breaks as soon as
item 1 lands, because K2 creates the SCC keys. Then gate 25 stays at 47 on the current route.

## 7. Not determined
- Whether the SCC can be avoided by not generating prod keys under key19's field 27. That field is a
  conv_Case/conv_branches shape, which stays open anyway (it is in the 17 and the 5), so the cycle may
  buy nothing. This was not tested: a per-field key filter is needed.
- The exact `up`-normalisation part of the cert-23 failure (only δ was identified as definitely needed).
- The generator-versus-check split of the extra cost.
- The 2 All2_cons fields' cause.
