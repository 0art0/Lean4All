# R210: does a global-environment conversion lemma unlock most of `typing`? (scratch only)

Run 210, base 06a8e204b. No `.v` file changed. Every experiment was run on a hacked copy of the extracted
native driver in the scratch dir. The hooks are archived in `r210/hacks.diff.txt` and the scripts in
`r210/scripts.sh.txt`. Tags: [M] measured, [I] inferred, [G] guess.

**Hypothesis evaluated (not proved, not sized):** GLOBAL CONVERSION. Any inductive declaration of the env
(including `typing` itself and `convSpec0`) may be replaced by one with the same shape whose constructor
argument types and indices are convertible (β, ζ at uses, δ, ι, universe-checked annotation changes). Same
shape means the same params, the same number and names of constructors, and the same `cstr_args` length,
names and let-ness, arities and index count. wf and the 17 public theorems are assumed to transfer.

**Hack shape check [M].** The hack checks the shape on every rewritten declaration, through
`r210_shape`/`r210_md` in `Pre.ml`, which print `R210SHAPE … OK|BAD` and `PRE r210_shape_ok`. It compares
params count, bodies, ctors, `cstr_args` length and names, let/assumption kind per entry, `cstr_arity` and
indices count. The negative control works: the run-207 P1 (ζ of convSpec0's lets) prints
`R210SHAPE pass_env:convSpec0 BAD`, while let-keep (R209) prints `OK`.

So **P1 itself is NOT an admissible global conversion**, because it removes let entries. Every "pure"
line below uses let-keep (`R209LETKEEP=1`). That an env variable really reached the binary was confirmed
each time, by its printed counters (`PRE r210d:context=2`, `R210GUL …`, `D16FAIL …`) appearing only when
it was set.

## Native lines (mode `g top`, `OCAMLRUNPARAM=o=120`)

| variant | gate fails | cert fails | gate r1/r2/r3 (s) | cert r1/r2/r3 (s) |
|---|---|---|---|---|
| HEAD | {7,12,15,25} | {} | 25.7/25.3/25.9 | 16.5/16.3/16.4 |
| LK | {7,12,25} | {} | 28.7/28.6/28.2 | 18.0/17.6/17.5 |
| LK+memo | {7,12,25} | {} | 25.0/24.7/24.7 | 15.9/15.5/15.6 |
| L4 | {7,12,25} | {} | 25.9/26.1/26.0 | 15.7/15.8/15.8 |
| L4+memo | {7,12,25} | {} | 22.3/22.2/22.3 | 13.8/13.8/14.1 |
| P1 | {7,12,25} | {} | 22.3/22.5/22.8 | 14.1/14.3/14.4 |

Variant key:
- HEAD = `ty-head.exe`.
- LK = run-209 let-keep on `convSpec0` (shape OK).
- L4 = LK + targeted δ of `context` (below).
- L5 = L4 + δ of `lift_typing0,lift_sorting` inside convSpec0 (shape OK).
- `+memo` = scratch memo of `mvp_zeta_gd`.

**Best admissible line [M]: L4.** It printed
`gate {7,12,25} | cert {} nkeys=41 keyfails={}`, G25 = 47 (`r210/variants.txt`), with every rewritten
declaration shape-checked OK.

## T1. Per failure

### Gate 15 [M]: yes, closable by conversion

The let-keep conversion closes it, as found in R209. Perf: the memo answers the R209 question. A scratch
memo of `mvp_zeta_gd` (physical-equality cache, `R210MEMO`) leaves the call count unchanged (28088) and
recovers most of the let-keep overhead, see the table. [I] So the +12-14% is mostly the recomputation of the
zeta image. The rest comes from the let-ful declaration itself (larger terms, `mvp_has_letb` scans).
- A theory-side equivalent would be computing the zeta image once per env, not per lookup, e.g. a
  pre-zeta'd decl table threaded into `mvp_container`/`mvp_bcontainer`/`NestedMvpIContainerIx`.
- That is a gate-structure change, not part of the conversion lemma.

### Gates 7/12 (cause C) [M]

Built a diagnostic (`R210GUL`/`R210GUL2`/`R210KB`/`R210CAPB`/`R210CV` printfs in
`mvp_born_okb_gulb`, `mvp_born_keyb_mtgb_s`, `mvp_copies_validb_in`, `mvp_caps_okb_sh`; `r210/g7g12-diag.txt`).
On P1/LK the eight gulb conjuncts are:
`closed allb ctorsb consb origs = true`, **`kb = copies = capb = false`**.
1. `kb` fails only at key#36 `prod/2`, the case_branch_typing pair. Its β-redex binder is `Γ:context`, and
   the argument annotation is `list (context_decl …)`.
   - Forcing `mvp_beta_argb` to true (`R210BETAOK`) or to the `beta_argc` route (`R210BETAC`) does NOT move
     gates 7/12. The 38 eqA failures are not decisive.
2. **Targeted conversion closes `kb`.** Unfold `context` only inside argument 2 of the `case_branch_typing`
   application in `typing` (2 sites, `R210D=TYPING:context R210DIN=case_branch_typing:2`, shape OK).
   - Then `kb = true`, with no new failures anywhere: cert {} and nkeys 41 are unchanged.
   - The global unfold (R207 T3) and the wider variants e2/e3 instead break the *other* side. The containers
     All_local_env_c, ctx_inst, All_def_*_c, primitive_typing_hyps and convSpec0 expect `Γ:context` binders,
     which gives gate 18, cert {21,23} and keyfails {8,11,12,…}.
   - The R187 "C2 xok" failure (oracle infer of `app_context #1 (fst …)`) did not arise once the binder is
     unfolded on this one site.
3. `copies`/`capb` fail only on `convSpec0/conv_App q=21`, the A2 field `lift_typing0 (λ x x0. … target …) (judgment …)`.
   - With the wrapper δ (L5: `lift_typing0`+`lift_sorting`; both are needed, each alone leaves G25 = 47),
     conv_App passes.
   - But the first failing ctor then becomes **conv_Case q25/q27**, class C: `conv_predicate`/`conv_branches`
     containing the target. Before, `forallb` stopped at conv_App, so these were masked.
   - δ of conv_predicate/conv_branches/conv_branch/conv_mfixpoint(_up) (x1) moves the first failure on to
     `All_local_env/localenv_cons_abs q6`. That is a copy-instantiation β-redex `(λ Γ. upA(…)) @ …` created by
     the copy generator from the δ'd All_local_env predicate. A declaration rewrite cannot reach it.
   - At that point gate 33 (SCC) also appears.
   - **So gates 7/12 are not closable by conversion alone.** Conversion removes their first blocker (cause C,
     2-site δ) and their second (A2 conv_App, wrapper δ). The third is class C plus the generated
     All_local_env copy redex, and that needs the prod route with a joint SCC fixed point.

### Gate 25 (47 fields) [M]

Field counts per variant (`r210/variants.txt`, all with the targeted `context` δ):

| variant | rewrite (convSpec0 only) | G25 | gate | cert / nkeys |
|---|---|---|---|---|
| L4 / e4 | let-keep or P1 | 47 | {7,12,25} | {} / 41 |
| w1, w2, w3 | δ lift_typing0 only / lift_sorting only / is_(ir)relevant | 47 | {7,12,25} | {} / 41 |
| L5 = w4 | δ lift_typing0+lift_sorting (+ι) | **35** | {7,12,15,16,25} | {23} / 49 |
| w5, w6 | w4 + is_relevant / is_irrelevant | 35 | same | same |
| x1 | w4 + δ conv_predicate, conv_branches, conv_branch, conv_mfixpoint(_up) | **27** | {7,12,15,25,33} (H16/H23 on) | {21} / 56 |
| v3 | all R207 W3 wrappers | **23** | {7,12,15,16,25,33} | {21,23} / 56 |

Per class:
- **A (16) and A2 (8): closable by conversion [M].** δ of lift_typing0+lift_sorting with ι removes all 24.
  - But the δ-ι image is `prod (option_default …) (sigT …)`, which creates **12 new failing fields** in the
    new prod/sigT copies (pair q5/q6 ×4, existT q6/q7 +6). Net 47 → 35.
  - The new fields are recognisable only by unpack (R207 P3/P4, an isomorphism, not a conversion) or by the
    prod-copy route.
- **C (16): 12 removable by conversion, but only into prod copies [M].** δ of conv_predicate/branches/
  mfixpoint + ι removes conv_Case q25/27, conv_Fix/CoFix q16 and conv_fix_up/cofix_up q8 (12 fields).
  - It adds All2_cons q6/q7, All3_cons q9 and a second conv_ctx_inst_ass (+4), and it creates the SCC
    {convSpec0 copy, prod keys}, i.e. gate 33.
  - The 4 remaining C fields are intrinsic: conv_ctx_inst_ass q10, conv_prims_array q6/q7, All2_cons q7.
    These are nested convSpec0 under generic containers with a λ-family relation (R187 C2b / R207 "9
    intrinsic"). [I] No conversion of the declaration changes that.
- **C2 (2)**, case_side_info q12 and All2i_cons q13: unchanged in every variant [M]. These are a nested
  All_local_env whose predicate matches on its bound judgment; it needs the NEW-A membership arm [I].
- **E (2)**, All_cons q4 (FixObligation prod): unchanged in every variant [M]. It is a `prod`-typed premise,
  so unpack, not conversion [I].
- **existT (4)**: unchanged [M]. These are sigT copies, so unpack [I].
- localenv_cons_abs/def and All_cons q5 (the A-class part living in All_local_env/All copies): unchanged even
  when `All_local_env` is added to the rewritten set (x2 = x1) [M]. The redex is created by copy
  instantiation, not by the declaration [I].

**Fields closable by conversion alone:** 24 (A+A2) + 12 (C, into prod copies) = 36 of 47 by identity, but
the best measured count is 23. That is because conversion only moves them into prod/sigT copy fields, and
those need unpack or a joint SCC fixed point.

### Is the R207 P2 regression a hack artefact? [M]

Diagnosed on L5/w4. In the w4/x0 runs only `lift_typing0`+`lift_sorting` are δ'd and the sort fixups are
off; with the fixups on (e6) the result is identical.
- **Gate 16** (`D16FAIL`): one field, convSpec0 copy q19. Its target is the prod copy `target.20`, inferred
  at the max of its field levels (with BasicAst levels) against the expected slot sort.
  - This is exactly the R203 class "cap levels generator / levels change with level fact" (approved).
  - [M] The `R210H16` hack (accept any Sort) closes it with nothing new. So it is inherent to the current
    generator, not a hack artefact.
- **Cert 23** (`D23FAIL`): one arg check, the δ'd All_local_env predicate `λ Γ:context. upA(Π _:judgment. Type, λ j. up(prod …))`
  against `Π Γ:context. Π _:judgment. Type@{1171}`.
  - This is the R203 class "δ-developed comparison" (approved) plus annotation levels on the upA.
  - [I] A real rewrite could choose matching annotations, so this is partly an artefact of keeping stale
    upA levels.
  - [M] The `R210H23` hack closes it with nothing new.
- **Gate 15 / kb** (keys #15, #20 `convSpec0/5`, the TYPING P-instantiation): `capatl=false` (falls back to
  `ue`), and `mvp_beta_key_okb_n3b` is false. No new `mvp_beta_argb` failure (48 = 48 [M]).
  - [I] The convSpec0 copy now contains prod/sigT sub-copies whose fields are not β-recognised: the same
    symptom R207 saw at keys 9/12. Not attributed further; time box.
- **Gate 33 and cert 21**: appear only when the conv_* wrappers are δ'd (x1, v2, v3), which creates prod
  keys in an SCC with the convSpec0 copy. Inherent: this is R203 item 4 (joint fixed point, not approved).

## T2. Best combined variant

L4+memo (shape-preserving: letkeep + targeted `context` delta, zeta memo hack): `gate {7,12,25} 22.2-22.3 s | cert {} nkeys=41 keyfails={} 13.8-14.1 s` vs HEAD `gate {7,12,15,25} 25.3-25.9 s | cert {} 41 16.3-16.5 s` (-13% gate, -15% cert). Without the memo, L4 is 25.9-26.1 s / 15.7-15.8 s (about HEAD speed).
- L4 is 2.6 s faster than LK at gate: [I] the targeted δ makes key#36 pass early instead of running the
  failing oracle fallbacks.
- The memo is a checker change (once-per-env zeta image), not part of the conversion. Only L4 without the memo
  is a pure conversion line.
- Shape: every L4 rewritten declaration (`convSpec0` via let-keep, `typing` via the 2-site δ) printed
  `R210SHAPE … OK` [M].

## T3. Verdict

What global conversion unlocks (measured):
- gate 15 (let-keep β of get_proj; perf needs a once-per-env zeta image);
- the `kb` part of gates 7/12 (cause C) by a 2-site δ of `context`;
- the conv_App blocker of gates 7/12 and all 24 A/A2 fields (wrapper δ + ι);
- 12 class-C fields (conv_* wrapper δ + ι).

What it cannot unlock, and why:
1. Every field it "closes" in gate 25 reappears as a field of a prod/sigT copy: 12 from A/A2, 4 from C.
   Recognising those needs either the unpack isomorphism (not a conversion) or the prod-copy route.
   - The prod-copy route needs the **joint SCC fixed point** for gate 33 (R203 item 4, 0.9-1.8k [G], not
     approved).
   - It also needs the level-fact generator for gate 16 and the δ-developed comparison for cert 23, both
     approved.
2. The 4 intrinsic C fields (λ-family relation under generic containers) and C2 (2, the NEW-A membership
   arm) are untouched.
3. E (2) and existT (4) are untouched; they need unpack.
4. The All_local_env copy-instantiation redexes (localenv_cons_abs/def, All_cons q5) come from the copy
   generator. No declaration rewrite reaches them.
5. Gates 7/12 therefore stay failing after every admissible rewrite. Their third blocker is class C.

**Does it unlock most of the proof?** No.
- [M] With the best admissible rewrite (L4), the native line goes from `gate {7,12,15,25}` to
  `gate {7,12,25}`, cert stays clean, and gate 25 stays at 47.
- The more aggressive admissible rewrites trade A/A2/C fields for prod/sigT-copy fields: at best 47 → 23,
  never below.
- They also reopen gates 15/16/33 and cert 21/23, which need checker work that conversion does not supply.
- [I] Of the remaining work, conversion settles gate 15 and the cause-C half of gates 7/12: roughly 1 of
  the 4 failing gates and about 0 of the 47 gate-25 fields once the prod/sigT copies are counted.
- [G] It is about 15-25% of the remaining work. What dominates is the joint SCC fixed point plus the unpack
  isomorphism plus NEW-A, none of which is a conversion.
- One-line lemma size [G]: an env-wide "convertible re-declaration preserves typing" lemma needs at least
  SR-strength machinery (context conversion, constructor/case typing under changed decls), which the fork
  does not have. Comparable to or larger than the R206 semantic route.

## Deviations

- Timings of the exploratory variants were taken in parallel (2-3 jobs). Only the T2 table is sequential and
  interleaved.
- The gate-15 kb attribution after wrapper δ was not drilled to the sub-condition (time box).
- `R210H16`/`R210H23` are checker hacks, used only to show what fails next. No line containing them is
  claimed as admissible.
