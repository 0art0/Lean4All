# R171 — typing top block: complete obstacle inventory (native only)

Run 171, inventory only. No Rocq theory changes. Scratch r171 (overlay over r161/ty/ext,
run 167 flags + GRP=1 DZ=1 + run 170 fixes XSEM=7 BZUA=1 DZNC=1). Archived
prototype diff and outputs: `design/r171/` (`ext-r171.diff.txt`, `idev.ml.txt`,
`*.out.txt`, `run.sh.txt`).

## 1. Instrumentation added (native)

* `obs tag detail` (TyExt): obstacle logger with context (key#idx, copy, ctor, field q),
  deduplicated; returns *accept* when `ACC=all` or the tag (or its prefix before `:`) is in
  `ACC=tag1,tag2`. Hooked at every sub-check of the cert key walk: field final
  (`field:fixed|rec[-notfree]`, with last lok/bky state), `idx`, `ttlong`, `ttshort`, `capts`,
  `len`, `kok:npars|noicont|nocont`, bky tags (`bky:<tag>` with k', moved args, bs),
  per moved arg `mvchk:<shape>`, cert 23 `c23key:*` / `c23cap:*` per binder sub-check.
* `idev` (main): native prototype of the two approved classes.
  - ι: δ of constants whose body has CASE/FIX (only under IOTA), `tCase` on a constructor
    (branch k, substitute the fields after npar), `tProj` on a constructor, `tFix` with a
    constructor at rarg (fix_subst + rehead of the spine). Stuck forms are logged.
  - hereditary development (HER): re-develop after each β substitution; fuel 400000.
  - β-arguments never fail: each argument not accepted by xok is classified by `mcls`
    (lam-pi[..], var, varapp, ctor, ind-sort, target-sort, prod-sort, sort-sort, constapp,
    case/fix/proj, NEW:...) and checked with the run 170 semantic prototype `smem`
    (`semok` / `unver`).
* `ACCRD=1`: rdalt also accepts when the ι+HER development of spec and rd agree modulo
  deep up/upA stripping (`DSTRIP`), binder names and Ind/Construct instances (`erai`);
  the instance pairs are logged separately (§3.4).
* `CMD="gdiag true"`: per-key conjunct breakdown of gate 7/12 (`mvp_born_keyb_bgb_p`:
  nu,np,ord,s2,beta; `mvp_container_capb_atl_lb` 7 bits at None and at L) and gate 15
  (bad ctors).

## 2. Headline runs

| run | config | gate fails | cert fails | keyfails |
|---|---|---|---|---|
| base | x4 (r170 final) | 7,12,15,33 | 21,23 | 15,16,19,28,29,31,33,61 |
| o6 | + DSTRIP ACCRD (ι+HER, modulo instances) | 7,12,15,33 | 21,23 | 15,19,33,61 |
| o7/o10 | + ACC=all | 7,12,15,33 | 23 | {} |

So with ι + hereditary development + accepting β-arguments + instance comparison
up to certified pairs, keys 16/28/29/31 close; 15/19/33/61 have only the bky
items of §3.5; cert 21 closes completely under ACC=all; cert 23 is the single cap of §3.6.

## 3. Complete obstacle list

Per-field list (o10, every field with at least one obstacle; E = β-arg containing a stuck
CASE/FIX/PROJ, M = β-arg of an approved arm the prototype `smem` does not yet verify, m =
verified by `smem`, P = propositional β-redex):

* All#28, All#29, All#31: All_cons/2: E M m (+ instance pair §3.4).
* All_local_env#16: localenv_cons_abs/5, localenv_cons_def/6: E M m (+ instance pair §3.4 on /5).
* convSpec0#15 and #19 (same 31 fields each): conv_App/19, conv_Case/23 (P), conv_Case/25,
  conv_CoFix/14 (P), conv_Fix/14 (P), conv_Lambda/17, conv_LetIn/16, conv_PI/5, conv_Prod/15,
  conv_beta/12, conv_cofix_up/6 (P), conv_delta/5, conv_fix/12, conv_fix/13, conv_fix_up/6 (P),
  conv_iota_irrel/16, conv_iota_rel/16, conv_quot_ind/24,25,27, conv_quot_lift/26,27,29,
  conv_upA_beta/14, conv_up_Prod/6, conv_up_dom/6, conv_zeta/7, conv_η_fun/7: all E (and M m
  except conv_fix/12, quot_ind/24,27, quot_lift/26,29 which are E m only); plus
  conv_CoFix/11 and conv_Fix/11: bky:tfmiss; conv_Prim/10: bky:mvfit.
* conv_prims#33: conv_prims_array/3,4: bky:mvfit.
* prod#61: pair/0: bky:mvfit.

No other sub-check fails anywhere under ACC=all: no `idx`, `ttlong`, `ttshort`, `capts`,
`len`, `kok:*`, rank/copy (`lok`) failure other than those triggered by the bky tags above.

### 3.1 ι (approved) — fires and is sufficient
iota:case 83 (option/0, option/1, judgment_/0), iota:fix 4; δ of to_family,
relevance_of_family, binder_relevance, option_default, j_univ/j_typ/j_term/j_rel, app,
fst/snd, universes, union, to_nonempty_list_clause_1, this, t_set, is_ok, dtype, dsort.
The run 170 diff (`option_default .. (j_term {judgment_#0 .. {option#1 ..}}) ..` vs `unit`)
closes by ι. Stuck case (404), stuck fix (140), stuck proj (32) on variables occur
symmetrically on both sides (no residual).

### 3.2 hereditary development (approved)
Needed: without HER the k29 fix_context and up-stack differences remain; with ι+HER the only
residuals are up/upA stacking (`(up [unit.0])` vs `(up (up (up [unit.0])))`), closed by deep
up stripping (approved: lift/up stripping in copy checks).

### 3.3 β-argument membership (approved checker, plus one NEW class)
Distinct field contexts (o10): semok 61; approved arms not yet verified natively: lam-pi 49,
ctor 26, var 13 (mostly `list (up X)` vs `list X`, i.e. up-stripping), ind-sort 4. Shapes all
within the approved checker (λ vs Π, variables/var-apps via D, constructors with params and
fields fitting cstr_args, inductives in a sort, target in a sort via tau_ind level facts).

**NEW-A: stuck-eliminator / defined-function arguments.** 61 field contexts (All#28/29/31,
All_local_env#16, convSpec0#15/19), about 470 lines with CASE, plus FIX (12 contexts), CASE+FIX
(18), PROJ (10), FIX+PROJ (4). Exact shapes:
  `CASE : [term.0]`, `CASE : [family.0]`, `CASE : [option.0 (up [term.0])]`,
  `{option#0 relevance CASE}`, `((FIX @ #1) @ {nat#0}) @ CASE : term`,
  `FIX @ .. : list context_decl`, `FIX : Π list t. Π up term. up term`, `PROJ : [term.0]`,
  and before δ (DZNC) the corresponding constant-head applications
  (`j_term #k`, `option_default ..`, `fix_context #k`, `app_context .. (fix_context #2)`,
  `eq_universe (global_ext_constraints #11) : Π t. Π t. Sort`).
These are judgment projections and recursive functions applied to variables: membership needs
either checker arms for tCase/tFix/tProj (and constant heads by δ) — **900–1800** — or
membership by typing inversion if the fundamental lemma is usable on these closed-context
terms — **400–800**.

**NEW-B: propositional β-redexes** (`prop`, 10 contexts, convSpec0#15/19 only: conv_Case/23,
conv_Fix/14, conv_CoFix/14, conv_fix_up/6, conv_cofix_up/6; arguments #0/#1). Run 170's bzdev
refuses β when the sorts are propositional; the development must allow it with an argument
that is a proof (membership of a proof in a Prop is proof-irrelevant in the model, but the
arm and its interaction with sleq must be proved). **150–300**.

### 3.4 Instance cumulativity in the comparison (NEW-C, small)
After ι+HER+up stripping the only structural residual is a `prod` instance mismatch
(`ind-inst`), spec vs translated:
* All#31 All_cons/2: prod@{PCUICFixObligation.77, .77} vs {All_Forall.78, .78}
* All#29, All#28 All_cons/2: prod@{EnvironmentTyping.513, max(0, ET.517, ET.524, Universes.2076)} vs {All_Forall.78, .78}
* convSpec0#15/#19 conv_App/19: same spec instance vs {EnvironmentTyping.505, .505}
* All_local_env#16 localenv_cons_abs/5: same spec instance vs {EnvironmentTyping.1171, .1171}
The native oracle accepts these (it is permissive: it also accepts `super u ≤ u`), so the
Rocq side must certify them. **Universe pairs to certify** (record): the 4 distinct
(spec instance, target instance) pairs above, both components, for `prod` (cumulative in
both parameters). Rocq: copy check comparing tInd instances up to cumulativity with these
pairs in the certificate: **150–300**.

### 3.5 bky items (moved-argument keys, approved generator/key class)
* `bky:tfmiss` convSpec0#15/#19 conv_Fix/11, conv_CoFix/11: key k'=All/2 with
  bs=[context; mfixpoint (up t) term; global_env_ext], moved=[] is missing from tf:
  generator change (add that key; risk: new copies → rerun the inventory).
* `bky:mvfit` prod#61 pair/0 (k'=convSpec0/5, moved [#0; app_context (up context_decl..) #1
  (fix_context #2)]), conv_prims#33 conv_prims_array/3,4 (moved [#5;#3], [#6;#4]),
  convSpec0#15/#19 conv_Prim/10 (k'=conv_prims/3, moved [eq_universe (global_ext_constraints
  #11); #10]). Per-arg (`mvchk`): the variable args (`#k : global_env_ext/context`) are
  membership-verified (semok, approved); the two constant-head args
  (`app_context .. (fix_context #2)`, `eq_universe (global_ext_constraints #11)`) are NEW-A.

### 3.6 cert 23 (cap levels, approved generator change)
`rocq_X_born_kargsb_ar_s`: first disjunct fails on many keys, the arb route fails only on
conv_prims/3 through `mvp_cap_tel_wb`: cap1 `Π t. Π t. Sort` (the eq_universe relation) has
`mvp_ufreeb`/`mvp_levels_wb` false: its Prod annotations mention
`Stdlib.MSets.MSetInterface.28` (sort `max(1, MSetInterface.28)`), which is not in
L = mvp_levels. All other sub-checks true (closed, check, check_app, cap_sort_cvb, relevance).
Fix: include cap-type levels in L (generator/levels change) and certify the level facts
(record: MSetInterface.28 ≤ L-closure). **50–150**.

### 3.7 gate 7, 12, 15, 33
`gdiag` (b and bo identical): failing keys are convSpec0 (gate idx 15, 19) and prod (53, 56);
only `mvp_beta_key_okb_n3b` fails (bgb=11110), plus `mvp_lead_xb` for convSpec0 in the capb
conjunct (atlNone=1011010, atlL=1111010; prod atl=1111110); recb and caps_closed true.
Gate 15: convSpec0 keys, bad ctor conv_iota_irrel only (np, cap true). These are the old-chain
single-β checks on exactly the group keys of R169 (convSpec0 and prod); they are discharged by
group realization through convSpec0's translated block (approved) with the β check replaced by
the developed one (ι + HER + membership, approved/NEW-A as above). The native redirect itself
(R169 generator step G) is not prototyped, so these four conjuncts are classified, not
mechanically re-checked. Gate 33 = SCC k19↔k17, group realization (approved).
ZCN (let-in containers) is on in every run; no let-in obstacle appears in the list
(conv_LetIn/16 and conv_zeta/7 only carry E/M arguments).

## 4. Classification and Rocq estimates

| class | status | Rocq lines |
|---|---|---|
| port run 167 generator passes (RDU/RDC/UPB/BTR/FBR) | approved | 250–600 |
| generator: tf key All/2 (tfmiss), cap levels in L (cert 23), moved-arg keys (mvfit) | approved | 200–500 |
| δ (DZNC) + deep up/lift stripping in copy checks | approved | 200–400 |
| β/zeta under binders and up/upA (BZ, BZUA) | approved | 300–600 |
| hereditary development | approved | 150–300 |
| ι-reduction (δ of CASE/FIX constants, case/proj/fix on constructors) | approved | 300–500 |
| semantic membership checker (λ/Π, var-app, ctor, ind in sort, target in sort) | approved | 800–1500 |
| capture permutation, identity on top keys (PERM) | approved | 150–300 |
| C1/C2a/C2b (R160-C2b.md) | approved | 1250–2650 |
| let-in containers (R160-letin.md) | approved | 1050–2250 |
| group layers remaining (R169 §4: genv 150–250, FoldK 150–250, rank 300–600, bwd 400–700, Den/CorrR 400–700) | approved | 1400–2500 |
| **NEW-A** stuck-eliminator / defined-function β-arguments | new | 900–1800 (400–800 via typing inversion) |
| **NEW-B** propositional β-redexes in development | new | 150–300 |
| **NEW-C** Ind instance cumulativity in copy comparison (4 prod pairs) | new | 150–300 |

Approved total ≈ 6050–12100; new ≈ 1200–2400 (750–1400 with inversion);
grand total ≈ 7250–14500 (central ≈ 10500). Universe certificates: the 4 prod instance
pairs (§3.4), the MSetInterface.28 level fact (§3.6), on top of PT162 / PT169 (456 pairs).

## 5. Build plan (ordered)

1. Generator: port run 167 passes; add tf key All/2 and cap levels in L; rerun this
   inventory natively (confirms no cascade from the new key).
2. Copy-check layer: δ (DZNC) + deep up/lift stripping + NEW-C instance cumulativity with the
   recorded pairs.
3. Development: β/zeta under binders and up/upA, then ι, then hereditary iteration
   (NEW-B propositional arm included here).
4. Membership checker: approved arms first (closes all M items and the mvfit variable args),
   then NEW-A (decide checker arms vs typing inversion before starting).
5. C2b steps 1–4, then let-in (R160-letin), then extend the walk (C2b 5–6).
6. Group layers (R169): genv agreement, FoldK kept_ok, group rank (gate 33), group bwd,
   Den/CorrR transport; gate 7/12/15 via convSpec0's translated block with the developed β check.
7. Certify universe pairs (PT162/PT169 + §3.4 + §3.6), frozen gate arm, long-test-typing.

## 6. Verdict

**New classes: NEW-A (stuck-eliminator / defined-function β-arguments), NEW-B (propositional
β-redexes), NEW-C (Ind instance cumulativity in copy comparison).** Everything else on the
typing top block is within the approved classes. NEW-A is the only large item and is spread
over 6 keys (All#28/29/31, All_local_env#16, convSpec0#15/19); NEW-B and NEW-C are small and
local.
