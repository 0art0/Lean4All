# R181: what remains of the `typing` top block (native diagnosis, run 181)

Scope: native mirror only (scratch r181/ext, notes in design/r181/native-notes.txt). No theory
was built for this part. Certified universe table: rec181b (= PT181 in tests-long/TypingTopDefs.v).
Exact certified mirror (`CERT180 CERTX CMR=4`): gate fails {7,12,15,33}, cert fails {21},
cert keyfails {8,15,16,17,19,23,28,29,33,37,59,60,61}.

## 1. Per key: first failing sub-check, shape, class, size

**Superseded in run 186.** The old rows of this table (removed; see git history before run 186) described the old 80-key mirror (OCaml C2B/BTU generator
passes), which is out of scope by the user decision of 2026-12-04. The target is now the pure theory gate:
`gate fails={7,12,25} | cert fails={9,21} nkeys=21 keyfails={16,19}`. See **design/R186-inventory.md**
for exact conjuncts and witnesses.

| pure-gate item | cause | see |
|---|---|---|
| keys 16 (All2i/4), 19 (prod/2) | capture permutation of key 19 (pm [5,4,3,2,1,0,6,7,8,9]); key 16 links to it | R186 §P |
| cert 9, gate 25 | convSpec0 let-in ctor args (`mvp_icontainer` false), type_Conv field 8 | R186 §L |
| gates 7, 12 | origs: convSpec0 (L); kb/capb: β-argument domain `context` vs `list context_decl` (δ), then open constant-head argument membership | R186 §L, §C |
| ~~cert 21~~ | retired: it is only the AND of the per-key checks (keys 16, 19); the old cap-levels row was mirror-only | R186 §P |

Old-mirror note (historical): Under the full native upper bound (all §2 pieces, unsound K L C T V letters, FDL) the remaining
keyfails are {15,19,33,61}. With `ACC=bky:mvfit` on top, every key and cert 21 pass natively
(gate unchanged). So the moved-argument key route is the last gate for 15/19/33/61 and cert 21.
That run accepts unverified arguments, so it is only an upper bound.

## 2. Keys 16/28/29 (Part 1 measurements)

* The exact certified mirror plus every NEW-A upper bound (`CMUB=KLCUTV`, with TEQC, guarded
  ι+HER, ctor/app/var arms) leaves 16/28/29 failing. **NEW-A alone closes nothing.**
* The minimal closing set needs all of these together:
  1. NEW-A arms: K (bare CASE/FIX/PROJ, mostly record projections = single-branch case on a
     variable; also multi-branch t_/option cases and closed FIX from δ-unfolded library code),
     L (λ with CASE body), C (constructor with CASE fields). 900-1800.
  2. Guarded ι + hereditary developer (`CMACC STRICT`, model-level equality). 450-800.
  3. Variable-type transfer (V) with δ of `context`, `mfixpoint`, `t`, deep up-strip, and an
     instance change of `list`/`def`. 200-400 (δ/up), plus item 4.
  4. Instance change for inductives whose constructor types mention the instance (`list`:
     `closedu_ctorb` false, so `born_icmpw` does not apply). This needs a cumulativity lemma
     for inductive denotations. It is NEW-C generalised and touches no model-core definition,
     but it is a semantic lemma, not a checker arm. 300-700. **Risk:** if it needs facts about
     indexed_rec beyond the current interface, it becomes a stop condition.
  5. Target in a sort under `up` (T/U), via born_ar plus sort cumulativity. 50-150.
  6. FDL (fixed field by certified teq), already counted in §1.
* The 2 extra universe pairs (118 <= ET.513, 118 <= PCS.1491) are certified (PT181). They remove
  the born_ar sort refusals but close no key by themselves.

## 3. Total for all of `typing`

| class | Rocq lines |
|---|---|
| generator: run 167 passes, tf key All/2, moved-arg keys (mvfit), cap levels | 450-1100 |
| delta/up-stripping remaining (fixed fields, variable transfer, deep strip) | 250-550 |
| β/zeta under binders and up/upA | 300-600 |
| ι + hereditary development (guarded) | 450-800 |
| semantic membership remaining (ctor, var-app, var transfer, target in sort) | 600-1200 |
| capture permutation | 150-300 |
| C1/C2a/C2b | 1250-2650 |
| let-in containers | 1050-2250 |
| group layers (gates 7/12/15/33) | 1400-2500 |
| NEW-A (incl. constant-head args app_context/eq_universe) | 1000-2000 |
| NEW-B propositional β-redexes | 150-300 |
| NEW-C generalised (instance-dependent ctors) | 300-700 |
| universe certification (extra pairs as found) | ~50 |

**Total ≈ 7400-15000 lines (central ≈ 11000).** All classes are approved. The one risk is the
generalised NEW-C cumulativity lemma (§2 item 4).
