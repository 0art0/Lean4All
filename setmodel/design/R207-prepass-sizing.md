# R207: sizing a normalisation pre-pass (plus "unpack") ahead of the mutual encoding

Run 207, 2026-12-08. Base c10fc9a0d (= 6a541e2fb setmodel tree, PR 19 merged). **Scratch-only: no `.v` file changed or added.**
Tags: [M] measured on the native driver (raw outputs in `r207/`), [I] inferred from code or measurements, [G] guess.

## 0. Verdict

**Pre-pass + unpack does not close `typing`** [M]. The best combined simulation (P4) still fails
`gate {7,12,15,16,25}` and `cert {21,23}`. Gate 25 goes from 47 failing fields to 11.

- [M] One clean win, P1: ζ of let-in constructor arguments plus β of the substituted let-bound λ heads, computed once on the environment. P1 closes gate 15 with nothing new failing, and gate and cert both get faster.
- [M] Unpack removes every prod key (8 → 0), cuts sigT keys from 6 to 2, and removes the R203 key cycle: gate 33 passes in P3/P4.
- [M] Unpack leaves 9 nested-convSpec0-in-container fields (class C). [I] These are intrinsic: they need second-generation copy keys and a joint fixed point. No convertible or isomorphic rewrite of the declaration removes them (§4).
- [M] δ-unfolding plus unpack causes new key-consistency failures in the unchanged checker (gate 15, cert 21/23, gate 16).
- [M] Gates 7/12 (cause C) are untouched by every variant. Unfolding the `context` alias up front does not fix them and breaks gate 18 and the cert keys.

## 1. What was simulated (T1/T2)

**Driver.** The run-205 native driver (PR19 ext; same `main.ml`/`TyList.v` as r205) gets three hooks in the extracted `TyExt.ml`. They are reproduced by `r207/apply-tyext-hooks.py.txt`:
- `r207_env` overrides `ty_basez`;
- `r207_md` overrides the typing block;
- `r207_mthook` rewrites the copy block, for gate conjunct 25 (`tau_block_okb`) only.

**Normaliser.** The OCaml normaliser is `r207/Pre.ml.txt`. It runs once, before gate and cert, on every InductiveDecl of the env and on the typing block. With all hooks inert, the binary reproduces the HEAD line exactly [M] (`t0`).

**Pre-pass steps** (per constructor argument, right to left):
1. **ζ** of let-in arguments: substitute the value into later arguments and indices. With `R207BETAALL`, the result is then β-normalised everywhere (structurally, *unchecked*). [I] The production version must use R200's oracle-checked β.
2. **norm:** β, upA-β (`mvp_nupab`), δ of a wrapper list, ζ of term let-ins, and ι (`mvp_niota`/`mvp_niirr`). It descends only into subterms that mention a function-typed parameter or the block's own name.
   - Fallback "ι modulo δ" is an *unchecked* branch selection: 4 uses, all due to the `t` vs `t_.0[t.0]` (Universe.t) alias [M].
3. **Wrapper list** (final, W3): `lift_typing0, lift_typing, lift_typing1, lift_sorting, is_relevant, is_irrelevant, option_default, j_term, j_typ, j_univ, conv_mfixpoint, conv_mfixpoint_up, conv_branches, conv_branch, conv_predicate, on_obligation, on_def_type, on_def_body`.
   - `context` is *not* in it; it was tested separately in T3.
   - Counts in P3/P4 [M]: δ lift_typing0/lift_sorting/option_default/j_term 40 each; is_relevant 4, is_irrelevant 2; on_def_type/on_def_body 4 each; on_obligation 3; conv_mfixpoint(_up) 2 each; conv_branch(es)/conv_predicate 1 each.
4. **Sort fixups** (`r207_fixs`, needed because annotations go stale): for a changed field that fails `mvp_np_declb2`, re-infer its sort and reset `decl_sort`/relevance (57 fields).
   - For a λ under a distributed container, wrap the body in `tUp` to the original codomain sort (11).
   - [I] A certified pass must produce these annotations itself, via the typed conversion check.
5. **Unpack** (T2). The shapes unpacked, recursively:
   - non-dependent `prod A B` (23);
   - the same under `up` (14);
   - dependent `sigT A (λx. B)` with the target in either component (20);
   - all of the above under Π (`Πy. A×B` ↦ `Πy.A`, `Πy.B`).
   - *Optional extras:*
     - `R207STRIPREC`: strip `up` on a direct own-block premise (6).
     - `R207STRIPP`: strip `up` on a premise headed by a predicate parameter (18).
     - `R207DIST`: distribute a container over a λ-body product, e.g. `All (λx. A×B)` ↦ `All (λx.A)`, `All (λx.B)`, for All/All2/All2i/All3/… (21). This is an isomorphism, not a premise split.
   - [M] `unpack_var_used = 0`: no later argument or index ever mentions an unpacked premise, so no pairing term is needed in the simulated declarations.
6. **mtu** (copy-level unpack): the same pass is applied to the gate's copy block before `tau_block_okb` (gate 25 only). [I] This is not a pre-pass. The prod/sigT shapes in container copies exist only after the gate instantiates the container's predicate parameter. Containers are declared with an abstract `P` (`All_local_env … P Γ (judgment…)`), so they cannot be unpacked up front without specialising them, which would be the mutual encoding itself.

## 2. Lines [M]

Load ≈ 7.0 throughout, `OCAMLRUNPARAM=o=120`. Raw files: `top-*.txt`, `g25-*.txt`, `keys-*.txt`.

| variant | gate fails | gate s | cert fails | nkeys (prod/sigT) | keyfails | G25 fields |
|---|---|---|---|---|---|---|
| HEAD `g top` | {7,12,15,25} | 25.0–25.2 | {} | 41 (8/6) | {} | 47 |
| P1 ζ+β | **{7,12,25}** | 22.3 | **{}** | 41 | {} | 47 |
| P2 P1+δ W3+ι, no unpack | {1,7,12,15,16,25,33} | 22.5 | {21,23} | 56 (15/10) | {15,20,22,26,27,28} | 23 |
| P3 P2+unpack+STRIPREC/STRIPP+DIST | {7,12,15,16,25} | 7.7 | {21,23} | 41 (0/2) | {9,12,18,19,34,35} | 19 |
| P4 P3+mtu | {7,12,15,16,25} | 7.6 | {21,23} | 41 (0/2) | {9,12,18,19,34,35} | 11 |

**Timing.** Three interleaved rounds (`timing.txt`) [M]:

| run | gate s | cert s | pre-pass s |
|---|---|---|---|
| HEAD | 25.2 / 25.0 / 25.2 | 16.0 / 16.1 / 16.1 | – |
| P1 | 22.3 ×3 | 14.2 ×3 | 0.59–0.60 |
| P4 | 7.6–7.7 | 6.6 | 0.90 |

- P1 is ≈ −11% on both gate and cert. Most of its pre-pass time is the sort-fixup inference, which P1 does not need [I].
- P4's large drop is not comparable: failing conjuncts and fewer generator shapes [I].

**Other variants** (for the record; `top-A…I`):
- W only + unpack: gate {7,12,15,25}, cert {9,21,23}, nkeys 31.
- +STRIPP/STRIPREC: cert {21,23}.

**Caveat on a measurement error.** Some loop tests in this run passed several variables as one word under zsh, so they were invalid. They were re-run as single invocations; only the re-runs are reported.

## 3. What remains after P4, by cause (T4)

| failure | cause | rewrite fixes it? |
|---|---|---|
| gate 25, 9 fields: conv_ctx_inst q10 (2 copies), All3 q9, All2_cons q6/q7 (4), conv_prims_array q6/q7 | **class C**: bare nested `convSpec0[…λ… target…]` inside a container *copy* (second generation) [M, g25x RESID] | **no** [I]: needs convSpec0-in-container copy keys, plus the convSpec0 ↔ conv_ctx_inst joint fixed point / SCC rank (R167/R203, not approved) |
| gate 25, 2 fields: case_side_info q12, All2i_cons q12 | a nested `All_local_env[λΓ. upA(λj. up(prod[CASE(j_term j)…; sigT…]))]` occurrence. The All_local_env copy itself passes after mtu, but the nested occurrence's predicate (prod + match on the bound judgment, R191 C2) no longer matches the unpacked copy [M] | partly [I]: it needs the same normalisation applied to *key arguments* (in-checker key consistency), not to declarations |
| gate 15 + cert 21 (keys 9/12 = convSpec0) | appears as soon as the lift_typing wrappers are δ-unfolded in convSpec0 (W-only+unpack already) [M]. Key typing fails at convSpec0 ctors 8–11, the four unpacked lift_typing constructors: in `kf`, the copy field `P Σ Γ (j_typ …) …` is compared with `target[#24 #23 #21 #22 …]` (Σ/Γ order differs) [M, `kf-P.txt`] | not isolated [I]: either a de Bruijn defect of the hack around up-stripped sigT splits, or the key instance assuming the original arity. [G] fixable either way, 100–400 lines if in-checker |
| cert 23 `born_kargsb_ar_s` | appears with any wrapper δ, even without unpack (P2) [M] | not diagnosed [I]: key-argument arity/shape table derived from the original containers |
| gate 16 `born_tyck_allb` | appears only with the W3 extras (conv_mfixpoint, on_obligation, …) [M] | [I] stale annotations in the δ-unfolded convSpec0 fix/case fields; a certified pass that produces correct annotations should remove it |
| keyfails 18/19/34/35 | only with DIST (All/All2i keys) [M] | [I] same key-consistency issue as the 2 C2 fields |
| gates 7/12 | cause C, unchanged in every variant [M] | **no** (T3, below) |

**T3 (gates 7/12).** Unfolding the alias `context` everywhere up front (1659 sites) gives gate {7,12,18,25}, cert {21}, nkeys 37, keyfails {8,11,12,14,17,30} [M] (`top-T3a.txt`). Also unfolding `app_context`/`case_branch_type`/`case_predicate_context` gives gate {1,7,10,12,15,16,17,18,23,25} [M] (`top-T3b.txt`).

So up-front normalisation does not remove cause C. It only moves the alias problem into the keys and `orig_lead` [M]. The driver has no gate-7 diagnostic mode, so the exact failing entry was not re-printed. Per R187 [I], the remaining blocker is the open constant-headed argument in the xok oracle (membership of an open `case_branch_type …`-headed term). That needs the NEW-A membership arm (not approved), not a rewrite.

**Full set of hacks: `typing` is not accepted** [M]. The best line is P4: `gate {7,12,15,16,25} 7.6 s | cert {21,23} 6.6 s`.

## 4. Soundness design (T5)

**(a) Block lemma and composition.**
- *Conversion part.* `ModelNestedNormBlock.v` (`mvp_norm_nb_block`, `nb_env_model_cons_tele`, 767 lines) already says "model of the normalised block ⇒ model of the original" (same kn, same carrier, `teqv` field types). `container_model_zeta` (`ModelNestedZetaBlock.v`) is the ζ instance.
- *The restriction.* Changed fields must be `nb_nonrec`. The fields the pre-pass changes are exactly the recursive ones (lift_typing wraps `typing`).
- *What extending it needs* [I]: `teqv` of the field types *as functions of the block variable X* (open interpretation with a set-valued X). That is R206's H2/H3 (typed reduction under the block variable). [G] 1–2.5k lines; this is the main risk.
- *Composition.* Declaration by declaration is enough [I]:
  - Σ' differs from Σ only in constructor field types. For conversion-only changes it keeps the same names, arities and indices.
  - Interpretations of later declarations read an inductive only through its carrier, constructor values and arities. These coincide, so `genv(Σ')` restricted to each name is a model of the Σ declaration.
  - The gate types later blocks against Σ' (it already does under ZCN). The public theorems keep `wf Σ` and the gate on Σ. The gate computes Σ' internally, and the transfer lemma is stated for "Σ' = prenorm Σ and the per-field certificates check".
  - `wf Σ'` is not needed if the transfer is semantic. It is needed if one wants to reuse typing-based arms on Σ' [I].

**(b) Certified conversion check.** Reuse:
- `mvp_zeta_on_inductive(_g)` (ζ);
- `mvp_nred` replay plus `mvp_norm_conv` (`NestedMvpNormPass(On).v`) for δ/ι/β certificates;
- R200's oracle-checked β (`mvp_cv_rup` + `bdom`, needs 625≤970, already in PT181) for the β after ζ;
- `mvp_bzcmpw`/`mvp_dteq` for the final comparison.

The oracle soundness premise enters only in the β step (universe facts), once per environment. [I] δ of wrapper constants and ι are untyped-safe for `convSpec0` but not for `teqv` at the model level without typing (see (a)). The sort/relevance annotations must be recomputed by the checker: the stale-annotation issue measured in §1 step 4.

**(c) Unpack.**
- *Not a conversion.* It changes constructor arity, so it cannot be expressed through `nb_block`.
- *Model statement* [I]: same carrier. The operator of the unpacked block is naturally isomorphic to the original one: F(X) = Σa. B(X)×C(X) ≅ Σa. Σb:B(X). C(X). So the least fixed points coincide up to that iso.
- *Values of the original constructors* are the unpacked ones composed with uncurrying.
- *`rm_*` fields, eliminators and tCase soundness:* the original branch receives the pair, the unpacked one the components. This needs a re-association lemma on the constructor telescope plus the tCase branch-interpretation step.
- *Cost* [G] 1–2k lines.
- *Alternatives:*
  - It could be avoided by keeping the original declaration and teaching the copy generator to read pair components, which is today's prod/sigT keys.
  - DIST (container over product) is a second, different iso: All (A×B) ≅ All A × All B, per container. [G] 300–600 more.

**(d) Arms that could later go** (not in scope):
- the in-checker ζ image (`mvp_born_pre_env_upa`'s zeta) once P1 lands;
- run 202's sigT generator `born_ft2s`/`mvp_ft2_s` and the C2b arm (run 204), once unpack lands;
- the prod-key proposals of R203 would be unnecessary.

**Sizing to close `typing` via this route** [G]:

| piece | lines | runs |
|---|---|---|
| P1: env-level ζ + oracle-checked β, computed once, plus transfer (reuses ZetaBlock / R200) | 500–1000 | 1–2 |
| recursive-field `teqv` for δ/ι (H2/H3-like) | 1000–2500 | 4–8 |
| unpack iso (+DIST) | 1300–2600 | 4–8 |
| copy-level unpack + key-consistency (gate 15/16, cert 21/23, C2 fields) | 400–1200 | 2–4 |
| class C: copy keys + joint fixed point / SCC rank | 900–1800 (R203) | 3–6 |
| cause C (gates 7/12): NEW-A oracle membership (R187) | 200–500 | 1–2 |
| **total** | **≈ 4.3–9.6k, central ≈ 6.5k** | **15–30** |

**Comparison.**
- R206 semantic route: 5–12k, central 8k. It removes copies, keys, ζ image and the joint fixed point by construction.
- Syntactic route: central 8k plus perf re-approvals.
- The pre-pass route is not clearly cheaper and still needs the joint fixed point (class C) and the NEW-A arm [I]. Its decisive advantage is perf: P1 is faster than HEAD, while prod keys (R203) were +40% gate.

## 5. Recommended plan (T6)

**First increment I-P1 (one run).** Add `NestedMvpPreEnv.v` (new file) with:
- `mvp_prenorm_env`: per InductiveDecl, ζ of let-in arguments via `mvp_zeta_block`, then oracle-checked β of the substituted heads (R200 check);
- the typing block treated the same way;
- a transfer lemma from `container_model_zeta` + `nb_env_model_cons_tele`.

Wire it so that gate and cert run on `prenorm` once, in `ty_gate`/`ty_cert` (not per lookup, unlike ZCN).

**Acceptance on the native line `g top`:** `gate {7,12,25} | cert {} nkeys=41 keyfails={}`, gate ≤ 25.3 s, cert ≤ 16.2 s. The simulation measured 22.3 s / 14.2 s + 0.6 s pre [M]. Long tests unchanged. [G] 500–1000 lines.

**Then:** decide between this route and R206 I1 *before* starting unpack. Recommendation [I]: do I-P1 (it closes gate 15 more cheaply than R200's in-checker arm and is a speedup), but do not start unpack. Unpack does not remove class C or cause C, and introduces a second iso with tCase obligations.

**Items needing user approval:**
1. Reviving the normalised-environment mechanism (previously not approved; this time one pass, measured faster).
2. Replacing R200's in-checker β arm by the env-level oracle-checked β.
3. The unpack isomorphism (new; arity-changing model lemma, `rm_*`/tCase re-association).
4. DIST (container-over-product iso).
5. Copy-level unpack inside the gate (changes copy generation, not a pre-pass).
6. Class C still needs the SCC rank / joint fixed point (not approved).
7. Cause C still needs NEW-A (not approved).

## 6. Archives (`setmodel/design/r207/`)

- **Code:** `Pre.ml.txt` (normaliser), `main.ml.txt` (driver modes `pre`, `unpack`, `mtu`, `np1`, `dumpenv`, `dumpmt`), `apply-tyext-hooks.py.txt` (full script that applies the TyExt hooks), `runv.sh.txt`, `timing.sh.txt`.
- **Outputs:** `timing.txt`; `top-*.txt`/`g25-*.txt` for HEAD, P1–P4 and T3a/b; `keys-*.txt`; `g25x-P4.txt`; `kf-P.txt`.
