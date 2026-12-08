# R209: "keep the let entries, normalise only their uses" (scratch check)

Run 209, 2026-12-08, base 87887acf6. Scratch only: no `.v` file changed. Tags: [M] measured natively, [I] inferred from reading code, [G] guess.
Native driver: the r207 extraction copied to the r209 scratch dir, with `Pre.ml` patched (diff in `r209/pre-r209.diff.txt`; driver script `r209/runs2.sh.txt`). Runs use `OCAMLRUNPARAM=o=120` and `ulimit -s unlimited`, on 32 cores at load 3.5-5.
Logs: `r209/sim1.txt` (first attempt, with a buggy hack: see §1), `r209/sim2.txt` (fixed hack, 2 interleaved reps), `r209/sim3.txt` (same-binary control), `r209/zcmp.txt` (image comparison).

## Summary
- [M] The uses-normalised declaration (all 11 let entries of `convSpec0` kept, with only the single head use of `get_proj` in ctor 21 index 1 inlined and β-contracted) closes gate 15 when it replaces env `convSpec0`. The printed line is `gate {7,12,25} 28.9 s | cert {} nkeys=41 keyfails={} 17.7 s` (§1).
- [M] Its guarded zeta image `mvp_zeta_gd` is **structurally equal** (OCaml `=` on the extracted `mutual_inductive_body`) to the P1 (ζ+β) declaration of run 207/208. So the let-keep route sends the gate exactly what P1 sends it. The gate never sees the let entries: every container read goes through `mvp_zeta_gd`.
- [I] It does not remove the obstacle that stopped run 208. `cstr_args` is now unchanged (so `wf_branch` is no longer an issue), but `cstr_indices` of ctor 21 changes. That changes the type `cstr_node_type` that `type_Construct` gives to every later `tConstruct convSpec0 21`, the branch type `case_branch_type` of branch 21 in every later match on `convSpec0`, and `on_constructor`/`cstr_type` of `convSpec0` itself.
- [I] The fork has no lemma replacing a declaration by a convertible one, and no SR. Either route then comes down to (i) a typing transport over the whole later environment (env conversion), or (ii) doing the β at the container lookup (the R200/R201 route). Route (ii) is blocked by run 201's threading finding: the universe fact 625 ≤ 970 lives in `Σ.universes`, and `mvp_container` only receives `D`.
- [M] Perf: with the lets kept, the gate takes 28.9-29.4 s against 25.4-26.2 s for HEAD (+12-14%) and 22.5 s for P1; cert takes 17.7-18.1 s against 16.2-16.6 s. [I] The cause is that `mvp_zeta_gd` rebuilds the image at every lookup of a declaration with lets. A let-keeping pre-pass would therefore break the >10% rule unless the image were memoised.
- Verdict: the idea is sound as a description of the target container, but it is **not cheaper than the alias route (2.5-4k)**. It is the same as P1 seen through the zeta image, and it is no easier to prove.

## Q1: what the gate refuses, and the native simulation

### Code [I]
- The raw recogniser `mvp_icontainer` (NestedMvpIContainer.v:19) requires `forallb is_assumption` on params and on every ctor's `cstr_args`, so it refuses let ENTRIES. It is still used on the raw lookup by the recognisers `mvp_iocc`/`mvp_iocc_ix` (NestedMvpCompile.v:1425-1429 comment).
- Every container read by the gate, born pipeline and copies goes through the guarded zeta image:
  - `mvp_container` (NestedMvpCompile.v:1430: `lookup_global` then `NestedMvpZeta.mvp_zeta_gd`);
  - NestedMvpIContainerIx (2 sites);
  - NestedMvpBorn (`mvp_zeta_gd ind.inductive_mind c`);
  - NestedMvpCtorTyping.v:840.
- `mvp_zeta_gd` (NestedMvpZeta.v:339) is `if mvp_has_letb c then (match mvp_zeta_block kn c with Some c' => if zt_block_recarg_okb kn c then c' else c | None => c) else c`. `mvp_zeta_block` smashes `cstr_args` and zetas the indices with `mvp_zeta_term`; `cstr_arity` is kept.
- So for the gate, let ENTRIES are invisible as long as the guarded image fires. What the gate refuses is what the USES produce in the image: the β-redex `(λx. rev … make_projections …) #18` in ctor 21 index 1 (R200).

### Hack [M]
New mode `R209LETKEEP` in the scratch `Pre.ml`:
- Every let entry is kept in place: same position, same name, same body.
- For each later declaration (type and body) and for the indices, `inl_head` replaces only head-of-application uses `tRel (v+d)` by `lift (v+d+1) 0 b` and contracts the created β-redex. Other uses stay.
- `R209NONORM` additionally skips the pre-pass `norm` on non-let arguments, giving "uses only".
- `cstr_arity` is kept (`= context_assumptions`).

Two bugs of the first attempt explain why `sim1.txt` shows gate 15 still failing (that log is not evidence against the idea):
1. A ctor counted as changed only if its args changed, so an index-only change was dropped.
2. The arity was set to `#|args|` (29 instead of 24).

Effect on `convSpec0`:
- 11 let entries kept (ctors 12, 20, 21).
- Exactly 1 head use is inlined and contracted: `get_proj` at ctor 21 index 1 (`LKINL v=13 d=0`).
- The other lets (predctx, ptm, cbty, ci_br, predctx', ptm') have no head-of-application uses.
- With NONORM exactly one ctor changes: ctor 21, `cstr_indices[1]` and the recomputed `cstr_type`.

### Image comparison [M] (`r209/zcmp.txt`)
`mvp_zeta_gd` of the let-keep declaration fires (`has_letb=true zeta_block=Some recarg_ok=true`).
- With norm on, the image is **structurally equal** (OCaml `=`) to the P1 declaration (`R209ZCMP equal=true`).
- With NONORM it equals P1 except for the 10 non-let arguments that P1's `norm` rewrites (ctors 8-11, 17, 18, 29, 36, 37, 42). None of them is needed for gate 15.

The image contains no gate-15 redex.

### Native lines, mode `g top`, `OCAMLRUNPARAM=o=120`, load 4.1-5.1 [M] (`r209/sim2.txt`, `r209/sim3.txt`)
| variant | gate | gate time | cert time |
|---|---|---|---|
| HEAD binary (`ty-head.exe`) | `{7,12,15,25}` | 26.2 / 25.6 / 25.6 / 25.9 s | 16.4-16.6 s |
| same-binary control (`ty2.exe g pre top`, nothing selected) | `{7,12,15,25}` | 25.9 / 25.4 s | 16.5 / 16.2 s |
| P1 (ζ+β, lets removed) | `{7,12,25}` | 22.5 / 22.5 s | 14.1 / 14.1 s |
| LETKEEP (lets kept, norm on) | `{7,12,25}` | 28.8 / 29.4 s | 17.9 / 18.1 s |
| LETKEEP NONORM (lets kept, 1 index changed) | `{7,12,25}` | 28.9 / 29.3 / 28.9 / 28.9 s | 17.7-18.0 s |

All cert lines read `cert {} nkeys=41 keyfails={}`. The target line `gate {7,12,25} | cert {} nkeys=41 keyfails={}` is reached by both let-keep variants. Printed lines:

    rdg gate r=true [1111111011110111111111111011111111] fails={7,12,25} 28.9s
    rdg cert r=true [1111111111111111111111111111111] fails={} nkeys=41 keyfails={} 17.7s

**Perf [M]: the let-keep variant is +12-14% gate time over HEAD and +29% over P1; cert is +8-10% over HEAD.**
- [I] The likely cause: a declaration with let entries makes `mvp_zeta_gd` rebuild the smash/zeta image at every container lookup, because nothing is memoised. P1's declaration has no lets, so the image is the identity.
- HEAD pays this too (P1 is 3 s faster than HEAD). Passing gate 15 then adds more lookups on top.
- As a pre-pass that keeps lets, the route would break the perf rule (>10%) unless the image were memoised or the lets also dropped. Dropping the lets gives P1/alias.

## Q2: soundness, i.e. is `wf` kept when constructor types are replaced by convertible ones with the same shape?

### What later typing reads from a constructor of `convSpec0` [I]
Read from `pcuic/theories/PCUICTyping.v:449-500` and `common/theories/EnvironmentTyping.v:2102-2133`.
- `type_Construct` (l.449):
  - `ctx_inst … (cstr_telescope ind mdecl cdecl u)` reads `cstr_args`, lets included. Unchanged under let-keep with NONORM. Changed under norm-on: 10 arguments in ctors 8-11, 17, 18, 29, 36, 37, 42 (§1).
  - The result type `cstr_node_type ind mdecl cdecl u args` reads `cstr_indices`, so ctor 21 index 1 CHANGES. Every later term `tConstruct convSpec0 21 …` then gets a syntactically different type.
- `type_Case` / `case_branch_typing`:
  - `case_branch_type`/`cstr_branch_context` read `cstr_args` (the branch context; unchanged under NONORM) and `cstr_indices` (the branch's expected type; changed for branch 21).
  - `wf_branch` (PCUICCases.v:225) reads only the shape of `cstr_args`, which is kept. This is the only obstacle from run 208 that the let-keep variant removes.
- `type_Proj`/`declared_projection`: `convSpec0` has no projections, so not affected.
- Conversion: `conv_iota`-style rules read the branches and `cstr_args` (lengths, lets), not the indices. Unchanged under NONORM [I, from R208's reading].
- `on_constructor` of `convSpec0` itself:
  - `cstr_args_length` holds, because the arity is kept. The first hack set it to `#|args|`; that was a bug, fixed (§1).
  - `cstr_eq`: `cstr_type` is recomputed.
  - `on_ctype`: needs `cstr_type` typed.
  - `on_cargs`: sorts of the arguments; same for NONORM.
  - `on_cindices`: ctx_inst of the new indices in `params ,,, cstr_args`. This needs typing of the contracted index, i.e. the R200 `mvp_nbeta3` argument plus a zeta-at-use step (Q3).
  - Positivity: subst/β keeps strict positivity, but the proof is new.
  - Variance: `convSpec0` is not cumulative-checked [I, not verified].

### Is there an env-conversion or "replace a declaration by a convertible one" lemma? [I]
No. A grep over `pcuic/`, `safechecker/` and `setmodel/theories` finds only:
- monotone weakening: `weakening_env_convSpec0(_lookup)`, `weakening_env_convSpec`, PCUICWeakeningEnvTyp.v:789-812. The whole file is 1062 lines, plus PCUICWeakeningEnvConv.v at 204;
- name-swap lemmas in `PCUICNestedPositivityTransport.v` (renaming of declared names, not conversion).

R208 also found no subject reduction. A replacement lemma would be an induction over the full typing/conversion mutual judgement. Unlike weakening, it would insert a `type_Conv` at every `type_Construct convSpec0 21` and at every branch 21. Each insertion needs the new type well sorted, which has no SR to fall back on. Estimated [G] at 2-4k lines, i.e. at least as large as the alias route. All later declarations of the MetaRocq environment are concerned, not only the checked block.

### Avoiding `wf` of the modified env: modified decl only for the container lookup [I]
`mvp_kkbx_born_core` (ModelNestedKKBornFoldIx.v:284) takes `wf Σ0` and `wf ((kn,md')::d')`, where `Σ0 = mk_global_env univs d' retro` and `convSpec0 ∈ d'`.
- What `convSpec0`'s own declaration contributes: only container facts. These are the `on_inductive` of its zeta image, via `mvp_zeta_on_inductive` (call sites ModelNestedEnv.v:1891/3638/4261, ModelNestedBornPass.v:54, NestedMvpBornPre(G).v), and its model via `container_model`.
- What the checked block's typing contributes (`onI`, `hbod`, the copy bodies) is typing in `Σ0` and is unaffected.

So a lookup/typing split is conceivable in principle: typing stays on the original `Σ0`, and only `mvp_container` returns the uses-normalised (= β-contracted) image. But this is exactly the run 193-201 route:
- By §1, `mvp_zeta_gd(letkeep c)` = β-image of `mvp_zeta_gd c`. Moving the let-keep normalisation into the lookup is therefore the R200 hook (β after zeta), only stated before the zeta.
- Run 201 showed that the β step needs the monomorphic constraint 625 ≤ 970 from `Σ.universes`. `mvp_container`/`mvp_bcontainer`/`mvp_compile` receive only `D`, and threading an oracle hits 160 files (62 outside an orc Section).
- A gate-only twin is forbidden. Putting the oracle in `mvp_hxf` is not approved.
- The let-keep form does not change this: the β inside `get_proj x` has the same annotation mismatch whether it is done before or after the zeta.

## Q3: is the β on the uses typable without SR, with the let entry kept? [I]
- After the zeta (the gate's view), the redex is a literal `tApp (tLambda …) #18`. R200's `mvp_nbeta3` argument applies unchanged: inversion_tApp/tLambda, bdom retype, `mvp_cv_rup` with the oracle, the sch chain, `conv_beta` and `conv_typing`. The argument `#18` is a tRel of type `term`, so model membership comes from tsat.
- In the let-kept declaration itself, the step is `tApp (tRel get_proj) x` → `b{x}`, under a context that holds `get_proj := b`. Two steps are needed:
  1. a δ-let step on the context variable. The rule exists: `conv_rel` (PCUICCumulativitySpec.v:1491), `tRel i ≡ lift0 (S i) body`. It must then be pushed through `tApp` by congruence, i.e. a `conv_App` with matching annotations;
  2. the β of the lifted body, with typing of `lift0 (v+1) b` from the let entry's own typing via weakening.

  So the let-keep form needs the R200 argument PLUS a let-unfolding conversion step. It is not simpler.
- Either way the universe fact is needed, so the oracle is needed (run 201 item 2). The difference is only where: at env-preprocessing time `Σ.universes` is available, but then Q2's env replacement is needed.

## Q4: verdict

| route | closes gate 15 natively | soundness obstacle | must build | lines | files | approval |
|---|---|---|---|---|---|---|
| L1: let-keep decl **replacing** env `convSpec0` (this brief's option 1) | yes [M] (§1), but gate +12-14% [M] | `wf` of the modified env. `cstr_indices` of ctor 21 changes, so `type_Construct` result types and branch-21 types change in every later declaration; no replacement lemma, no SR | typing/conversion transport for "decl replaced by convertible decl with the same shape" over the whole later env, plus `on_inductive` of the new decl (R200 β argument + `conv_rel` step), plus model transfer | [G] 2.5-5k | new pcuic-level transport file(s), ModelNestedEnv.v, a pre-pass file | env-conversion route = R208 option B: NOT approved |
| L2: let-keep normalisation applied at the **lookup** only (typing on the original env) | yes, same image [M: image equality] | equals the R200 β-after-zeta hook; run 201 threading limit (oracle / `Σ.universes` not available in `mvp_container`; 160 files) | R201 decision (i) or (ii) | [I] 450-900 + threading through ~60 files | NestedMvpZeta/Compile/Born/IContainerIx + ~60 | R201 (i)/(ii): NOT approved |
| L3: let-keep decl as an **alias** (R208 option A with lets kept) | yes [I: same zeta image as the measured alias] | same as option A; keeping lets only spares the zeta part of the `on_inductive` proof, not the alias model/renaming | option A minus `mvp_zeta_on_inductive` reuse plus `conv_rel` | [G] 2.5-4k (not lower: the zeta part is reused in A anyway) | as R208 §3 | option A: NOT approved |

Conclusion: **no cheaper than the alias route (2.5-4k).** The let-keep idea removes only the `wf_branch` symptom. The gate already sees the zeta image (it never refuses on let entries, because all reads go through `mvp_zeta_gd`). And the change that matters (ctor 21 index 1) is a change of `cstr_indices`, which every later `type_Construct`/branch typing reads.

Recommended first increment (if any): none on this route. If the user wants progress on gate 15 with low risk, R201 (iii) remains available: land the unwired `mvp_nbeta3` + `mvp_nbeta3_sound` (110-190 lines [I]). Any of L1-L3 needs a decision first.
