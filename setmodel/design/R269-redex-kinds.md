# Run 269: redex kinds (β, ζ), block-level redex steps, ι and multi-step δ

Base 9febed662. Tags: [m] measured, [i] inferred, [g] guess.

## What landed (T1, commit 795c9fe87)

- New file `theories/Mutual/ModelContRedex.v` (functor `ModelContRedex`, Includes
  `ModelContKind`). `Instance/ModelNestedShape` now includes it.
  - The run-268 Q2b material, copied verbatim from design/r268/Q2b.v.txt:
    `q_app_lam_eq`, `lamsI_apps`, `β_ok`, `ζ_ok`, `iota_eq` and `zeta_eq`:
    `Lemma β_ok : fkind_ok gb kn mdecl upc H nw βb βF βA βB βg.` and
    `Lemma ζ_ok : fkind_ok gb kn mdecl upc H nw ζb ζF ζA ζB ζg.`, both generic in the inner kind `hi`.
  - Packed kinds: `Record kpack gb kn mdecl upc H nw kb` (kpF kpA kpB kpg, `kp_ok : fkind_ok …`),
    plus `kp_or`, `kp_β`, `kp_ζ` and `kp_red ib k : kpack … (okb ib (okb (βb ib) (ζb ib)))`.
  - The registration chain `regfs` .. `cs_env` moved here from ModelContKind. The kind is now
    `regk0 := okb bkb (okb (βb bkb) (ζb bkb))`, `regk1 := okb regk0 (lkb regk0)`, and
    `regkb (Some φ) := let b := lkb regk1 in okb b (okb (βb b) (ζb b))`.
    It is proved by `rk_pack` (replaces `rk_ok`/`rkF`/`rkA`/`rkB`/`rkg`).
- `ModelConstSmall`: `dbody`/`dguard` accept any λ domain. The check is `ab (subst σ 0 D) a` and
  the guard is `interp a ∈ interp (subst σ 0 D)`. `dbody_step`, `dbody_eq`, `dbody_guard` and
  `dguard_transp` follow.
- `ModelNestedAuto` (Block):
  - `bspine`; `redb` does one head β (via `dbody dargb`) or one ζ; `stepb := δ, else redb (strip_up t)`.
  - `field_okb` and `dred` use `stepb`. `step_in`/`red_in` give the element transfer, as `delta_in` does.
  - `dargb` also accepts a free argument at a free domain.
  - `contub t := contb (strip_up t)` is cont2b's inner check: strip_up for the outer `Up` of
    conv_mfixpoint_up's inner body. `contPb` itself is unchanged; only its inner predicate strips.
- Counts unchanged [m]: typing 221/229, convSpec0 655/661, term 63/63; 28 registrations.
  `env_chk φ tyenv` = (true,false,28) in 59.3 s [m] (r267: 61.7 s). Perf within 3% [m] (design/r269/perf-T1.txt).

## T2 (ι kind): not landed

`iota_eq` needs `g.(g_ctor) ind k u v args ≡ ⟨tag k; e⟩` for a foreign
inductive (`option`, `judgment_`). In the Block context, `g0` is only `genv_ok`.
The model equations `gm_ctor`/`gm_branch` (`g_ctor ≡ ctor_sem`) belong to the genv
model record and are not hypotheses of Section Block or of `fkind_ok` [m, read].
A wrapper "same pattern as ζ_ok" therefore has no proof of its side condition [i].
Two routes [i]:
- (a) Add a Block hypothesis `hct` (ctor/branch equations for `bf`-known inductives), discharged in `nested_shape_gen` from the genv model. This changes `block_ctor_mono`/`block_small`'s context, which are internal statements.
- (b) Use a case kind that needs no constructor value. Scrutinee and params are free, the head is not `kn`, and every branch is accepted. `case_sel` is `⋃ select`, with X-independent `ctor_guard`s, so AccR is a union of guarded restrictions.

## T3 (multi-step δ, Π-domain arguments): not landed

Probe P1 (design/r269/P1.v.txt, P1.out.txt) [m]:
- The 4 lift_typing0 fields have head `((λΣ.λΓ. lift_typing0 @ P) @ #6 @ #5) @ J`.
  `bspine` finds 3 args against 2 λs; `dbody` returns None (the leftover argument J). No δ step happens.
  Leftover args need the original `tApp` annotations (`tApp na sA sB A B u v`), because the semantic
  `app` of the leftover args is guarded by its own domains. Option [i]: `bspine` keeps the annotated
  nodes, and `redb` rebuilds `tApp` around `subst σ 0 b`.
- The 6 convSpec0 fields (conv_predicate, conv_branches, conv_mfixpoint ×2, conv_mfixpoint_up ×2):
  `dspine` and `cdf` succeed and the body is block-free. Every argument but the first is accepted. The
  first argument `λΓ t u T. Up(convSpec0[…])` at domain `Π context. Π term. Π term. Π term. S` fails `dargb`.
- T3a, a sound prototype of Π-domain arguments (`dpib`, `dpib_sound`, `lam_in_piV`;
  design/r269/T3a-dpib.patch.txt), compiles and passes the full verification list
  (design/r269/verify-T3.txt). It does not change the counts [m] (measQ-T3.txt), because the level
  check fails (P2.out.txt):
  - at each Π: `lvl_leqcb φ s0 (sort_of_product s1 s2)` is false, and so are `s0 ≤ s1` and `s0 ≤ s2`;
  - at the leaf: `lvl_leqcb φ s0 S` is false.
  So the convSpec0 level `s0` is not provably ≤ the universe of P in the constant's instance under
  `clos_cs phi s0` [m]. Since it gains no field, it also costs +4.1% on ModelNestedAuto
  (perf-T3.txt, > 3%) and was NOT committed.
  What it still needs [i]: the instance constraints of the use site (the constant's universe
  context instantiated at `u`) added to φ, or the arg's sort read from its own typing (`Up` levels).
- Multi-step δ: the bound is structural on the environment suffix [i]. A constant at position i of
  `rest` can unfold only to constants of `skipn (S i) rest`, so a recursion on the suffix needs no fuel.
  Not written, because the first step (above) already fails on every target.

## Remaining fields [m: shape from P0/P1; needs: i]

| # | block | field residual shape | still needs |
|---|-------|----------------------|-------------|
| 1-4 | typing | `((λΣ.λΓ.lift_typing0 @ λ…Up(typing…)) @ #k @ #k') @ Cjudgment_0[…]` | leftover-arg β; δ lift_typing0 (Π-domain arg + level, as T3a); β through UpA; δ lift_sorting; δ option_default/j_typ/j_term + ι (T2) on Cjudgment_0/Coption; then Q1 (prod/sigT, both positions self) |
| 5 | typing | `case_side_conditions[…, λ…Up(typing…), …]` (cont-bad level) | Q1 (flagged) |
| 6 | typing | `All[Up fix_obligation, λ.Up(on_obligation @ λ…Up(typing…) @ #10 @ #0), …]` (cont-bad:All level) | δ+β inside a container inner body (on_obligation, Π-domain arg as T3a), then prod of two self positions: Q1 |
| 7 | typing | `case_branch_typing[…]` unregistered | registration; ζ (landed as a kind); Q1 |
| 8 | typing | `convSpec0[…]` unregistered | Q3 (out of scope) |
| 9-10 | convSpec0 | `conv_mfixpoint @ (λΓ t u T.Up(convSpec0…)) @ eq_sort… @ #14 @ #13 @ #12` | Π-domain arg + level (T3a + instance constraints); then `All2[def,def,λλ.Up(prod[Up X, prod[Up X, Box…]])]`: β + Q1 |
| 11-12 | convSpec0 | `conv_mfixpoint_up @ … leq_sort …` | as 9-10; the outer Up is handled by `contub` (landed) |
| 13 | convSpec0 | `conv_predicate @ (λ….Up(convSpec0…)) @ …` (7 args) | Π-domain arg + level; then Q1 |
| 14 | convSpec0 | `conv_branches @ (λ….Up(convSpec0…)) @ #29 @ #27 @ #21 @ #20 @ #19` | Π-domain arg + level; nested δ conv_branch + β inside All3's inner body |
