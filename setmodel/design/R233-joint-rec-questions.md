# Run 233: does the existing model already provide the joint fixed point?

Base cf9f9e7fc. **This run is analysis and measurement only.** No theory, test or tool file was changed, and nothing was registered.

Archives in `design/r233/`:
- `R233Parts.v.txt` (69 lines): additions to the R232 prototype.
- `build.sh.txt`: concatenates R232 and R233, then compiles. Takes about 3.2 s at load ~10, and finds no Admitted, admit, Axiom or Parameter.
- Native measurements: `runs.txt`, `d33-X203S.txt`, `kfa-cycle.txt` and `lok-cycle-links.txt`.

Tags: [M] measured or compiled, [I] inferred from the source, [G] guess.

## Measured cycle

The cycle is {key19 convSpec0/5, key26, key25, key24 prod/2}, all at rk=72 under the SCC rank. Its links are:
- 19→26, through field 27 / target 27;
- 26→25;
- 25→24;
- 24→19.

Run settings:
- Driver: the r203 hacked driver `ty-x.exe`, not rebuilt.
- Environment: `OCAMLRUNPARAM=o=120`, K2, heads `sigT,prod`, R=4, `X203S=1 X203H16=1 X203H23=1`.
- Modes: kfa (104.93 s), lok (177.49 s) and d33, run in parallel.
- Machine load was 10.1/11.5/11.1 at the start and 10.3/11.1/11.2 at the end. 63 GB of 125 GB were available.

## Q-A. Does the realization of convSpec0 (container = τ-image of its copy) already give `joint_rec`? **NO.**

1. **[I] The realization theorems give no independent input.** The realization theorems are:
   - `born_copy_realization_r` (ModelNestedBornRealBwd.v);
   - `born_copy_realization_of_cert` (ModelNestedBornCorrR.v:216);
   - `born_fam_realization_k(b)` (ModelNestedBornDen.v:1239/1371).

   They are all **consequences** of `born_copy_bwd_r`, and therefore of cert 21 (`born_keys_okb`) holding for every key of the born step. They are not an independent input.
   - For this cycle, cert 21 fails on all four links [M, kfa-cycle.txt]: key19 copy0 ctor12 q=23, and key24/25/26 ctor0 q=1.
   - The first-level convSpec0 key (key15) fails too: 48 fields, including its links to 19 and 26 [M].
   - No earlier born step realizes convSpec0 at these parameters.
2. **[M] Even granted, the equation is the goal.** In `R233Parts.v.txt` Part 5, `realization_joint_rec` proves `joint_rec C` from `bimg ≡ lfp Φ` and `C ≡ bimg`. However, `C ⊆ bimg` is exactly the conclusion of `joint_copy_bwd`, so the argument is circular.
3. **[M] Copy-side facts do not help.** `perkey_plus_copy_refutes_pair` shows that adding a copy-side fact (`joint_rec` of the copy image, which an lfp image has) to the per-key data still refutes the non-well-founded pair. The R232 no-go therefore survives any fact about the τ/copy side alone. The missing fact concerns the containers (`g_ind` of the original mibs), and the model exposes only per-mib `gm_ind`/`gm_rec` (ModelGlobal.v:763/833, `container_model` in ModelNestedIndexedRealization.v:699) [I].
4. **[I] Key parameters denote τ-images, but only for literal target references.** `born_fam_Kf` interprets key arguments in the τ-target genv, so a literal `target.j` in a key argument already denotes `timg j`. The cycle links, however, go through *unfolded container applications*: key19's field-27 reduct is `prod.0[conv_ctx_inst.0[… convSpec0.0 …], prod.0[Box…, prod.0[All2…, convSpec0.0[…]]]]`, and key24/25/26's reducts are likewise `prod.0`/`convSpec0.0` applications [M, lok-cycle-links.txt]. These denote `g_ind prod/convSpec0`, which are the next keys' containers, not `timg`.

**Implied change:** none from Q-A. R232 item 1 (a per-group joint recursor kept through the born fold) stays necessary.

## Q-B. Can the cycle links be discharged by the τ-image arm, which would make gate 33 stricter than needed? **PARTIAL: (i) yes, (ii) no.**

How each link is classified [M, lok]:

| link | field reduct (rdf) | τ fallback `born_pren(rdf) == tt` | bky resolution | rank |
|---|---|---|---|---|
| 19→26 (q=23, tt=target.27) | `prod.0[…]` unfolded container | **no** | bky0/bkym/bself/bky_k all None. bixn finds ind=prod.0, key `prod[conv_ctx_inst…]` | 72 vs 72 BAD |
| 26→25 (q=1, tt=target.26) | `prod.0[…]` | **no** | bky_k → key25, b=0, itx=tt-idx | 72,72 BAD |
| 25→24 (q=1, tt=target.25) | `prod.0[…]` | **no** | bky_k → key24 | 72,72 BAD |
| 24→19 (q=1, tt=target.20) | `convSpec0.0[…]` | **no** | bky_k → key19 | 72,72 BAD |

Every link would need arm 1 (rank). **None of them is in the τ-image case (arm 2).** Link 19→26 also has a second defect: bky resolution misses it, so it would fail cert 21 even with a group rank. This must be fixed in item 3 or 4 of the landing (a resolver for `prod`-wrapped nested containers, ~50–150 lines [G]).

(i) **The relaxed rank is sound and already present.** In `blink_r` (ModelNestedBornRealBwd.v), arm 2 (`timg`) is rank-free in both `born_copy_fwd_r` and `born_copy_bwd_r`. In `born_lokt` / `born_lokt_sound` (ModelNestedBornDen.v:1083/1088), the fallback demands no rank. Cert 21 is therefore *already* the relaxed check [I, source read].
   - Gate 33 (`mvp_brank_okb`, NestedMvpBornRank.v) is the strict syntactic version. Its only use is the last conjunct of `mvp_kkbx_born_xokb` (ModelNestedKKBornFoldIx.v:330), and `born_cert_xokb` drops that conjunct. **It has no theorem consumer** [M, grep].
   - Relaxing gate 33 to exempt links where `born_lokt`'s fallback fires (or simply dropping the conjunct) is sound with a small local change: ~20–60 lines in NestedMvpBornRank.v / KKBornFoldIx.v [G].

(ii) **The measured cycle does not satisfy the relaxed rank.** The fallback fires on none of the four links. On this table, gate 33 is not over-strict relative to cert 21 on the cycle: every BAD gate-33 link on keys 19/24/25/26 is also a cert-21 failure [M]. For key15's ten BAD links this is [I]: key15 has 48 cert-21 failures, and they were not matched link by link.

**R203 option (b) "(b) reduces to (a) by circularity": confirmed.** To move a cycle link into arm 2, one needs `iblock_original(key k') ≡ timg j`, which is key k's realization and hence the backward conclusion.
- `tau_arm_premises_are_bwd` [M] shows that the two arm-2 premises of a cycle already give the conclusion.
- `tau_arm_link_premise_fails` [M] shows that for the non-well-founded pair the arm-2 premise is false, so it cannot be derived from per-key data.

**Implied change:** optional gate-33 cleanup (~20–60 lines). It does **not** unblock the cycle.

## Not solved by either answer

- Gate 25 (fields), gates 7/12 and gate 15 are untouched by both answers.
- The gate-16/cert-23 hacks remain hacks.

## Revised estimate for R232 item 1 (joint-recursor invariant)

**Unchanged at 800–2000 lines, still the risk item [G].** Neither shortcut applies.
- Q-A gives no free `joint_rec`.
- Q-B gives no rank-free discharge of the cycle.
- Add ~50–150 lines for the 19→26 bky resolution gap (outside item 1).
- The landing total is 1.65–3.65k lines over 4–8 runs.

## Not checked

- The 19→26 bky miss was not root-caused. It is only observed (bixn finds a `prod[conv_ctx_inst…]` key that bky_k does not match).
- Key15's BAD gate-33 links were not matched one by one against its 48 cert-21 failures.
- The driver was not rebuilt on cf9f9e7fc. It is the r203 hacked binary on base 3b7401c81, and its numbers (nkeys 71, failing key set) match r203 `runs.txt`.
- Not formalized: that the copy image is the joint lfp (`bimg ≡ lfp Φ`) for the real τ operator. It appears only as a premise of `realization_joint_rec`.
- IZFU independence of the pair (as in R232) is not formalized.
