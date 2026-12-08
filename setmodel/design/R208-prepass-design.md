# R208: environment pre-pass, T0 design decision (stopped before proofs)

Run 208 was approved to build R207 increment P1: normalise the environment once (ζ of
let-in constructor arguments, plus oracle-checked β of the substituted λ heads), transfer
the model back to the original environment, and run the unchanged gate and cert on the
result. T0 shows that **the approved design, which replaces declarations in the
environment, cannot reuse the soundness of the unchanged gate**. A variant that reaches
the acceptance line in native simulation needs a new mechanism: an alias declaration plus
renaming of the checked block. That mechanism is not on the approved list. Following the
brief's stop rule, no `.v` file was changed.

## 1. Why replacing declarations in the environment fails

* The gate's soundness, `mvp_kkbx_born_core` (`ModelNestedKKBornFoldIx.v` l.284), takes
  `wf (mk_global_env univs d' retro)` and `wf ((kn, md') :: d')` for the declarations
  `d'` it is given. If the gate runs on `prenorm rest`, then `wf (prenorm rest)` is
  required. R207 §4 claimed that only the typing-based arms need wf of the normalised
  environment. That claim is wrong: the born core itself needs it.
* `wf (prenorm rest)` does not hold in general:
  - ζ changes the length of `cstr_args`, so every later `tCase` on that inductive breaks
    `wf_branch` (`PCUICCases.v:225`, a `Forall2` over `cstr_args`).
  - `type_Construct` in later declarations sees a different constructor type.
  - Retyping the later declarations against the changed constructors would need an
    environment-conversion metatheorem, which PCUIC does not have.
  - The fork also has no subject reduction (no `subject_reduction` anywhere in
    `pcuic/theories`). This is why β needs the R200 oracle-checked `mvp_nbeta3`
    rather than SR.
* A "let-preserving" variant only avoids the `wf_branch` problem. It still needs the
  missing environment-conversion theorem.

## 2. Native facts (r207 driver, `g pre top`, `OCAMLRUNPARAM=o=120`, load ~3.1-3.8 on 32 cores)

| variant | gate | cert |
|---|---|---|
| HEAD (`ty-head.exe g top`) | {7,12,15,25} 25.2 s | {} nkeys=41 16.0 s |
| P1 full (env+md) | {7,12,25} 22.2 s | {} 41 14.1 s |
| P1 env only (`R207NOMD`) | {7,12,25} 22.2 s | {} 41 14.1 s |
| P1 md only (no env decl) | {7,12,15,25} 24.8 s | {} 41 15.8 s |
| env only, `R207ONLY=convSpec0` | {7,12,25} 22.1 s | {} 41 14.0 s |
| env only, `R207ONLY=All_local_env_c` | {7,12,15,25} 25.1 s | {} 41 15.9 s |
| **alias** (`R207ONLY=convSpec0 R207NOMD=1 R208ALIAS=1`) | **{7,12,25} 22.4 s** | **{} 41 14.3 s** |
| plain `top`, HEAD | {7,12,15,25} 22.6 s | {} nkeys=37 13.0 s |
| plain `top`, alias | {7,12,25} 20.3 s | {} 37 11.6 s |

What the measurements show:

* Normalising only the checked block (the existing `mvp_nested_h_okb` ζ-arm style) does
  NOT close gate 15.
* Normalising exactly ONE environment declaration, the container `convSpec0`, is
  necessary and sufficient. It takes 11 ζ arguments, 20 β steps and 13 constructors.
* "Alias" means `Σ'' = (convSpec0_r208, ζβ(convSpec0)) :: rest`, with the references to
  `convSpec0` in the typing block renamed to the fresh name. `Σ''` is an extension of
  `rest`, not a replacement.
* The alias variant reaches the acceptance line in both modes.

Archives: `design/r208/sim-*.txt` (the first two blocks of `sim-P1-alias.txt` are the
no-fixs control; in its second block the variable `R208ALIAS` was not passed because of
a shell quoting slip) and `design/r208/main-alias.diff.txt` (driver patch, scratch only).

## 3. Options

**A. Alias route (recommended; needs approval: alias declaration plus renaming of the checked block).**
New arm `if old then true else mvp_pre_okb rest kn md`. Let:

* `c' := ζβ_orc(c0)`, where `c0` is a nested container of `md` whose constructors have
  let-in arguments, and β is checked with `mvp_nbeta3` (R200);
* `kn'` be a fresh name;
* `md' := md[kn0 := kn']`.

The arm runs the frozen gate and cert on `((kn', c') :: rest, kn, md')`.

Soundness pieces:

1. `wf_triv (Σ'')`:
   * `wf_production_transfer mvp_triv_accepts` gives `wf_triv` for `rest`;
   * a freshness check on `kn'`;
   * `on_inductive (pc := mvp_triv_pc)` of `c'` at `rest`, built as follows:
     - ζ from `mvp_zeta_on_inductive` (stage → `rest` weakening, then `kn0` → `kn'`;
       constructor arguments use tRel for the block, so this is name-agnostic apart from
       closedness and projections);
     - β from a new `mvp_nbeta3_sound` (typing of the contracted arguments with the same
       sorts) and the index-independence guard;
     - positivity is trivial under `mvp_triv_pc`.
2. Model of the alias: from `realized_env_model rest g` build
   `realized_env_model Σ'' (g + kn' ↦ g(kn0))`. This is the reverse direction of
   `nb_env_model_cons_tele` / `zb_env_model_cons`, with a fresh name. It needs
   `tele_ceqv` symmetry and β on the model side via `interp_beta_bodyh`.
3. Renaming lemma: `interp g v γ (t[kn0 := kn'])` equals `interp g v γ t` when
   `g(kn') = g(kn0)`. It must be lifted through `ind_sem`, `ctor_sem`, `branch_sem`,
   `tsat`/`tsmall`, `ind_closed` and so on, to turn a model of `(kn, md') :: Σ''` into
   a model of `(kn, md) :: rest`. This includes dropping the unused `kn'` entry and the
   genv mirror `genv_pre_step`.
4. Wiring in `ModelNestedEnv.v`: the arm, `genv_checked_n`, and the per-arm case.
   Public statements stay unchanged and no new hypothesis is added.

Expected files: 2 new (`NestedMvpPreEnv.v`, `ModelNestedPreEnv.v`) plus `ModelNestedEnv.v`.
That is well under 15 signature changes. Rough size: 2.5-4k lines, so several runs. The
run 196-198 in-checker ζ arms stay untouched; they are not on the path because the gate
sees `c'` without let-ins.

**B. Replacement route as approved.** Needs an environment-conversion metatheorem over
all later declarations, or a gate core that does not require wf of its environment.
Very large.

**C. Thread the oracle or a normalised table** into `mvp_container` (R201: about 160
files) or into an hxf field (R197: about 40 modules). Over the threshold.

**D. Semantic gate core.** Rewrite `mvp_kkbx_born_core` and everything above it so that
it no longer needs `wf d'`. Very large.
