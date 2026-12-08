# Run 206: design study of a semantic (monotone-container) justification of nested occurrences

Base 6a541e2fb (PR 19 merged). **Design study only: no `.v` file in the repo was changed or added.**
The scratch experiment is archived under `design/r206/`. Tags:
- **[M]** measured (compiled, or counted with grep/wc);
- **[I]** inferred from reading the source (file:line given where useful);
- **[G]** guess.

Line estimates use the calibration of R181/R191 (built arms came in below their guesses), but this route
has no built precedent, so the guesses here are wider.

## 0. Verdict (short)

- **The route is mathematically sound.** It is the textbook argument: a container's denotation is
  monotone in its strictly positive parameter, and the target is the least fixed point. Most of its
  ingredients exist in the repo: open interpretation with a set-valued block variable, a monotone
  container operator, the lfp/least/fixed-point lemmas for a container, and the positivity derivation in
  the `wf` premise.
- **It is not "drastically simpler" in lines, and it is not cheap.** The crux is the **size bound**. The
  least fixed point must have small fibres (each fibre an *element* of 𝕍 n, not merely a subset), or the
  target is not an element of its sort.
  - The run-1xx GuardBox counterexample (`ModelNestedUniverseGuardTests.v`) proves that the naive lfp
    *without* such a bound is wrong: it loses `node (wrap leaf)`.
  - The repo already proves an **abstract** small-fibre nested set model: `stratified_nested_set_model`
    (ModelNestedConstrainedStratified.v:206) and `guarded_signature_source_model`
    (ModelNestedGuardedSignature.v:68). Their inputs are a *signature*: constructor kinds, data,
    positions, children, injective values. They allow large administrative indices and per-family
    universe levels. They rest on the generic W-bound (ModelW `WBoundGen`, ModelNestedGuardedW, axiom
    `ZFuniv_W`).
  - These files are **leaves: no realization file uses them** [M, grep].
  - So the bound is not research. It is the job of **building that signature from the declarations**
    (a semantic field classification guided by the cpa derivation) and proving its obligations
    (injectivity of `ctor_val` encodings, smallness of data and domains). That is substantial but
    ordinary.
- **What the route does buy is closure.** Its acceptance condition is the positivity derivation that
  `on_inductive_positive` already carries, plus a few feature flags.
  - It needs no term-shape recognition, no copies, no keys, no born table and no oracle threading
    through the copy checker.
  - Gate cost becomes negligible, so the perf rules stop binding.
  - It removes, by construction, the four remaining `typing` failure causes and the "new shape every
    run" pattern.
- **Estimates [G]:**
  - (a) semantic arm added lazily, enough for `typing`: **5–12k lines, central ≈8k, 20–40 runs**,
    with a go/no-go point after the bound for one Π/indexed container.
  - (b) replacement of the born/copy machinery: (a) + 2–5k lines of migration. Not recommended now.
  - (c) continuing the syntactic route: **5–12k lines, central ≈8k**, plus approvals for perf-bound
    excesses (measured T3/ZCN costs) and an unbounded tail of new shapes (history: R181 central 11k
    for the same goal).
- **Bottom line.** The two routes are comparable in expected lines (≈8k each, central). The semantic
  route's risks are known and few (H3 untyped β, H1 signature construction) and it has a bounded end
  state. The syntactic route has a thinner tail per step but no
  guaranteed end.
- **Recommendation:** one validation increment (§7) first. Then decide (a) versus (c) on measured data
  from the bound for a first non-first-order container (§7, I2/I3).

## 1. What the model interprets today [I]

### 1.1 Terms and inductive blocks

- **Term interpretation.** `interp g v γ t` (ModelInterp.v:135) reads `tInd ind u args` as
  `g_ind ind u v (map interp args)`. Sorts: `Type n ↦ 𝕍 n`, and `Prop`/`SProp ↦ 𝒫 1`. Constants go to
  `g_const`. δ is semantic only through `rm_body`: `g_const ≡ interp body`. ζ is substitution, so it
  holds definitionally in the model. β (`app (lam A f) a ≡ f a`) holds **only when `a ∈ A`**.
- **Block value.** The value of an inductive block of a realized env is fixed by
  `realized_env_model` (ModelRealizedEnvironment.v:16):
  - `rm_ind`: under `pars_fit`, `g_ind ≡ ind_sem`. `ind_sem` (ModelInductive.v) is the set of
    `⟨tag k; enc args⟩` whose args satisfy the constructor telescope, read with the *global* `g`.
    This is a fixed-point equation.
  - `rm_sub`: membership implies `pars_fit ∧ ind_sem ∧ projs_ok`.
  - `rm_small`: the constructor telescope is small at `lvl ind_sort`.
  - `rm_rec`: induction with IH **only for direct recursive arguments**: `rec_ih`, ModelFixOk.v:891.
    No IH is given for nested occurrences. `tFix` soundness goes through the recursor-shaped guard and
    the typed `guard_obligations`.
  - also `rm_ctor`, `rm_branch`, `rm_cidx`, `rm_var`, `rm_recarg`, `rm_idxcl`, `rm_proj_rec`, …
- **Non-nested blocks.**
  - Lfp: ModelRecursive.v Section Block (`blockΨ`, `block_lfp` over `vfam`). The candidate fibres are
    `fib R j args = {x ∈ bbnd j | R j args x}` with `bbnd = 𝕍 (lvl ind_sort)`, so they are *subsets*
    of 𝕍 n.
  - Monotonicity: `pos_arg_mono` for the syntactic class `mpos_arg`, which covers closed / conclusion /
    let / Π-with-closed-domain / up. There is **no nesting case**.
  - Positivity source: `postel_of` (ModelRecursive.v:272) turns the `wf` positivity derivation (`cpa`)
    into `postel`, but only under the syntactic side condition `plain_positivity` (SupportedSpec.v:74:
    "no reduction is used"). So `cpa_reduction` is **never** interpreted semantically today, even for
    non-nested blocks.
  - Smallness (elements of 𝕍 n): ModelRelBlock.v (`rel_small`, L2409) + ModelW.v, by a W-type bound,
    for `rtype` fields only (products with closed domains ending in the block).

### 1.2 Nested blocks today ("mutual-first", README)

- The copies (target plus specialised container copies) are compiled into an *ordinary* mutual block
  `mt`. It is modeled by the ordinary machinery: `nested_tau_step` (ModelNestedTauGenv.v:121) uses
  `gt := block_step g tg mt`.
- The original block is read off it as `tau_ind gt tg mt caps j`. Born realization
  (`born_copy_realization_r`, ModelNestedBornRealBwd.v:582) shows that the original containers equal
  the copies at completed small families.
- **So the copies are not just typing/elimination evidence. They construct the model:**
  1. the fixed point (ordinary lfp);
  2. its smallness (the ordinary W bound applies because copies have `rtype` fields);
  3. the equations `rm_ind`/`rm_ctor`/`rm_branch` for the original containers at the target. The
     certified copy check is what makes 3 provable.
- The **public theorems** (NestedEnvConsistency.v) are stated as "`wf_ext` (with
  `pcuic_positivity_criterion`) ∧ axiom_free ∧ `mvp_env_okb_n ncs decls = true` ⇒
  `realized_env_model Σ (genv_checked_n ncs decls)`" (and consistency corollaries).
  - The gate and the genv are definitions behind names.
  - An additional lazy arm changes their bodies but **not the theorem statements** [I].
  - A replacement would also keep the statements, but it would break the frozen `_rNN` gate convention
    and the PA10 byte-identity unless done additively.

### 1.3 Existing semantic-nesting support [I]

| piece | where | what it gives | limit |
|---|---|---|---|
| `NestedFixedPoint.v` | `nested_lfp`, `nested_container(_mono)`, `nested_mutual_main/_container/_induction` | abstract lfp + abstract nested ≡ mutual-first equivalence | abstract (predicates), no sets/sizes |
| `container_model` + Section CM | ModelNestedIndexedRealization.v:623-662 | for **every declared block** (`container_model_decl`): `cm_iblock_least` (no `pars_fit`), `cm_iblock_fixed_point` (needs `pars_fit`), `cm_iblock_rec_interp`, `cm_iblock_closed` | uniform assumption params (`#|ind_params| = ind_npars`); fields read in the telescope env |
| `iblock_operator_mono`, `iblock_fields_mono` | same file L222 | the container *operator* is monotone in the recursive predicate P | monotone in P, **not** in the parameter values |
| `polynomial_set*` | ModelNestedPolynomialSets.v (174 l.) | small lfp, covariance at small parameters, induction, `completed_polynomial_set` | first-order templates (param or recursive fields only) |
| `completed_container_realization`, `block_fixed_point`, `block_family_small_selected` | ModelNestedContainerRealization / BlockRealization | first-order containers, uniform Type params, no indices | no Π fields, no nesting-through-container |
| `arities_rec_sound_source(_par)` | ModelGlobal.v:1997/2246, ModelGenericBlocks.v | **typing in the arities env is sound in `gAr rest kn mdecl X` for an arbitrary family X** (the set-valued block variable) | **requires** `fib … X … ∈ 𝕍 (lvl ind_sort)` under `pars_fit`, i.e. exactly the smallness bound |
| `stratified_nested_set_model`, `stratified_nested_model_unique`, `guarded_signature_source_model`, `nested_fibre_set_small/equation/induction`, `nested_reachable_bound` | ModelNestedConstrainedStratified/ConstrainedFibres/GuardedSignature/GuardedPathBound/GuardedW (≈1.1k l.) | **abstract nested (main + container) set model with small fibres**, large administrative indices, per-family levels, uniqueness | input is an explicit signature (C kinds, P positions, NR data, Dom, child, mkv with injectivity); **unused by any realization file** [M] |
| `pos_arg_mono` | ModelRecursive.v | interp monotone in the family for `mpos_arg` | no nested case, no reduction |
| GuardBox counterexample | ModelNestedUniverseGuardTests.v | the naive lfp over the *guarded* container lookup is not monotone and loses inhabitants | constrains any design (§4, H1) |

## 2. The "monotone container" statement (Task 1)

Let `C` be a declared block with parameter telescope `Π (p₁:P₁)…(p_n:P_n)` and positive slot set
`S ⊆ {1..n}` (the slots `cpa_nested` opens). For parameter values `As`, `Bs`:

**(MC)** `As ≤_S Bs` ∧ `pars_fit C Bs` ⇒ ∀ b Is x, `x ∈ g_ind (C,b) u v (As ++ Is)` ⇒
`x ∈ g_ind (C,b) u v (Bs ++ Is)`.

The ingredients:

- **Order `≤_S`.** Equality off `S`. On a slot of type `Π Δ, Type@{l}`, the pointwise order on
  function graphs with the **same domain** `⟦Δ⟧`: `∀ d ∈ ⟦Δ⟧, app A d ⊆ app B d`. A graph is a set, so
  "same domain" has to be part of the order.
- **Only the larger side needs `pars_fit`.** Indeed `A ⊂ B ∈ 𝕍 l ⇒ A ∈ 𝕍 l` fails in general, but
  `A = {x ∈ B | …}` is in 𝕍 l by separation. The candidates of a Knaster–Tarski iteration are of this
  form *below a small bound* (see H1). The scratch lemma E1 (§5) proves exactly this reduction from
  `container_model`.
- **Indices.** The indices `Is` are fixed (`cpa_nested` requires `nested_indices_nonrecursive`: no
  target in the indices). Index *terms inside the container's fields* may mention the positive slot only
  in positive positions, and the cpa opening guarantees this. Semantically they must be **invariant**
  under `≤_S`. This holds when the index terms do not mention the slot. Otherwise it needs the slot's
  value to be used only through membership, which does not hold in general. The scratch E2 isolates
  this as an obligation (two marked admits).
- **Non-uniform parameters** (convSpec0's `Γ`). `container_model` assumes uniform params, so a
  non-uniform container must be read as an indexed family with the non-uniform params as indices. Then
  (MC) is "monotone in the uniform positive slot, at every index". This needs a non-uniform variant of
  `container_model` (missing).
- **Mutual containers.** `cpa_nested` only admits **single-body** containers
  (`container.(ind_bodies) = [body]`, EnvironmentTyping.v:1960ff). So (MC) is only needed for
  single-body containers. The *target* may be mutual (`typing` is not).
- **Containers that are themselves nested** (convSpec0 ⊃ All, lift_typing; All_local_env ⊃ …). (MC)
  for `C` is proved from `C`'s own model by induction on the global environment. Its field
  monotonicity is the general open-term lemma (§3, H2) applied to `C`'s fields, whose own nested
  occurrences use (MC) for earlier containers.
- **Let-ins in containers** (convSpec0's `conv_Case` etc.). ζ is semantic (interp of `tLetIn` is a
  substitution), so let-ins inside fields cost nothing semantically, unlike the syntactic route (R160:
  1.05–2.25k and +25–62% time). Let-ins in the *parameter telescope* are not supported by
  `container_model` and would need work, but none occur for the `typing` containers [I].
- **Universe level of the carrier.** The target with sort `Type@{n}` must have fibres in `𝕍 n`, where
  the level is taken at the valuation. For a container slot of type `… → Type@{l}`, the candidate
  must be in `⟦… → Type@{l}⟧`, which needs `n ≤ l` (cumulativity `𝕍 n ⊆ 𝕍 l`). `n ≤ l` follows from
  the typing of the constructor type in the arities context (on_constructor). This is cumulativity on
  **sorts**, not the NEW-C cumulativity of inductive *denotations* that R181 flagged as a risk.
- **Prop/SProp containers.** If `C : Prop`, its denotation is in `𝒫 1`, and monotonicity is
  implication of inhabitedness (easy). If the target is in Type and `C` is in Prop, `ctor_val` of a
  propositional block is ∅, and the field set is `𝒫 1`-valued. Nothing new is needed. SProp targets
  are irrelevant to the size issue (bound `oneS`).

## 3. Proposed gate condition and what disappears (Task 3)

### What the checker would decide

**Positivity: nothing new.** `on_inductive_positive : arities_decl = mdecl + positive_inductive`
(EnvironmentTyping.v:2348) is part of the `wf` premise of every public theorem. It already contains a
`comparison_positive_argument` derivation for every constructor argument, including `cpa_nested` with
the cpa opening of the container constructors at a fresh marker. The certified nested positivity
checker in `safechecker/` is the decision procedure that produced it. The model proof would recurse on
that derivation (Type-valued data, usable when proving a Prop/SProp conclusion).

The semantic arm's boolean only needs to rule out what the proof cannot handle (§4):
- let-in parameters, or non-uniform positive slots, if not supported;
- `cpa_reduction` steps whose β-redexes are not well typed (not decidable cheaply; see H3);
- the supported-feature flags of today (`only_supported`, projections, SProp elimination, primitives).

These are O(size of the declaration) checks with no environment fold [I], so their gate cost is
negligible against today's 25 s [G].

### Fate of the recognition arms

| syntactic piece | semantic route |
|---|---|
| copy generation (NestedMvpNormGenS, born keys, cert table, nkeys=41) | **gone** |
| field ↔ copy matching (β, δ-developed comparison, projections, capture permutation C1/C2a/C2b, membership NEW-A) | **gone**; replaced by the semantic open-term lemma H2 on the cpa derivation |
| ζ image of let-in containers (`mvp_zeta_block`, R160) | **gone**: ζ is definitional in the model |
| universe oracle with certified tables (PT181/PT205x, `mvp_tab_certw`) | **gone for nesting**: level facts come from the typing of the constructor in the arities context (`n ≤ l` is a theorem, not a table) |
| key cycle (convSpec0 copy ↔ prod keys, R203 joint SCC) | **gone**: no keys; the joint fixed point is the target's own lfp |
| βδζ normalisation of field types | **semantic**: δ by `rm_body`, ζ definitional, β needs typed arguments (H3); no syntactic normaliser in the gate |

The four remaining `typing` failure causes:

| cause | syntactic fix | semantic route |
|---|---|---|
| gates 7/12: membership arm for open constant-headed arguments (NEW-A) | 1–2k + C1 0.5–1.2k (R191) | covered by δ via `rm_body` inside H2 [I] |
| gate 15: oracle threaded into mvp_container/bcontainer/compile (160 files, stop rule) | 60-file signature change | no oracle [I] |
| gate 25: 47 fields, joint SCC of convSpec0 copy ↔ prod keys | 0.9–1.8k + 17-field floor (R203) | no keys; prod/sigT are first-order containers [I] |
| ζ in fields (case_branch_type let) | 1.05–2.25k, perf +25%/+62%, not approved | definitional [I] |

### Can invariance under conversion replace syntactic normalisation?

Only for **typed** conversion. `positivity_red` (PCUICPositivityReduction.v:325) is *untyped*
βδζ+lift pushes. The model validates δ and ζ unconditionally, but β only when the argument lies in the
λ's domain. So `cpa_reduction` must be paired with a typing of the redex: subject reduction for
`positivity_step` from the typing of the constructor type in the arities context (H3).

## 4. Obstacles (Task 4)

All lines are [G]. "Support" summarises §1.3.

| # | obstacle | existing support | difficulty | lines |
|---|---|---|---|---|
| H1 | **Size bound.** The lfp must have fibres ∈ 𝕍 n. Knaster–Tarski over candidates `≤ H` needs one small pre-fixed point H (Φ(H) ≤ H, each fibre of H ∈ 𝕍 n). Below H, every candidate fibre is in 𝕍 n by separation, so container `pars_fit` holds and (MC) applies. The GuardBox theorem shows the bound cannot be dropped. The repo route is the abstract signature model: build the signature (kinds = target ctors + container ctors at reachable indices, data = slot-free field values, positions = fields through the slot incl. Π-domains, child = index of the reached family) from the declarations, and prove injectivity/smallness obligations. | **abstract model exists**: `stratified_nested_set_model`, `guarded_signature_source_model` (unused leaves), `WBoundGen`, `ZFuniv_W`; first-order instance `polynomial_set_*`; `nested_mutual_main` | medium–high: semantic classification of container fields (data vs positions vs nested), injectivity of tag encodings, data of Π-fields (graphs) small; non-uniform params become large administrative indices (supported) | 1–3k |
| H2 | **Open-term monotonicity on the cpa derivation**: interp of a constructor argument type is monotone in the block family, by induction on `comparison_positive_argument` (closed, recursive, product, let, head, up, upA, reduction, nested) | `pos_arg_mono` for closed/concl/let/Π/up; `tagree_noocc` for closed; `arities_rec_sound_source` for interp with a family variable | medium; the nested case uses (MC) and the cpa opening (which is syntactic: `comparison_abstract_nested_constructor`) | 1.2–2.5k |
| H3 | **`cpa_reduction` is untyped**: semantic β needs typed redexes. Today it is sidestepped by `plain_positivity` (no reduction). Needed for `typing` because its fields are constant-headed (`lift_typing`, `wf_local`, `ctx_inst`, `case_side_conditions`, …) | `rm_body` (δ), ζ definitional | medium–high: needs subject reduction of `positivity_step` on the typed constructor type, or a new typed variant of the derivation | 0.6–1.5k |
| H4 | **(MC) per container**: E1 shape (done in scratch) + field monotonicity in the parameter environment (E2) + index invariance + function-type slots (pointwise graph order with fixed domain) + non-uniform params (convSpec0's `Γ`) | `container_model` (uniform only), `iblock_operator_mono` | medium | 1–2.5k |
| H5 | **New genv step + all `rm_*` fields** for a block modeled as the bounded lfp: `rm_ind` and `rm_ctor` from the fixed-point equation, `rm_small` from H1, `rm_rec` (direct IH only: easy), `rm_branch`, `rm_cidx`, `rm_var`, `rm_recarg`, `rm_idxcl`, `rm_proj_rec`, `rm_uniq`, … | `block_step`/ModelGenericBlockRealization as template, `cm_iblock_*` | medium, long | 1–2k |
| H6 | **Gate arm + wiring**: new `mvp_block_okb_*` lazy arm, `genv_*_step`, chain entries in `mvp_env_okb_n`/`genv_checked_n`, frozen `_rNN`, PA10 byte-identical, native typing-top test | existing chain pattern (~14 arm pairs) | low | 0.3–0.7k |
| H7 | **Elimination into Type / dependent recursor**: `rm_rec` only needs direct IH. `tCase` uses `rm_branch`/`rm_ind`. `tFix` uses guard obligations typed in `typing`. **No nested recursor is needed** | ModelFixOk | low (included in H5) | — |
| H8 | **Interaction with mutual-first copies**: a block accepted by both arms gets the first arm's genv (lazy `if`), so no coherence lemma is needed between them [I] | lazy chain | none | — |
| H9 | **Perf rules**: the gate arm is cheap, but it sits at the *end* of the lazy chain, so it costs only on blocks the old arms reject. Gate times for already-accepted envs are unchanged by construction [I] | — | none | — |
| H10 | **cpa side conditions narrower than Rocq**: single-body containers, uniform npars, `nested_indices_nonrecursive`. `typing` passes them, being accepted [I]. Other user blocks may not, but that limits the `wf` premise, not this route | — | none | — |

Totals for (a): H1+H2+H3+H4+H5+H6 ≈ **5.1–12.2k, central ≈8k**. No item looks impossible [I]:
- H1 has its abstract theorem already;
- H3 is the item most likely to need something outside `setmodel/` (subject reduction for
  `positivity_step`, or a typed derivation).

## 5. Scratch experiment (Task 5)

`design/r206/R206Mono.v.txt` (module functor over `ModelNestedIndexedRealization`):

- **E1 `cm_container_mono`** (no admits). From `container_model`, operator inclusion `As ⇒ Bs`, and
  `pars_fit Bs` **only**, `iblock_original As Is ⊆ iblock_original Bs Is`. The proof is five lines:
  `cm_iblock_least` at As, `nested_lfp_least`, `nested_lfp_closed`, `iblock_operator_mono`,
  `cm_iblock_fixed_point` at Bs. This confirms that (MC) reduces to operator monotonicity with what
  exists, and that only the larger side needs `pars_fit`.
- **E2 `fields_env_mono`** (two SCRATCH admits, Admitted). Field monotonicity in an environment
  preorder `Ele` closed under `scons`, given the per-field obligations: fixed fields grow, and Π-domain
  and index terms are invariant. The two admits show the real gap: `P` (an arbitrary
  `nat → list ZFSet → ZFSet → SProp`) is not known to respect `≡` on index lists. So the real lemma
  must either range over ≡-respecting predicates or prove index terms syntactically slot-free (which
  the cpa opening gives).

Compilation result [M], `design/r206/R206Mono.out.txt`: compiled with exit 0 in 4.0 s against the
2026-12-08 rebuilt .vo files. The first attempt, against the stale .vo files during the rebuild, failed
with "inconsistent assumptions over PCUICAst".
- `Print Assumptions cm_container_mono`, run inside the functor, lists only the `IZFU` interface
  parameters (`ZFSet`, `ZFin`, `ZFcomp`, …) and the primitive types. That means E1 is closed, with no
  admitted lemma.
- `fields_env_mono` is reported as `Admitted`, as intended.

The repo has no concrete `IZFU` instance to instantiate the functor against, so this is the strongest
check available in scratch.

## 6. Estimates (Task 6)

| route | lines | runs | basis |
|---|---|---|---|
| (a) semantic lazy arm, enough for `typing` | 5.1–12.2k, central ≈8k | 20–40 | [G] §4; H1 (1–3k) and H2 (1.2–2.5k) dominate; H3 is the main risk |
| (b) semantic replaces born/copy | (a) + 2–5k migration (ModelNestedEnvTests 3995 l. of gate evaluations, frozen gates, PA10) | +8–15 | [G]; deletes nothing that must go; **not recommended** |
| (c) syntactic, finish {7,12,15,25} | 5–12k, central ≈8k | 20–40 | [I] from R191 (gate 25 pieces 3–7k; gates 7/12 C1+NEW-A 1.5–3.2k), R201 (gate 15: 160-file oracle threading, stop rule), R203 (SCC 0.9–1.8k, gate 16 0.15–0.4k, cert 23 0.1–0.3k), R160 (ζ 1.05–2.25k); [M] perf: T3 gate ≈36 s / cert ≈18 s and ZCN +25%/+62% exceed the approved 27 s/17 s |

The comparison is honest only with three caveats:
1. (c) has a history of underestimating *coverage*: each closed failure exposed new shapes (R181
   central 11k for the same goal, and the runs since then built pieces without closing the gate).
2. (a) has no track record: the abstract bound exists, but no instantiation from declarations has been attempted, and none of H2/H3/H4 has been.
3. Under (c) the perf bounds will need re-approval; under (a) they will not.

## 7. Recommended plan

**I1 (one run, validation, additive, no gate touched).** A new file
`theories/ModelSemanticContainerMono.v` containing:
- E1 as is;
- E2 without admits, restricted to ≡-respecting predicates (the `nested_lfp` candidates of a
  container are ≡-closed);
- a lemma "candidates below a small bound H satisfy `pars_fit`, hence (MC) applies";
- the GuardBox instance: under the polynomial bound from `polynomial_set_always_small`, the bounded
  semantic lfp of `GuardTree` contains `node (wrap leaf)`. This is the repaired version of
  `actual_nested_lfp_loses_inhabited_node`.

**Acceptance test for I1:**
- the file compiles, and `Print Assumptions` is closed (no axioms beyond the IZF/Choice module
  parameters);
- `make -q real-all` = 0, coverage reports only the RelevanceSketch line;
- no gate/genv definition changed, PA10 byte-identical, so the native gate/cert times are unchanged;
- size ≤ 400 lines [G].

**I2 (2–3 runs).** H1+H5 for **first-order** containers (list/All/prod/sigT shapes), via
`polynomial_set` or by instantiating `stratified_nested_set_model`, as a lazy arm accepting a rose-tree / `All`-nested test block without copies.
Measure lines against the guesses.

**I3 (go/no-go, 3–6 runs).** H1 by instantiating `stratified_nested_set_model` /
`guarded_signature_source_model` for **one container with a Π-field or a non-uniform index**
(`All_local_env`-like or a convSpec0 fragment), together with H3 for one constant-headed field
(`lift_typing`).
- If I3 lands within 2× of its guess, continue with (a). H2/H3/H4 for `typing`, then H6.
- Otherwise fall back to (c), keeping I1/I2 as a reusable small-block arm.

## 8. Decisions needed

1. Approve I1 (one new setmodel file, additive, no gate change)?
2. Freeze or pause the syntactic route (c) while I1–I3 run, or continue both?
3. For H3: is a typed variant of `cpa_reduction` (or subject reduction for `positivity_step`)
   acceptable as a proof obligation in `pcuic/`? Or must the semantic route stay inside `setmodel/`,
   which would force a syntactic "δζ only, no β" restriction checked by the gate?
4. Is reusing the currently unused leaves (ModelNestedConstrainedStratified, ModelNestedGuardedSignature)
   as the H1 foundation acceptable, or are they slated for removal?
