# Run 257: a `satisfies` guard on `ctor_mono` (prototype, NO-GO)

Base b111b97d4. Scratch-only prototype of option 1 of R256: give the
`ctor_mono` conjunct of `nested_shape` a universe-constraint hypothesis, so
that container uses whose level equals the block's level only under the
constraints are accepted. No theory, test or tool file was edited.
Tags: [m] measured, [i] inferred, [g] guess.

## Verdict: NO-GO (as a landing). The check itself is ready.

- The constraint-aware check is done and proved, with no axioms or admits
  (`design/r257/SatC.v.txt`, 85 lines, compiles against the tree in 4.6 s) [m].
- It cannot be wired into `ctor_mono`/`block_lfp` without changing `genv_of`.
  `genv_of` builds the model from the declarations only and has no `univs`.
  The constraints that equate `term`'s levels are global monomorphic
  constraints; they are not in `ind_universes`.
  Changing `genv_of` means editing the protected `theories/Nested/ModelNestedEnv.v`,
  which mentions `genv_of`/`block_step`/`step_of` 63 times [m].
- Even with the guard, nothing more is accepted in the typing environment [m].
  `term`'s `list@{max(Set,186,801,802)}` use now passes the level check, but it
  still fails `contb`: its element is `branch term`, not a self occurrence
  (`selfb` is false). `All` still fails its own registration.

## Q0. Is the guard needed? Yes, for `term`; it does not help `All`.

- A nested use needs two directions [i]:
  - smallness goes up (`cc_small`, `cc_hA`, `co_small`): container level nc ≤ block level L;
  - `AccR` goes down (it quantifies over `TSp n`): L ≤ nc.
  
  So nc = L is needed at every valuation the proof touches. This is why R256 used `lvl_eqb`.
- `term` [m, `design/r257/Cq-term-levels.txt`]. In the global constraints of
  the typing environment (4693 constraints) we have `186 ≤ 625`,
  `801 ≤ 625` and `802 = 625`.
  - The `802 = 625` constraint gives L ≤ nc.
  - The two `≤` constraints give nc ≤ L.
  
  Under `satisfies`, `max(Set,186,801,802) = 625`. Without it the two can
  differ (take 186 := 1000), and for L > nc no family closed under `blockΨ` is
  small at nc, so `ctor_mono` fails there [i].
- The equality cannot come from `bo_small`'s guard. That guard sits on the
  smallness conjunct; `bo_pos`/`ctor_mono` stay unguarded. Nor can it come from a
  max-level choice, because the level of the use is fixed by the instance `uc` [i].
- `All` [m, `TyMeasC.out.txt`].
  - Its parameters are `Type@{77}` and `A -> Type@{78}`, and its sort is
    `max(Set,77,78)`. It has 0 constraints of its own.
  - Both the old and the new check reject both parameter sorts.
  - What it needs is a ≤ check in its own registration (77 ≤ max(77,78) holds
    at every valuation), not a guard [i].

## Q1. Design: where `satisfies` would go

- Smallest design [i]: a Section variable `φ` of ModelRecursive's `Block`, with
  - `ctor_mono_below` changed to `forall w, satisfies w φ -> ...`;
  - `block_lfp` kept as the intersection.
- Problem 1: at valuations that do not satisfy φ, `blockΨ` is not monotone and in
  general has no least fixed point. So `block_lfp` loses its fixed-point meaning
  there. `fib_lfp`, `fib_lfp_params`, `block_lfp_closed` and `block_lfp_unfold`
  would all need a `satisfies` premise. Their consumers:
  - ModelGlobal Section Rec (`rec_sub`, `rec_noctors`, `rec_ind_eq`): already under
    `satisfies`, at `subst_instance_valuation u v`. These are fine.
  - ModelFix `block_wf_ind`: builds a family at every `w1`. Breaks.
  - ModelRelBlock `lfp_in_closed`/Rgood, ModelBlockN, ModelContainerFam,
    ModelContainerInv: these would need the guard threaded through.
- Problem 2: φ must be the global constraints, but `genv_of decls` (ModelGlobal
  l.140) takes no `univs`. So `block_step g kn mdecl` cannot depend on φ.
  The paths are:
  1. add `univs` to `genv_of`/`step_of`. This changes the protected
     ModelNestedEnv.v and NestedEnvConsistency.v, and the Pipeline statements.
  2. hide an ∃φ inside the SProp `ctor_mono`. Then `block_lfp` is the
     intersection over an empty class at bad valuations (the full family), and
     the same `fib_lfp` failures as in problem 1 follow.
  3. compute φ from `mdecl` without Σ. Impossible: the container sorts and the
     constraints live in Σ.
- Plain blocks would be unaffected: `ctor_mono_of_postel` proves the guarded
  form from the unguarded one by weakening [i].
- All three designs fail on a protected file or on `block_wf_ind`. That is the
  stop rule.

## Q2. Prototype (`design/r257/SatC.v.txt`) [m]

- `lvl_eqcb φ s s0 := lvl_eqb s s0 || leqcb φ u u0 && leqcb φ u0 u`.
  `leqcb` checks, for each non-Set expression of `u`, one of:
  - it is in `u0`;
  - a constraint `u1 ≤ u2` or `u1 = u2` of φ has it in `u1` with `lsubb u2 u0`;
  - an `=` constraint has it in `u2` with `lsubb u1 u0`.
  
  This is one step, with no fuel.
- Lemmas:
  - `lvl_eqcb_spec : lvl_eqcb φ s s0 -> (forall v, satisfies v φ -> lvl v s = lvl v s0) /\ Sort.is_propositional s = Sort.is_propositional s0`;
  - `lvl_eqcb_of_eqb`;
  - helpers `leqcb_sound`, `edomb_sound`, `cstr_dom_sound`, `sat0_le`, `sat0_ge`.
- Nothing downstream was prototyped, because of the stop rule. There are no
  consumer diffs.

## Q3. Landing cost

Inferred, not built. The cost is not bounded by the GO criteria.
- Statements that would change: `ctor_mono_below`, `ctor_mono`, `block_lfp`,
  `fib_lfp`, `fib_lfp_params`, `block_lfp_closed`, `block_lfp_unfold`,
  `ctor_mono_of_postel` (ModelRecursive); `genv_of`, `step_of`, `block_step`
  and the GM `block_ok.bo_pos` (ModelGlobal); `nested_shape` (ModelBlocks);
  `block_wf_ind` (ModelFix); `lfp_in_closed` (ModelRelBlock); `cfb_lvl`,
  `contb_at`, `ce_okub` (ModelNestedAuto).
- Plus the protected ModelNestedEnv.v (63 uses), which is a hard NO.
- Text uses: `block_lfp` appears 55/18/13/10/10/10/9/8/7/7 times across
  ModelRecursive/ModelBlocks/ModelContainerFam/ModelRelBlock/ModelGlobal/ModelBlockLfp/ModelContainerInv/
  Pipeline LawfulSlices/ModelFix/ModelBlockNTests; `ctor_mono` 23 times in ModelBlockNTests [m].
- Timings: no consumer was rebuilt, so there is no scratch vs tree comparison.
  SatC alone compiles in 4.6 s [m]. Tree files are unchanged.

## Q4. Re-measurement on the typing environment (`TyMeasC.{v,out}.txt`, 45.5 s) [m]

- The φ used is `typing_environment.universes` (4693 constraints).
- Accepted fields, old check vs `lvl_eqcb`: typing 24/229 → 24, convSpec0
  28/661 → 28, term 23/63 → 23. The parameter-sort check is unchanged (false)
  for typing and convSpec0.
- `term`: the one `list@{max(Set,186,801,802)}` use moves from
  `cont-bad:list(level)` to `cont-bad:list`.
  - The level check passes and the domains pass.
  - `selfb` fails: the element is `tInd branch`, not `term`.
- `All` (p1=1): own constraints 0; parameter sorts (old, new) = (false, false), (false, false).
- Registered containers: `list` only, unchanged. Blocks that are NESTED-OK: unchanged (0 of 3).

## Decisions needed

1. Whether to allow a `univs` argument in `genv_of` (that is, editing the
   protected ModelNestedEnv.v). Without it, no `satisfies` guard can reach `ctor_mono`.
2. More useful first steps, which need no guard:
   - container composition (`list ∘ branch`, with `branch`/`predicate` as
     non-recursive record containers);
   - a ≤-based registration check for multi-level containers such as `All`.
