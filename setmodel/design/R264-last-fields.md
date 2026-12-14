# Run 264: evaluation cost, telescope-typed container parameters, remaining field classes

Base 875db3b36. Commits 7a0e4a7c5 (T1), ada3772f3 (T3), docs commit.
Tags: [m] measured, [i] inferred, [g] guess.

## Counts (typing environment, design/r264/Meas6.v.txt) [m]

| state | typing | convSpec0 | term | registered containers |
|---|---|---|---|---|
| base (run 263) | 220/229 | 642/661 | 58/63 | 18 (see R263) |
| after T1 | 220/229 | 642/661 | 58/63 | same 18 |
| after T3 | 220/229 | 642/661 | 58/63 | 19: the 18 + case_side_conditions (p1 = 1, nq = 10) |

Outputs: Meas6-T1.out.txt, Meas6-T3.out.txt; EnvChk.v.txt with EnvChk-T1.out.txt, EnvChk-T3.out.txt
(env evaluation 12-13 s before the first timed check; later Evals reuse the VM-cached values).

## T1: evaluation cost [m]

Cause (design/r264/Prof4.v.txt, P-probes in the run scratch): under `vm_compute`, `&&`, `||`,
`existsb`, `forallb` are strict functions, so every alternative of `field_okb`, `fsmall2b`,
`famc_okgb`, `regfs` and every `cstr_dom` of the ~4800 constraints was evaluated even after the
result was decided (`false && slow` costs `slow`). One `edomb` scan costs ~27 ms; `clos_cs`
of a block sort ~0.4 s; `bf_of`/`cst_find` ~0.5 ms per lookup (not the bottleneck).

Fix (no statement of a lemma/theorem changed, only Definition/Fixpoint bodies, stmts-T1.txt):
* every decision procedure on the oracle path is written with nested `if` (convertible to the
  `&&`/`||` form, so the soundness proofs are unchanged up to a few `case: ifP`); `edomb` uses a
  lazy `lex` with `lex_existsb : lex f l = existsb f l`;
* `regfs (Some φ)` tries `fsmall2b … φ` before `fsmall2b … (clos_cs φ s0)` (the closure is only
  computed on fallback; `regfs_sound` covers both via `fs_sound_orb`);
* `cuseb` tries `φ` before `clos_cs φ L`, and `contb_atP` evaluates `cuseb` last;
* `env_chk φ decls : bool * bool * list centry` (ModelNestedShapeC) computes `cont_okbx (Some φ)`,
  `nested_env_okcb φ` and `cs_ofx (Some φ)` in one pass sharing the tail registration;
  `env_chk_spec` (equality with the three existing functions) and `env_chk_ok`.

| measurement (vm_compute, o=120) | before (run 263) | after T1 | after T3 |
|---|---|---|---|
| `cs_ofx (Some φ) rest` registration | 615 s | 12.0 s (env cached) | 29.6 s (`env_chk φ rest`, incl. cont_okbx + nested_env_okcb) |
| registration incl. first env evaluation (~12 s) | — | 24.4 s | 29.2 s |
| `nested_okcb` typing / convSpec0 / term | not measured (each recomputes registration) | 26.1 / 22.5 / 0.43 s | 30.8 / 27.3 / 0.40 s |
| registration + 3 block checks, one Eval | — | 60.9 s | 68.2 s |
| `env_chk φ tyenv` (whole env: cont_okbx + nested_env_okcb + registration) | — | 38.1 s | 42.9 s |

Accepted fields and the container list are identical before/after T1 [m].
`ModelContOracleTests` compiles in 31.6 s instead of 75.6 s [m, perf-T1.txt].

## T3: parameters of telescope type [m]

Q5/Q9 (design/r264/Q9.*): for the unregistered containers only the sort conjuncts failed for
parameters whose type is a telescope `Π Γ. s` (predicate parameters) and for the family
parameter's own leaf; `fs (tSort leaf)` is false, but `lvl_leqcb (clos_cs φ s0) leaf s0` holds.
Landed:
* `pi_okgb lb fs i t` takes a leaf test `lb : sort -> bool` (PiTel section: `hlb : forall s, lb s ->
  lvl w s <= lvl w s0`); `pi_okb` is the `lvl_leb` instance (statement unchanged);
* `qs_sound gb nw H qb` (every element of `interp t` is in `𝕍 (nw w)`), `fs_qs_sound`;
  `tsat_sortsg`, `tsat_sorts_firstng`, `qsorts_hqsFg` take `qs_sound`;
* `pi_elem_small`, `pi_leaf_in`, `pi_tel_sub` (an element of a telescope type with small domains and
  a leaf below `s0` is in `𝕍 (lvl w s0)`);
* `famqb t := if fs t then true else pi_okgb lb fs 0 t`, used by `qsortsgb` in `famc_okgb`,
  `famqb_sound`; `famc_okgb … fs s0 lb`;
* `regleb xo s0 s` (`lvl_leb`, then `φ`, then `clos_cs φ s0`) with `regleb_sound`.

Effect: case_side_conditions registers at (1, 10). It gains no field [m, Q10]: in typing's
`case_side_conditions` field the arguments after the family parameter mention `typing` (the
typing predicate is a second family argument; `no_ind_occ` of `skipn (S p1) args` fails) and the
inner body `Up(All_local_env_c …)` passes neither `selfb` nor `contb`.

Still unregistered, exact reason [m, Q9]: for the parameter that is the family, `ctor_okF` fails —
case_branch_typing (p1 = 1, 2), primitive_typing_hyps (p1 = 1), conv_prims (p1 = 0, 2),
predicate and branch (p1 = 0: the family occurs under `list`/`context_decl` in a constructor
field, i.e. two-level containers). For p1 where the body passes, the family parameter's type is
not a sort (`checker_flags`, pi fails). Registering these needs the constructor-field check to
accept registered containers (a container field inside a container constructor), not done.

## Remaining failing fields (after T3) [m]

typing (9): occ:app 4 (`lift_typing0 (λ…) Σ Γ (typing …)` — self under `tUp` via a λ-redex app);
case_side_conditions 1 (above); case_branch_typing 1, primitive_typing_hyps 1 (unregistered);
All(level) 1 (`All fix_obligation (λ o. on_obligation (λ…) Σ o) (guard_obligations …)`: levels
pass, inner `on_obligation` app fails = T2); convSpec0 1 (T4).

convSpec0 (19): free-notsmall:app 10 (`lift_typing0` λ-redex applied to Σ Γ and a typing
argument; T5); occ:app 6 (`conv_branches`, `conv_mfixpoint` ×2, `conv_mfixpoint_up` ×2, one
`ind_telescope`/`rev` app); free-notsmall:prod 2 (`Π term. list term`, `Π t. is_true
(is_allowed_ind_elimination …)`); conv_prims 1 (unregistered).

term (5): predicate 1 (unregistered), list(branch Up(term)) 1 (inner `branch` unregistered),
occ:app 3 (`mfixpoint Up(t) term` ×2, `prim_val Up(term)`).

## Not landed

* T2 (occ:app): every occ:app field has the self under `tUp` inside a constant applied to
  arguments; `qacc_delta` needs a section hypothesis tying `cdf` bodies to `g_const`
  (`app (g_const c u w) a ≡ interp g0 w (scons a γ) body`) plus one non-recursive unfolding step in
  `field_okb`; not wired [i: delta alone yields 0 fields while the self sits under `tUp`, run-263 note].
* T4 (convSpec0 as container in typing): needs `convSpec0` registered as a container, i.e. an
  earlier NESTED block's data (`nested_shape`) turned into a `centry`; not attempted.
* T5 (λ-redex / prod fields of convSpec0): no interp-invariance for the β step proved; shapes above.
* No block passes, so no `env_model` instance is stated (T6 second half not applicable).

## Perf and verification [m]

All targets within 3% (perf-T1.txt; perf-T3.txt: after the andP-view proofs ModelNestedAuto -0.3%,
ModelContAuto +1.9% over 5 interleaved rounds; the first T3 round had ModelNestedAuto +3.7% from the
case-chain proofs, fixed). ModelContOracleTests 75.7 -> 31.6 s. Verification: verify-T1.txt,
verify-T3.txt (make, real-all -q, tests, coverage, PA10/PANI/Root identical, layer checks 0).
Native line not rebuilt: no changed or added constant appears in design/r261/native-list.out.txt
(name grep). Long tests: rc 0 in 1907 s (long.txt).
