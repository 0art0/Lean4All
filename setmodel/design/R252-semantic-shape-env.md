# Run 252: env-level semantic shape (A) and more `qacc` shapes (B)

Base aa5858607, branch setmodel-m6. Tags: [m] measured, [i] inferred, [g] guess.

## A1: design (option (i))

`only_supported` stays syntactic and its statement is unchanged. The
env-level theorem takes a model-indexed predicate instead:

```
Fixpoint shape_env {cf : checker_flags} univs retro (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (kn, InductiveDecl mdecl) :: rest =>
      (supported_decl kn mdecl /\ GMB.shape_decl (g:=genv_of rest) univs retro kn mdecl rest) /\
      shape_env univs retro rest
  | (_, ConstantDecl _) :: rest => shape_env univs retro rest
  end.
Lemma shape_env_tail {cf} univs retro kn d rest :
  shape_env univs retro ((kn, d) :: rest) -> shape_env univs retro rest.
Lemma shape_env_of_supported {cf} univs retro decls :
  only_supported (mk_global_env univs decls retro) -> shape_env univs retro decls.
```

`GMB.shape_decl` (R250) is `(plain_positivity \/ GMB.nested_shape) /\
sprop_elim_proofs`; the nested part reads the interpretation `genv_of rest`
of the declarations before the block, so `shape_env` is the semantic,
model-dependent component; `only_supported` is its syntactic instance.
All new definitions are in `theories/Mutual/ModelBlocks.v` (no new file, so
no perf cost from a new Include).

## A2: changed statements (before / after)

`positivity_sound` (ModelBlocks.v), last premise:

```
before:  supported_decl kn mdecl -> plain_decl kn mdecl ->
after:   supported_decl kn mdecl -> GMB.shape_decl (g:=g) univs retro kn mdecl rest ->
```

`env_model_wf_pos` (ModelBlocks.v), one premise:

```
before:  only_supported (mk_global_env univs decls retro) ->
after:   shape_env univs retro decls ->
```

Unchanged statements, proofs adapted: `comparison_positivity_sound` (passes
the shape directly instead of `GMB.shape_of_plain`), `env_model_wf_gen`
(converts with `shape_env_of_supported`), `env_model_wf`,
`realized_cons_block_pos` (ModelGenericBlocks.v; applies `GMB.shape_of_plain`),
`realized_cons_block`. These are the only changed existing statements of
the run (statement script: 1 reported + `positivity_sound`, a `Definition`
whose type the script does not parse). Public theorems, protected files and
top-level Nested files are untouched.

**What replaces `on_inductive` for a nested block.** Nothing could be
replaced without a new hypothesis: `positivity_sound` keeps the premise
`on_inductive (lift_typing typing) (Σ, univs) kn mdecl` at the ambient
criterion `pc`. Its only proof, `comparison_positivity_sound`, needs
`PositivityShape` (`psh_ctor`: constructors are
`comparison_positive_constructor`), and `positive_cstr_arg` has no nesting
case. So:

- at a `PositivityShape` criterion (the production
  `pcuic_positivity_criterion`), `positivity_sound` now accepts the nested
  shape, but `on_inductive` is false for a genuinely nested block, so the
  nested branch is reachable only vacuously [i];
- at a criterion accepting nesting (`nested_positivity_criterion`),
  `on_inductive` holds but `positivity_sound` is not proved: `GMB.block_ok_of`
  uses `psh_ctor` in its plain branch (`postel_of_ctor`). The hypothesis
  that would replace `PositivityShape` there is
  `psh_ctor` restricted to `plain_positivity` blocks: for every block with
  `plain_positivity kn md`, `on_inductive … kn md` gives
  `comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type)`
  for every constructor. Not done (would change the `PositivityShape`
  class or add a second class; decision needed).
- The nested branch of `block_ok_of` uses from `on_inductive` only
  onParams, onInductives, onNpars, onVariance and `block_ok_arities`, not
  the positivity part [i, R250 reading].

## A3: `rose; list`

New tests (tests/Mutual/ModelBlockNTests.v):

```
Lemma rose_list_shape_env {cf : checker_flags} :
  shape_env r_univs Retroknowledge.empty
    [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)].
Theorem list_rose_env_model_wf {cf gc pc pst gcc gsh} :
  positivity_sound ->
  on_global_decls (lift_typing typing) r_univs Retroknowledge.empty
    [(rose_kn, InductiveDecl rose_mdecl); (list_kn, InductiveDecl list_mdecl)] ->
  env_model (mk_global_env r_univs [(rose_kn, …); (list_kn, …)] Retroknowledge.empty).
```

The semantic premise is discharged. Not discharged: the pair
`positivity_sound` + `on_global_decls (lift_typing typing) … [rose; list]`
at one criterion (see A2). The hand proof `list_rose_env_model` stays (not
an instance); `rose_block_ok`/`list_block_ok` stay.

## B: new `qacc` shapes (additive, ModelContainerFam.v, Section QAccN)

Context: `g0 kn mdecl n w`, then `ic uc hic l1 l2 hl1 hl2 γ`,
`idx := map (interp g0 w γ) (l1 ++ l2)`, `Ds Es (hDs : Ds idx = Es) pk unpk
(hpk : forall l, #|l| = #|Es| -> unpk (pk l) ≡ l)`,
`ΨN b X c := Qop g0 kn mdecl w X (pushs (unpk c) γ) b`.
Helpers: `lbind`, `lams`, `pushs`, `lamN_ext`, `lbind_ok`, `doms_eq` (SProp),
`doms_eq_len`, `Qop_lams`, `Qop_lams_fam`, `mkfamC`, `mkfamN_C`,
`nth_mapi_some`.

B1:
```
Lemma qacc_famN (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamN #|l1| Ds pk)) bs b A2 B2 g2 :
  Forall lbind_ok bs -> doms_eq γ bs Es ->
  (forall c, AC.AccR n (fun X => ΨN b X c) A2 (B2 c) (g2 c)) ->
  (forall c X, AC.TSp n X -> ΨN b X c ∈ 𝕍 n) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tInd ic uc (l1 ++ lams bs b :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
```
Tests (ModelFamTests.v, Section QaccNTests): `qacc_fam_of_N` (exactly
`qacc_fam`'s statement, as the instance `pk := hd ∅`, `unpk c := [c]`) and
`qacc_fam3` (arity 3, `pk := enc`, `unpk := dec 3`, three lambdas). The
arity-3 test is abstract in the container's `ccomp` (ctx_inst/All2i shape
of the family argument); no real 3-ary container `ccomp` is built [m].
`qacc_fam`/`qacc_fam2` are not deleted (they are used and `qacc_fam2` has
a different packing).

B2 (`lift_typing typing Σ` as a constant applied to the eta-expanded block):
```
Lemma qacc_famC Dc Hc (cc : ccomp n (g0.(g_ind) ic uc w) (mkfamC #|l1| Hc Ds pk))
    c u na sA sB A B bs b A2 B2 g2 :
  Sort.is_propositional sB = false -> g0.(g_const) c u w ≡ lam Dc Hc ->
  (forall X, AC.TSp n X -> lamN Es (fun l => ΨN b X (pk l)) ∈ Dc) ->
  Forall lbind_ok bs -> doms_eq γ bs Es -> (ha) -> (hm) ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ
      (tInd ic uc (l1 ++ tApp na sA sB A B (tConst c u) (lams bs b) :: l2)))
    (cc_A cc ⨯ A2) (cc_compB cc idx B2 g2) (cc_compG cc idx B2 g2).
```
Test: `qacc_lt3` (abstract constant `lt` with value `lam Dc Hc`, three
lambdas). The delta step is the hypothesis `g_const c u w ≡ lam Dc Hc`;
for the real `lift_typing` it must come from the constant's body
interpretation (not done) [i].

B3:
```
Lemma qacc_case ci (p : predicate term) c brs k br e A2 B2 g2 :
  Sort.is_propositional p.(psort) = false -> no_ind_occ kn c = true ->
  forallb (no_ind_occ kn) p.(pparams) = true ->
  nth_error brs k = Some br -> interp g0 w γ c ≡ ⟨ tag k ; e ⟩ ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X
      (ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w
         (map (interp g0 w γ) p.(pparams)) (interp g0 w γ c)) γ) br.(bbody)) A2 B2 g2 ->
  AC.AccR n (fun X => Qop g0 kn mdecl w X γ (tCase ci p c brs)) A2 B2 g2.
```
Test: `qacc_case_var`. Limitation: the scrutinee value must be a known
constructor value (one branch); a case whose scrutinee value varies with
the field values needs a branch-wise `qacc` (not done).

B4 (several family parameters): not done (budget kept for verification).

## O1–O10 (update of R251)

| | occurrence | status after R252 |
|---|---|---|
| O1 | direct self | covered [m] |
| O2 | `wf_local` = All_local_env with `lift_typing typing Σ` | covered in principle with `qacc_famC` on a copy [m]; the real `lift_typing` needs its `g_const` value as `lam Dc Hc` [i] |
| O3 | `lift_typing` (prod, sigT, `option_default` match) | prod/sigT covered; `tCase` covered for a known constructor scrutinee (`qacc_case`) [m]; `option_default` on a variable `option` scrutinee not covered |
| O4 | `ctx_inst` | covered in principle (`ccomp_fam_gen` + `qacc_famN` arity 3) [m on abstract ccomp] |
| O5 | `case_side_conditions` | not covered: several family params (B4) |
| O6 | `All2i` 3-ary | as O4 [m on abstract ccomp] |
| O7 | `All_def_type_c`/`All_def_body_c` | covered in principle as All instances [i] |
| O8 | `All (fun ob => on_obligation …)` | covered in principle [i] |
| O9 | `primitive_typing_hyps` (unapplied block as a parameter) | eta part covered by `lams`/`qacc_famC` [i]; no instance |
| O10 | `convSpec0` | All/All2 in principle; All3 via `qacc_famN` [i] |

## Remaining for accepting `typing` (exact list)

1. A positivity hypothesis for nested blocks: either a `PositivityShape`
   restricted to `plain_positivity` blocks at a nesting criterion, or a
   proof that `nested_positivity_criterion`'s `on_inductive` gives the
   R250 `nested_shape` (the `qnested_shape` bridge). [g] 600-1,500 lines.
2. `on_inductive` derivations (or a checker) for the concrete nested
   blocks (`typing` itself), at the criterion of item 1. [g] large; depends
   on item 1.
3. `g_const` of the real `lift_typing` as `lam Dc Hc` (delta for B2). [g] 100-300.
4. `tCase` with a variable scrutinee (`option_default`): branch-wise
   `qacc`. [g] 200-500.
5. Several family parameters (`case_side_conditions`, B4). [g] 400-800.
6. Real 3-ary container `ccomp`s for `All2i`/`ctx_inst`/`All3`
   (`ccomp_fam_gen` instances). [g] 300-600.
7. `nested_shape` for `typing` itself (ctor_mono, smallness, kfree,
   recarg_ok) from items 3-6. [g] 1,500-3,000.

## Verification

Per commit (A2, B1, B2, B3, A3), measured: `make -j8` 0, `make -q real-all` 0,
`make -j8 tests` 0, `tools/check-build-coverage.py` lists no setmodel file,
PA10 and PANI byte-identical to `design/r185/PA10.out.txt` and
`design/r219/PA-no-inductives.out.txt`, root `Consistency.v` Check/Print
Assumptions output identical to the r247 reference, coredep / mutualdep /
pipelinedep 0, statement script: one changed statement (`env_model_wf_pos`;
the script does not parse `positivity_sound`, whose change is listed above).
Native line not rerun: the extraction closure did not change [i].

Perf (3 interleaved rounds vs a base copy at aa5858607, o=120, load
1.00-1.29), median real time [m]:

| file | base | new | |
|---|---|---|---|
| ModelBlocks | 5.73 | 5.77 | +0.7% |
| ModelGenericBlocks | 4.51 | 4.47 | -0.9% |
| ModelGlobal | 7.09 | 7.07 | -0.3% |
| ModelRelBlock | 6.94 | 6.98 | +0.6% |
| ModelNestedEnv | 19.32 | 19.51 | +1.0% |
| ModelNestedEnvTests | 92.85 | 93.15 | +0.3% |
| NestedEnvConsistency | 7.05 | 7.03 | -0.3% |
| Consistency (root) | 5.55 | 5.53 | -0.4% |
| BornKbxNp | 10.57 | 10.55 | -0.2% |
| BornSelf | 7.76 | 7.73 | -0.4% |
| BornFold | 10.98 | 10.94 | -0.4% |
| BornFoldK | 10.69 | 10.56 | -1.2% |
| BornEnv | 10.70 | 10.70 | 0.0% |

Long tests (once, at the end, o=120): exit 0, 1890 s [m].
