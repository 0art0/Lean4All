# R249: generic nested interface widened toward the `typing` block

Run 249, 2026-12-12. Base 3f38d5c72 (run 248). Branch setmodel-m6.
Tags: [m] measured, [i] inferred, [g] guess.

## Container occurrences in the PCUIC `typing` block

`typing` (pcuic/theories/PCUICTyping.v:366) is one Type-valued inductive with parameter `Σ` and
indices `Γ t T`. The r238 archive shows that the model's typing step also carries a copy body for
`convSpec0` at `R := typing` and copies of `All_local_env`. Occurrences, with their shape:

| # | Occurrence | Container shape | Where |
|---|---|---|---|
| O1 | `typing Σ Γ' t' T'` direct | self, with parameter and three term indices | most rules, type_Case/Proj/Conv |
| O2 | `wf_local Σ Γ` = `All_local_env_c (typing Σ) Γ` | recursive inductive with a 3-ary predicate parameter `P : context -> term -> term -> Type` and index `Γ`; its fields `P Γ t (tSort s)`, `P Γ b t` and a recursive field | Rel, Sort, Const, Ind, Construct, Fix, CoFix, Prim, case conditions |
| O3 | `lift_typing typing Σ Γ j` | a Definition: `option_default (fun tm => typing .. tm ty) (j_term j) unit × ∑ s, typing .. ty (tSort s) × Box ..`, so `prod`, `sigT`, plus a `match` on the syntactic `j_term` | Prod, Lambda, LetIn, App |
| O4 | `ctx_inst (typing Σ) Γ args Δ` | recursive inductive, predicate parameter (Γ fixed), indices `args Δ` | Ind, Construct, Proj, `ind_inst` |
| O5 | `case_side_conditions` | non-recursive variant with predicate parameters `wf_local_fun := fun Σ Γ => All_local_env_c (typing Σ) Γ` and `typing`; fields contain O2 and O4 | Case |
| O6 | `case_branch_typing` | non-recursive variant whose field is `All2i (fun i cdecl br => eq × (wf_local_fun .. × (typing .. × typing ..))) 0 ctors brs`: a recursive container with a 3-ary predicate, `prod` inside the predicate | Case |
| O7 | `All_def_type_c (typing Σ) Γ mfix`, `All_def_body_c (typing Σ) types Γ mfix` | recursive inductives, predicate parameter, index `mfix` | Fix, CoFix |
| O8 | `All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix)` | `All` with a 1-ary predicate whose body is a `prod` of two self occurrences | Fix |
| O9 | `primitive_typing_hyps typing Σ Γ p` | non-recursive variant with the unapplied block as parameter; the array case holds two self fields and `All (fun x => typing Σ Γ x ty) value` | Prim |
| O10 | `convSpec0 typing Σ Γ A B (tSort s)` | same mutual step (copy body); direct self fields and `All`/`All2`/`All3`-style containers (`conv_ctx_inst`, `conv_branches`) | Conv |

## What landed

| Commit | Content |
|---|---|
| 23f85a045 (T1-T3) | new `theories/Mutual/ModelNestedGen.v` (840 lines): the `ccomp` interface, `ccomp_of_inv`, the generic `qnested_ctor_mono`/`qnested_lfp_small` (block with parameters, indices, mutual bodies), field combinators `qacc_free`, `qacc_self`, `qacc_cont` (any argument position), `qacc_fam` (family argument), `qacc_pi` (Π with a free domain) |
| c47661f2a (T4) | new `tests/Mutual/ModelBlockGTests.v` (608 lines): `ixr`, `rr`, `prod`+`pb`, `sigT`+`sg`; `ModelBlockNTests` now includes `ModelNestedGen` (a superset) |
| this commit (T5) | README count, this note, the handoff block |

The run's T1-T3 generic code went into one commit (deviation from "each its own commit"): the
three tasks share one operator, and T1's interface is only used through T2's theorem. The new
theory file is outside the hot Include chain; only the two test files include it [m].

### T1: the weaker interface `ccomp`

`container_inv` is stronger than what nested `ctor_mono` needs. The weaker interface is:

```
Record ccomp (n : nat) (C : list ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet) : Type :=
  mk_ccomp {
  cc_A : ZFSet;
  cc_hA : cc_A ∈ 𝕍 n;
  cc_B : list ZFSet -> ZFSet -> ZFSet;
  cc_g : list ZFSet -> ZFSet -> ZFSet -> ZFSet;
  cc_acc : forall idx, AC.AccR n (fun F => C (mk F idx)) cc_A (cc_B idx) (cc_g idx);
  cc_small : forall F idx, AC.TSp n F -> C (mk F idx) ∈ 𝕍 n }.
```

`mk` places the tuple `F` among the other (free) arguments `idx`:
`mk1 F idx := F ∅ :: idx`, `mkpos p F idx := firstn p idx ++ F ∅ :: skipn p idx`,
`mkfam p q F idx := firstn p idx ++ lam (nth q idx ∅) F :: skipn p idx` (a family argument whose
domain is the `q`-th free argument). Monotonicity is not a field: it follows from `cc_acc` by
`AC.AccR_mono`.

- `ccomp_of_inv n g ind u v (c : container_inv n g ind u v) : ccomp n (g.(g_ind) ind u v) mk1`:
  every `container_inv` (so every `container_inv_gen` container) is an instance [m].
- `ccomp_comp c idx Ψ A2 B2 g2 : AC.Maps n Ψ -> AC.AccC n Ψ A2 B2 g2 -> AC.AccR n (fun X => C (mk (Ψ X) idx)) (cc_A c ⨯ A2) ..`:
  composition (`C1 (C2 T)`, e.g. `list (list T)`) through `AC.acc_comp`.
- Non-recursive `prod` (test-local, `ModelBlockGTests`): `prod_sem` computes its `g_ind` from
  `ind_sem` (the `block_noocc` branch of `ind_of`) as a guarded tagged sum of pairs; `prod_cc g u w :
  ccomp 1 (g_ind (genv_of ((prod_kn, InductiveDecl prod_mdecl) :: g)) prod_ind u w) (mkpos 0)`.
  The two-position use `prod T T` (O3's shape) is handled directly from `prod_sem` (`pb_accd`).

### T2: nested blocks with parameters and indices

`ModelNestedGen.qnested_ctor_mono : ctor_mono g0 kn mdecl`, section arguments in order:
`g0 kn mdecl Gp nc Ab hAb qB qG hacc hfs hbodies hg0 hinv_n hwa_n hGp_v hGp_wa hpar hnpars hGp_in`.

- The operator reads every field semantically: `Qop w X γ t := interp (gV g0 kn mdecl (RX X)) w γ t`
  with `RX X := fun _ j a x => x ∈ X (AC.fcode j a)`. Codes are `fcode j args` with
  `args = dec (npars + #indices) (psnd c)`; a parameter guard `Gp` and the index equation sit at the
  end of each constructor telescope.
- Syntactic side (`hbodies : qbody_ok`): bodies not propositional; constructor telescopes
  assumption-only; every field passes `wfm2 Pi_ai (fun _ => true) K t` (inductive occurrences of
  the block only at the abstract instance) and `t@[ai] == t`; indices block-free and stable.
  Parameters assumption-only (`hpar`, `hnpars`).
- Semantic side, per field: an `AccR` certificate (`hacc`, with a uniform small bound `Ab w`) and
  smallness (`hfs`). Both come from the combinators below.
- Valuation side: `hinv_n`, `hwa_n` for the level; `hGp_v`, `hGp_wa`, `hGp_in` for the guard.
- The key new lemma is pointwise genv agreement, `interp_genv2_at`, a fixed-valuation copy of
  `interp_genv2_box`. Monotonicity uses the sub-tuple `XR w R` of the least tuple, so
  `interp (gV R) ≡ Qop (XR w R)` for `R ≤ QB`.
- `qnested_lfp_small w j args : fib (bbnd mdecl (wa w)) (block_lfp g0 kn mdecl (wa w)) j args ∈ 𝕍 (nc w)`.

Field combinators (section `QAcc`, context `g0 kn mdecl n w`):
- `qacc_free γ t : no_ind_occ kn t = true -> AccR n (fun X => Qop .. X γ t) ∅ (fun _ => ∅) (fun _ _ => ∅)`.
- `qacc_self γ j args : forallb (no_ind_occ kn) args = true -> AccR n (fun X => Qop .. X γ (tInd {|inductive_mind := kn; inductive_ind := j|} ai args)) oneS ..`
  (self occurrence with block-free parameters/indices), `qself_small`.
- `qacc_cont .. ic uc hic l1 l2 hl1 hl2 γ (cc : ccomp n (g_ind g0 ic uc w) (mkpos #|l1|)) a ..`:
  the block nested in argument `#|l1|` of a container, other arguments free; `qcont_small`.
- `qacc_fam .. q (cc : ccomp n (g_ind g0 ic uc w) (mkfam #|l1| q)) na sA sB D Bt b ..`: argument
  `tLambda na sA sB D Bt b` with free domain `D` (interpreted as the `q`-th free argument).
- `qacc_pi γ na sA sB D b ..`: field `tProd na sA sB D b` with free domain (via `AC.acc_pi`).

### T3: family parameters

`mkfam` + `qacc_fam` cover a one-binder predicate argument. Instance: `sigT (A : Type1) (P : A ->
Type1)` (test-local): `sig_sem`, `sig_accd`, `sig_cc g u w : ccomp 1 (..sigT..) (mkfam 1 0)`, and the
block `sg := c (x : sigT Type0 (fun _ => sg))` with `sg_hmono : ctor_mono sg_g0 sg_kn sg_mdecl` [m].
Nesting under Π falls out of `acc_pi` (`qacc_pi`, test `rr`: field `forall x : Type0, list rr`).

NOT done: a `ccomp` for a recursive container with a family parameter (`All`, `All_local_env`,
`ctx_inst`, `All2i`). It needs a family version of `container_inv_gen` (agreement of the container's
least tuple at `A :: lam D F :: idx`, the predicate read through `app`). [g] 800-1,200 lines.

### T4: tests (`tests/Mutual/ModelBlockGTests.v`, registered in `_RocqTests.in` and in the
`EXTERNAL` table of `tools/check-build-coverage.py`)

| Test | Class | Result |
|---|---|---|
| `ixr (A : Type0) : A -> Type1 := c (a : A) (ts : list (ixr A a))` | T2: parameter + index, nested in `list` | `ixr_hmono` |
| `rr := node (ll : list (list rr)) (f : forall x : Type0, list rr)` | T2 composition + Π | `rr_hmono` |
| `prod`, `pb := c (x : prod pb pb)` | T1 non-recursive, both positions | `prod_sem`, `prod_cc`, `pb_hmono` |
| `sigT`, `sg := c (x : sigT Type0 (fun _ => sg))` | T3 family argument | `sig_sem`, `sig_cc`, `sg_hmono` |

The file went to a second test file because the first would have exceeded ~1,500 lines.

## Coverage of the `typing` occurrences

| # | Status | Why |
|---|---|---|
| O1 | covered [i] | `qacc_self` with block-free arguments; indices/parameter are free terms. Not run on `typing` itself. |
| O2 | not covered | recursive container with a 3-ary predicate parameter: needs a family `container_inv_gen` and a curried `mkfam` (3 binders) |
| O3 | partly | `prod`/`sigT` parts: covered by hand instances [m] (test-local, not the PCUIC declarations); the `option_default` match on `j_term` is a `tCase` field, for which no combinator exists |
| O4 | not covered | as O2 (predicate parameter, recursive) |
| O5 | not covered | a non-recursive family container is a hand `ccomp` like `sig_cc` [i], but its fields contain O2/O4 |
| O6 | not covered | `All2i` recursive with a 3-ary predicate |
| O7 | not covered | as O2 |
| O8 | not covered | `All` recursive with a predicate; the predicate body (`prod` of two self fields) is covered by `pb`-style data inside `qacc_fam` [i] |
| O9 | not covered | `All` as in O8; the unapplied block as a parameter would need a 4-binder `mkfam` |
| O10 | partly | direct self fields as O1 [i]; its `All`/`All2`/`All3` containers as O2 |

## Premises still to discharge per instance

`Gp` + `hGp_*` (parameter guard), `nc` + `hinv_n`/`hwa_n`, `Ab`/`qB`/`qG` + `hacc`, `hfs`, one
`ccomp` per container occurrence (generic for first-parameter recursive containers via
`container_inv_gen`; by hand otherwise), `hg0`. Not generalised: `nested_bo_small` (still the
run-248 one: no parameters/indices) and the nested `block_ok_of` (out of scope, awaiting the user).

## Remaining gap

- Family `container_inv_gen` (O2, O4, O6-O10): [g] 800-1,200 lines.
- Generic `ccomp` at `mkpos p`, `p > 0`, for recursive containers: `container_inv_gen` puts the
  recursive parameter first. [g] 200-400 lines.
- Generic non-recursive containers (`prod`, `sigT`, variants) from `ind_sem`: [g] 400-700 lines.
- `bo_small` with parameters/indices: [g] 300-500 lines.
- `tCase` fields (`option_default`): [g] unknown.

## Verification

[m] After T1 and T4: make -j8 0, `make -f Makefile.rocq -q real-all` 0, make tests 0. Coverage lists no setmodel file. PA10/PANI identical. coredep 18/0, mutualdep 32/0, pipelinedep 75/218/0. Root Consistency Check+PA identical. Statements: 0 changed, 1 missing (the test Include). Perf (3 interleaved rounds, user median, load 1.1-2.8, o=120): ModelBlockNTests +1.5%, ModelNestedEnv +0.0%, ModelNestedEnvTests +0.4%, NestedEnvConsistency +0.0%. New files: ModelNestedGen 4.8 s, ModelBlockGTests 4.5 s. The hot chain is untouched, so KbxNp/Born* are unchanged [i]. Long tests exit 0 (1888 s; peak RSS 6.45 GB as reported by `/usr/bin/time` on make). Native: not rerun, because the extraction closure is unchanged [i].
