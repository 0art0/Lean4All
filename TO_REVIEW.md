# Spec changes awaiting review

Changes to `cumulSpec0` (`pcuic/theories/PCUICCumulativitySpec.v`) made without
the type theory expert. Chronological. Principle throughout: a `cumulSpec0` rule
carries the premises of the corresponding `type_*` rule of `typing`, concluding
at the type that rule assigns. Reference for the judgment's shape:
[`logrel-mltt`](https://github.com/CoqHott/logrel-mltt), branch
`impredicativity-cast-compute-refl`, `Definition/Typed.agda`.

---

### 1. `559530f6` — rules whose conclusion type no premise constrained

Made `Conversion_implies_typing` **false**. E.g. `cumul_Const` bound `A`
universally without requiring `c` declared, so
`Σ ;;; [] ⊢ tConst c [] =s tConst c [] : tRel 0` was derivable for any `Σ`.

Repaired to mirror their typing rules: `cumul_Const` (now concludes at
`decl.(cst_type)@[u]`), `cumul_Sort`, `cumul_Ind`, `cumul_Construct`,
`cumul_Proj`, `cumul_Case`, `cumul_Fix`/`cumul_CoFix` (guard + `wf_(co)fixpoint`
+ `on_def_*` for **both** mfixpoints), `cumul_iota_rel`/`cumul_iota_irrel`.

Also: `cumul_mfixpoint` checked bodies in `Γ ,,, fix_context mfix` against an
**unlifted** `d.(dtype)`, where `on_def_body` uses `lift0 #|types| d.(dtype)`.

Enabling refactor: the guard checker, `wf_(co)fixpoint`, `case_side_conditions`
and `case_branch_typing` moved from `PCUICTyping.v` into
`PCUICCumulativitySpec.v` (which the former imports); `Σ` added to `Implicit
Types`.

**Judgement call.** `cumul_Ind`/`cumul_Construct` still bind a free `A`, pinned
by a typing premise on the **left only** — a spine's result type has no closed
form before `PCUICSpine`. Typing only the left keeps "the right side also has
type `A`" as real content rather than true by construction.

### 2. `62b2ea7d` — four further discrepancies

- `cumul_iota_rel` concluded at `mkApps ptm (indices ++ [tConstruct ci c u])`,
  **dropping `args`** from the scrutinee. Made its left half unprovable outright.
- `cumul_iota_rel`/`cumul_iota_irrel` never typed the branches.
- `cumul_Prod` lacked `type_Prod`'s `lift_typing`, which pins the relevance of
  `na` to the rule's own `s1`; recovering it from the ambient `wf_local` would
  need principality.
- `cumul_zeta` repeated `cumul_beta`'s premises verbatim (`vass` where the
  let-bound definition must be in scope, so `j_vdef na a A` / `vdef na a A`).

### 3. `a0a4b742` — the type conversion rule, and binder premises

**`cumul_Cumul` added.** Nothing moved a derivation to a convertible type, so
the judgment was not closed under `type_Cumul`.

```coq
| cumul_Cumul : forall t u A B s,
    Σ ;;; Γ ⊢ t ≤s[pb] u : A -> typing Σ Γ B (tSort s) ->
    Σ ;;; Γ ⊢ A ≤s[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤s[pb] u : B
```

This is `conv` of `Typed.agda`, but carrying `typing Σ Γ B (tSort s)`
explicitly: `conv` relies on the type equality's presupposition, which is the
theorem being proved here. **Redundant once presupposition is proved.**

**`cumul_Lambda`, `cumul_LetIn`, `cumul_η_fun`** gained `lift_typing` premises
for the binder's domain (`logrel-mltt`'s `β-red` and `η-eq` carry `Γ ⊢ F`).
Beyond symmetry this breaks a circularity: renaming needs `wf_local` for the
extended context, otherwise available only from the presupposition lemma, whose
`cumul_Lambda` case needs context conversion and validity, which need
substitution.

### 4. Universe instance consistency for `u'` — this commit

**`cumul_Construct` was still unsound.** For a fully applied constructor
`global_variance_gen` returns `AllIrrelevant` (`PCUICEquality.v:69`) and
`cmp_opt_variance` on it is `fun l l' => #|l| = #|l'|` (`:81`) — a pure length
check. `consistent_instance`'s first conjunct is a *syntactic* declaredness
check (`EnvironmentTyping.v:264`), so `u'` could carry undeclared levels and
`mkApps (tConstruct i k u') args'` be untypeable at any type. `cumul_Ind` has
the same hole via `Variance.Irrelevant` positions, which relate `u` and `u'` by
`True`.

Fix: `consistent_instance_ext … u'` on `cumul_Ind`, `cumul_Construct`, and
`cumul_Const`.

This was my error in §1 — I applied the `cumul_Const` pattern (consistency for
`u` only, `u'`'s following from the comparison) to rules whose comparison is
`cmp_global_instance` rather than `cmp_universe_instance`, where it degenerates.

For `cumul_Const` the premise is *plausibly* recoverable semantically, since an
undeclared level is unconstrained by `global_ext_constraints Σ`, but only via a
valuation-perturbation argument. **Proving that and dropping the premise is a
reasonable alternative.**

### 5. Sort-pinning for `cumul_Lambda` / `cumul_LetIn` — this commit

Both carried the non-pinning `j_vass na ty` / `j_vdef na t ty` despite also
carrying `ty ≤s[Conv] ty' : tSort s`. Now pinned at that same `s`, as
`cumul_Prod` already was — removing an appeal to uniqueness of sorts. No
`j_vdef_s` exists, hence the explicit `Judge` in `cumul_LetIn`. Restricts
nothing once presupposition holds.

### 6. `cumul_App` paranoid premise — this commit

`type_App` carries `Σ ;;; Γ |- tProd na A B : tSort s` — the premise it keeps
precisely so that validity is not needed to type an application. `cumul_App`
lacked it, so its left half was admitted on validity, which on this branch
would mean porting `PCUICArities` + `PCUICSpine` + `PCUICValidity`, whose
upstream proofs route through the deleted reduction theory. Added, mirroring
the typing rule.

(`cumul_Proj` was also considered and left alone: it already mirrors
`type_Proj`, and its conversion premise constrains `u` and `args`.)

---

## Decisions taken on open questions

**`cumul_iota_irrel` arity — analysed, deliberately not changed.** It concludes
with `iota_red ci_npar p (get_proj c) br`. `get_proj c` has length `#|cbty.1|`;
`iota_red npar` substitutes `rev (skipn npar args)` into
`expand_lets (inst_case_branch_context p br) (bbody br)`, which needs exactly
`context_assumptions br.(bcontext)` terms. These agree only if `ci_npar` equals
the number of let-ins of the branch context — so with a let-free branch context
and `ci_npar > 0` the first `ci_npar` projections are silently dropped.
`iota_red 0` over the smashed context looks like the intent, but that changes
the rule's computational content, and `make_projections`' `tRel (#|ctx| - S
#|ctx_args|)` indexing depends on both lengths. **Not guessing at the semantics
of the rule from the HAL paper; needs your call.**

**Primed-binder premises for `cumul_Lambda`/`cumul_LetIn` — decided against.**
Adding `lift_typing … (j_vass_s na' ty' s)` would remove the relevance
obligation for the primed binder, but their right halves still need context
conversion and a `tProd`/`tLetIn` congruence regardless, so it closes nothing
now while genuinely weakening the relation. Revisit if context conversion lands
and it becomes the only remaining gap.

**Premises redundant once presupposition is proved — left in place.**
`typing Σ Γ B (tSort s)` in `cumul_Cumul`, the left-side typing premise in
`cumul_Ind`/`cumul_Construct`, and the `consistent_instance_ext … u'` above.
Worth a pass once `cumulSpec0_typing` is fully proved.
