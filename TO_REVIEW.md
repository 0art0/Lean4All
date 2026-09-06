# Spec changes awaiting review

Changes to `cumulSpec0` (`pcuic/theories/PCUICCumulativitySpec.v`) made without
the type theory expert. Chronological. Principle throughout: a `cumulSpec0` rule
carries the premises of the corresponding `type_*` rule of `typing`, concluding
at the type that rule assigns. Reference for the judgment's shape:
[`logrel-mltt`](https://github.com/CoqHott/logrel-mltt), branch
`impredicativity-cast-compute-refl`, `Definition/Typed.agda`.

---

### 1. `559530f6`, rules whose conclusion type no premise constrained

Made `Conversion_implies_typing` **false**. For instance `cumul_Const` bound `A`
universally without requiring `c` declared, so
`Σ ;;; [] ⊢ tConst c [] =s tConst c [] : tRel 0` was derivable for any `Σ`.

Repaired to mirror their typing rules: `cumul_Const` (now concludes at
`decl.(cst_type)@[u]`), `cumul_Sort`, `cumul_Ind`, `cumul_Construct`,
`cumul_Proj`, `cumul_Case`, `cumul_Fix`/`cumul_CoFix` (guard, `wf_(co)fixpoint`
and `on_def_*` for **both** mfixpoints), `cumul_iota_rel`/`cumul_iota_irrel`.

Also: `cumul_mfixpoint` checked bodies in `Γ ,,, fix_context mfix` against an
**unlifted** `d.(dtype)`, where `on_def_body` uses `lift0 #|types| d.(dtype)`.

Enabling refactor: the guard checker, `wf_(co)fixpoint`, `case_side_conditions`
and `case_branch_typing` moved from `PCUICTyping.v` into
`PCUICCumulativitySpec.v` (which the former imports); `Σ` added to `Implicit
Types`.

**Judgement call.** `cumul_Ind`/`cumul_Construct` still bind a free `A`, pinned
by a typing premise on the **left only**, since a spine's result type has no
closed form before `PCUICSpine`. Typing only the left keeps "the right side also
has type `A`" as real content rather than true by construction.

### 2. `62b2ea7d`, four further discrepancies

- `cumul_iota_rel` concluded at `mkApps ptm (indices ++ [tConstruct ci c u])`,
  **dropping `args`** from the scrutinee. Made its left half unprovable outright.
- `cumul_iota_rel`/`cumul_iota_irrel` never typed the branches.
- `cumul_Prod` lacked `type_Prod`'s `lift_typing`, which pins the relevance of
  `na` to the rule's own `s1`; recovering it from the ambient `wf_local` would
  need principality.
- `cumul_zeta` repeated `cumul_beta`'s premises verbatim (`vass` where the
  let-bound definition must be in scope, so `j_vdef na a A` and `vdef na a A`).

### 3. `a0a4b742`, the type conversion rule and the binder premises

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

### 4. `81724668`, universe instance consistency for `u'`

**`cumul_Construct` was still unsound.** For a fully applied constructor
`global_variance_gen` returns `AllIrrelevant` (`PCUICEquality.v:69`) and
`cmp_opt_variance` on it is `fun l l' => #|l| = #|l'|` (`:81`), a pure length
check. `consistent_instance`'s first conjunct is a *syntactic* declaredness
check (`EnvironmentTyping.v:264`), so `u'` could carry undeclared levels and
`mkApps (tConstruct i k u') args'` be untypeable at any type. `cumul_Ind` has
the same hole via `Variance.Irrelevant` positions, which relate `u` and `u'` by
`True`.

Fix: `consistent_instance_ext … u'` on `cumul_Ind`, `cumul_Construct` and
`cumul_Const`.

This was my error in §1: I applied the `cumul_Const` pattern (consistency for
`u` only, `u'`'s following from the comparison) to rules whose comparison is
`cmp_global_instance` rather than `cmp_universe_instance`, where it degenerates.

For `cumul_Const` the premise is *plausibly* recoverable semantically, since an
undeclared level is unconstrained by `global_ext_constraints Σ`, but only via a
valuation-perturbation argument. **Proving that and dropping the premise is a
reasonable alternative.**

### 5. `81724668`, sort-pinning for `cumul_Lambda` and `cumul_LetIn`

Both carried the non-pinning `j_vass na ty` / `j_vdef na t ty` despite also
carrying `ty ≤s[Conv] ty' : tSort s`. Now pinned at that same `s`, as
`cumul_Prod` already was, removing an appeal to uniqueness of sorts. No
`j_vdef_s` exists, hence the explicit `Judge` in `cumul_LetIn`. Restricts
nothing once presupposition holds.

### 6. `2beb0b18`, the paranoid premise of `cumul_App`

`type_App` carries `Σ ;;; Γ |- tProd na A B : tSort s`, the premise it keeps
precisely so that validity is not needed to type an application. `cumul_App`
lacked it, so its left half was admitted on validity, which on this branch
would mean porting `PCUICArities`, `PCUICSpine` and `PCUICValidity`, whose
upstream proofs route through the deleted reduction theory. Added, mirroring
the typing rule.

(`cumul_Proj` was also considered and left alone: it already mirrors
`type_Proj`, and its conversion premise constrains `u` and `args`.)

### 7. `8a990684`, the two defects of `cumul_iota_irrel`

**`make_projections` now takes the branch context separately from the context
it indexes into**, `… pcontext (bctx ctx : context) ctx_args`. `bctx` is stored
in the generated branches and must be the *uninstantiated*
`cstr_branch_context`, since `on_free_vars` and `wf_branch` require a
`bcontext` closed under the parameters; `ctx` stays `cbty.1` and is used only
for `#|ctx|` in the `tRel` arithmetic. Equal lengths, so indices are unchanged.

**`cumul_iota_irrel` uses `iota_red 0`**, not `iota_red ci_npar`: `get_proj c`
is the branch's arguments alone, with no parameters in front to skip, unlike
`cumul_iota_rel` where `args` is the whole constructor application.

**It also gained `context_assumptions br.(bcontext) = #|br.(bcontext)|`**,
restricting it to a let-free branch context. See the decision below.

`PCUICReduction.v`'s `red_iota_irrel` also calls `make_projections` and took
the `bctx` fix, but **not** the `iota_red 0` change nor the let-free premise,
since that would alter `red1`, a separate relation. It is unreferenced
elsewhere in the repo. **Worth deciding whether the two rules should agree.**

With these, both remaining `admit`s in `cumulSpec0_is_open` closed, and that
lemma is now proved for all 29 rules with no admitted premise.

### 8. `1536196c`, the motive of `make_projections` was not lifted

`make_projections` built each generated `tCase`'s return predicate as
`subst0 proj_list T`. That term belongs to the ambient context, but it is
placed as `preturn`, which `map_predicate_shift` (`PCUICSigmaCalculus.v:53`)
traverses under `#|p.(pcontext)|` binders. So `proj_list` occurred at two
different binder depths at once: unshifted as the tail of the result, and
shifted inside the predicate, compounding by another `#|pcontext|` at every
level of the recursion. The same held for `c`, `pparams` and the `ctx_args`
entries.

It is now `lift0 #|pcontext| (subst0 proj_list T)`.

**This is a third defect in the same encoding**, after the two in section 7,
which is itself worth weighing when reviewing whether `make_projections` is the
right device.

Evidence, since this changes what the rule computes:

- No commutation lemma for `rename` or `inst` is statable without it. That is
  machine-checked, not argued: `rename_make_projections_no_uniform_rhs` refutes
  the existence of **any** uniform renaming of the arguments, at
  `#|pcontext| = 1` with two projections, where the head's predicate scrutinee
  is `tRel 0` and the tail element's is `tRel 1`.
- With the lift, the corrected lemma is proved, with no side condition beyond
  the two length constraints already required.
- The lift makes the motive **constant**, which is what a projection encoded as
  a match needs: its result type must not depend on the scrutinee.
- `on_free_vars_make_projections` becomes *simpler*, losing its `down_closedP`
  hypothesis, since `on_free_vars (shiftnP k P) (lift0 k t)` reduces to
  `on_free_vars P t`. The induction now runs at a fixed predicate rather than
  two, and the proof went from 54 lines to 42. The fix removes exactly the
  hypothesis that was painful, which is the best evidence it is the intended
  term. (`down_closedP` itself is not dead: `fix_context_closed`, used by the
  `cumul_Fix` and `cumul_CoFix` cases, needs the same weakening independently,
  so it survives next to that lemma as its only remaining client.)

Nothing else downstream needed changing: the constructor's type is unchanged,
so the three induction principles, `PCUICCumulSize.v`, `PCUICCumulTyping.v` and
`PCUICReduction.v`'s `red_iota_irrel` all compiled untouched. The milestone
stays at 37 of 58 and `cumulSpec0_is_open` at 29 of 29 with no admits.

Two alternatives were tried and rejected. Storing `pcontext := []` in the
generated predicates also kills the shift, but breaks `wf_predicate`, which
pins `#|pcontext| = S #|ind_indices|`. Lifting only the substituted
projections, `subst0 (map (lift0 #|pcontext|) proj_list) T`, leaves `T`'s own
free variables at the wrong depth.

---

## Open questions and decisions

Each entry is marked **DECISION** where a choice was made and acted on, or
**OPEN** where none has been made and your ruling is needed. Sections 1 and 4
above also contain decisions, flagged there as "Judgement call" and as the
alternative offered for `cumul_Const`.

### DECISION: both defects of `cumul_iota_irrel` fixed, with one restriction

**Fixed in section 7 above.** The diagnosis of each is kept below because the
fixes should be checked against it. Defect (a) had a forced fix and I applied
it. Defect (b) did not, and the choice is the one thing here to review.

**The cited paper does not settle this; do not repeat the search.**
`hal-05688985` is *Consolidating Equality in a Proof Irrelevant Universe*
(Felicissimo, Bocquet, Maillard, Tabareau, Tanter, Winterhalter). It defines
`TT_sEq`, MLTT with an impredicative proof-irrelevant universe whose equality
eliminator computes by *on-motive transport conversion*:
`transp(A, a, x.P, p, b, e)` reduces to `convert(P[x:=a], P[x:=b], p)` rather
than to `p`. That justifies the *shape* of this rule, and the premise
`Σ ;;; Γ ,,, cbty.1 ⊢ lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) ≤s[pb] cbty.2`
is exactly the on-motive condition transposed from `transp` to matches, as the
source comment says. But the paper contains no occurrence of "iota",
"projection" or "smash": it works with a primitive `transp` in MLTT, so
`make_projections`, its arities, its de Bruijn indexing and its pairing of
predicate and branch contexts are this repository's own encoding of the idea in
PCUIC. The questions below are therefore about the encoding, not about
`TT_sEq`, and only whoever wrote `make_projections` can answer them.

For (b) I took `iota_red 0` together with a premise restricting the rule to a
**let-free branch context**. That is the case where the two arities provably
agree, and it is the normal shape for the record-like types irrelevant iota
targets. The alternative, projecting the assumptions of the *smashed* context,
would cover let-bearing branch contexts too, but it changes the de Bruijn
indices `make_projections` generates, and I was not willing to guess that
arithmetic against a paper I have not read. **Lifting the restriction is a
well-defined follow-up rather than a redesign.**

*(a) `make_projections` stores an instantiated context in a `bcontext` slot.*
It builds `mk_branch ctx (tRel _)` with `ctx := cbty.1`, but `on_free_vars`
requires every `bcontext` to be `closedn_ctx #|pparams|`, and
`cbty.1 = case_branch_context …` already has `p.(pparams)` substituted in, so
its declarations mention `Γ`'s variables. Concretely, with `#|Γ| = 2`, one
parameter and `p.(pparams) = [tRel 1]`, the outermost declaration of `cbty.1`
contains `tRel 1` and is tested against `closedP 1 xpredT`, which rejects it.
This is not a missing lemma: `closed_cstr_branch_context_npars` is about the
*uninstantiated* `cstr_branch_context`, a different context. The fix looks like
carrying the uninstantiated context in the `bcontext` slot.

*(b) the arity.* It concludes with `iota_red ci_npar p (get_proj c) br`.
`get_proj c` has length `#|cbty.1|`; `iota_red npar` substitutes
`rev (skipn npar args)` into
`expand_lets (inst_case_branch_context p br) (bbody br)`, which needs exactly
`context_assumptions br.(bcontext)` terms. These agree only if `ci_npar` equals
the number of let-ins of the branch context, so with a let-free branch context
and `ci_npar > 0` the first `ci_npar` projections are silently dropped.
Relaxing the length requirement from `=` to `≥` does not rescue it.
`iota_red 0` over the smashed context looks like the intent, but that changes
the rule's computational content, and `make_projections`'
`tRel (#|ctx| - S #|ctx_args|)` indexing depends on both lengths.

### OPEN: a third observation about `cumul_iota_irrel`, not a defect

**No decision needed, nothing depends on it.** `make_projections` pairs
`p.(pcontext)`, the *predicate* context, with a return type drawn from
`cbty.1`, the *branch* context. It passes the openness check only because the
shift `#|pcontext|` is added, making the predicate weaker, never because the
two contexts agree. Worth a look while fixing (a) and (b), since it concerns
the same pairing of contexts.

### DECISION: no primed-binder premises for `cumul_Lambda` and `cumul_LetIn`

**Decided against, revisit later.** Adding `lift_typing … (j_vass_s na' ty' s)`
would remove the relevance obligation for the primed binder, but their right
halves still need context conversion and a `tProd`/`tLetIn` congruence
regardless, so it closes nothing now while genuinely weakening the relation.
Revisit if context conversion lands and it becomes the only remaining gap.

### DECISION: premises redundant once presupposition is proved are left in place

**Left as they are, for a later pass.** `typing Σ Γ B (tSort s)` in
`cumul_Cumul`, the left-side typing premise in `cumul_Ind`/`cumul_Construct`,
and the `consistent_instance_ext … u'` of section 4. Each exists only because
`cumulSpec0_typing` cannot yet be appealed to. Worth sweeping once it is fully
proved.

---

## Current state of affairs, 2026-09-06

**TLDR.** The specification is sound and its 29 rules mirror their typing
counterparts; it had none of that at the start, and both milestone lemmas were
false. There is now an induction principle for `cumulSpec0`, where there was
none. 37 of 58 half-obligations of the milestone are proved, and the 21 that
remain need metatheory this branch had deleted, not cleverness. Renaming,
instantiation, environment weakening and closedness are restored. Nothing is
admitted anywhere except those 21 obligations, and no axiom beyond the
pre-existing `guard_checking` is used. The build is green.

### Proved

| | |
|---|---|
| `Conversion_implies_typing`, `Cumulativity_implies_typing` | 37 of 58 half-obligations, 21 admits, each naming its missing lemma |
| `cumulSpec0_is_open` | all 29 rules, no admits |
| `weakening_env` for typing | complete, with the seven `on_declared_*` corollaries |
| `typecheck_closed` and the closedness family | complete |

Nine rules of the milestone are complete on both sides: `cumul_Trans`,
`cumul_Sym`, `cumul_Refl`, `cumul_Cumul`, `cumul_Sort`, `cumul_Prod`,
`cumul_Fix`, `cumul_CoFix`, `cumul_PI`, and both eta rules.

### Infrastructure

- Three induction principles for `cumulSpec0` (`cumulSpec0_ind_all`,
  `convSpec0_ind_all`, `cumulSpec0_rect`), registered, audited 29 of 29 against
  negative tests.
- `typing_cumulSpec0_ind`, the simultaneous principle over `typing` and
  `cumulSpec0`, needed because `type_Cumul` stores a conversion derivation and
  most conversion rules store typing derivations. Upstream avoided this through
  the untyped `ws_cumul_pb` bridge, which cannot be rebuilt for a relation
  containing `cumul_PI`, the eta rules and `cumul_iota_irrel`.
- The `*_conj` and `*_conj_impl` helper families for building and consuming its
  conjoined premises.
- `PCUICWeakeningEnv`, `PCUICClosedTyp`, `PCUICRenameConv`, `PCUICInstConv` and
  the openness theory, all axiom-free.

### What the 21 remaining obligations need

Substitution and context conversion for typing, then validity, spine,
inversion and subject reduction. The syntactic halves of renaming and
instantiation are done, so the next steps are `typing_rename` with
`cumulSpec0_rename`, then `type_inst` with `cumulSpec0_inst`, then
substitution, each proved by simultaneous induction. Roughly: substitution and
context conversion take the count to about 46 of 58; the last dozen need
validity and subject reduction, which is the larger part of the work.

### Deferred, and why

`well_subst_Up`, `well_subst_Up'`, `well_subst_app_up` and `well_subst_app`
route through weakening for typing and belong with the typed instantiation
proof. `weakening_env`'s ergonomic `on_declared_*` forms are present, but any
later client wanting `env_prop` packaging must rebuild it, 8 lines via
`on_global_env_impl`. `make_projections_length` is proved twice, in
`PCUICOnFreeVarsSpec` and in `PCUICRenameConv`, since the latter must not
depend on the former.

### What most needs your eye

1. **`make_projections`.** Three defects have been found in this one encoding,
   sections 7 and 8. Each fix is individually justified, but the question worth
   asking is whether the device is right at all.
2. **The let-free restriction on `cumul_iota_irrel`**, the one place a
   provably-sound reading was chosen over a guess at intent.
3. **`red_iota_irrel` in `PCUICReduction.v`**, which now disagrees with
   `cumul_iota_irrel` about irrelevant iota.
4. The judgement call in section 1 and the `cumul_Const` alternative in
   section 4.

### Plan for the next steps

Steps 1 to 4 are supported by what is already in the tree. Step 5 is not the
same kind of work.

1. **Renaming for typing and conversion**, `typing_rename` and
   `cumulSpec0_rename` together by `typing_cumulSpec0_ind`. The syntactic port
   is done, openness is a theorem rather than threaded hypotheses, the
   `*_conj_impl` helpers exist, and `weakening_env` is a worked template. Moves
   the count by nothing on its own, but everything below depends on it.
2. **Weakening**, `weakening_renaming` and `weakening_typing`, nearly free once
   renaming lands. Closes `cumul_rel` right. **37 to 38.**
3. **Instantiation then substitution**, `type_inst` and `cumulSpec0_inst`,
   which unblocks the four deferred `well_subst_*` lemmas, then `subslet` and
   `substitution`. Closes `cumul_beta` and `cumul_zeta` right. **38 to 40.**
4. **Context conversion**, which needs `weakening_cumulSpec0` from step 2 and
   so must follow it. Closes the right halves of `cumul_Lambda`, `cumul_Prod`,
   `cumul_LetIn` and `cumul_Case`. **40 to 44.**
5. **The remaining fourteen** need validity, spine, inversion and subject
   reduction. Subject reduction on a *typed* conversion relation has no
   upstream version to port, and upstream reaches validity through confluence
   of untyped reduction, which this branch deleted. Worth agreeing the target
   before committing to it.

Not to be done without a ruling: making `red_iota_irrel` agree with
`cumul_iota_irrel`, and lifting the let-free restriction. Both are recorded
above and neither blocks steps 1 to 4.

One measurement to take during step 1. Proving `weakening_env` cost 44 lines
for its 44 constructor cases and 200 for the fifteen consumer helpers it wrote
by hand, which is why the `*_conj_impl` family was added. If renaming pays
close to nothing for that second figure, the investment was right; if it does
not, the helpers are wrong and it is better to learn that before instantiation
and substitution repeat it.
